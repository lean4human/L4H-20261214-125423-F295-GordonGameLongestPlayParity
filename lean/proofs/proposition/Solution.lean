import Target

theorem f295_whiteToMove (m : ℕ) : gordonWhiteToMove m = decide (Even m) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [gordonWhiteToMove, ih]
    by_cases h : Even k
    · have h2 : ¬ Even (k + 1) := Nat.even_add_one.not.mpr (not_not.mpr h)
      rw [decide_eq_true h, decide_eq_false h2]
      rfl
    · have h2 : Even (k + 1) := Nat.even_add_one.mpr h
      rw [decide_eq_false h, decide_eq_true h2]
      rfl

theorem f295_len_bound {G : Type} [Group G] [Fintype G] (steps : List G)
    (h : terracePlay (· * ·) (1 : G) steps) : steps.length + 1 ≤ Fintype.card G := by
  have h1 := h.2.2.length_le_card
  unfold terracePositions at h1
  rw [List.length_scanl] at h1
  exact h1

theorem f295_exists_longest (G : Type) [Group G] [Fintype G] :
    ∃ best, gordonLongest (· * ·) (1 : G) best := by
  classical
  let P : ℕ → Prop := fun n => ∃ play : List G, terracePlay (· * ·) (1 : G) play ∧ play.length = n
  have hP0 : P 0 := by
    refine ⟨[], ?_, rfl⟩
    refine ⟨List.nodup_nil, List.not_mem_nil, ?_⟩
    unfold terracePositions
    simp
  have hspec : P (Nat.findGreatest P (Fintype.card G)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨best, hbest, hlen⟩ := hspec
  refine ⟨best, hbest, ?_⟩
  intro play hplay
  have hb := f295_len_bound play hplay
  have hle : play.length ≤ Nat.findGreatest P (Fintype.card G) :=
    Nat.le_findGreatest (by omega) ⟨play, hplay, rfl⟩
  omega

theorem f295_terminal {G : Type} [Group G] [Fintype G] (best : List G)
    (h : gordonLongest (· * ·) (1 : G) best) : gordonTerminal (· * ·) (1 : G) best := by
  intro step hstep
  have h1 := h.2 _ hstep
  simp at h1

theorem f295_wins_iff {G : Type} [Group G] [Fintype G] (best : List G)
    (h : gordonLongest (· * ·) (1 : G) best) :
    gordonWhiteWins (· * ·) (1 : G) best ↔ Odd best.length := by
  unfold gordonWhiteWins
  rw [f295_whiteToMove, decide_eq_false_iff_not, Nat.not_even_iff_odd]
  exact ⟨fun hw => hw.2, fun ho => ⟨f295_terminal best h, ho⟩⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _
  refine ⟨f295_exists_longest G, ?_⟩
  intro best hbest
  refine ⟨f295_terminal best hbest, f295_wins_iff best hbest, ?_⟩
  intro hfull
  obtain ⟨steps, hsteps, hlen⟩ := hfull
  have h1 := hbest.2 steps hsteps
  have h2 := f295_len_bound best hbest.1
  have heq : best.length + 1 = Fintype.card G := by omega
  refine ⟨heq, ?_⟩
  rw [f295_wins_iff best hbest, ← heq, Nat.even_add_one, Nat.not_even_iff_odd]
