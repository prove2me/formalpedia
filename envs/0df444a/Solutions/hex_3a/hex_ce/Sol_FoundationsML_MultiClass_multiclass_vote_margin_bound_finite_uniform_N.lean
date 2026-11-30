-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_vote_margin_bound_finite_uniform_N
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:31:28.796504+00:00
-- url     : https://prove2.me/submissions/f8fa1694-919d-44b7-a777-cd5d471dfc92

import Theorems.hex_80.hex_0b.Thm_FoundationsML_MultiClass_multiclass_vote_margin_bound_finite

open Classical MeasureTheory Finset in
theorem solution {X L J : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L] [Nontrivial L]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype J] [Nonempty J]
    (D : Measure (X × L)) [IsProbabilityMeasure D]
    (h : J → X → L → ℝ) (hh : ∀ j x l, h j x l = 0 ∨ h j x l = 1)
    (hmeas : ∀ j l, Measurable fun x => h j x l)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    ∃ E : Set (Fin m → X × L), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi fun _ : Fin m => D).real E ∧
      ∀ S ∈ E, ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → ∑ j, a j = 1 → ∀ θ : ℝ, 0 < θ → ∀ N : ℕ, 0 < N →
        D.real {z | ∑ j, a j * h j z.1 z.2 - (univ.erase z.2).sup' univ_nontrivial.erase_nonempty
            (fun l => ∑ j, a j * h j z.1 l) ≤ 0} ≤
          (1 / (m : ℝ)) * ((univ.filter fun i => ∑ j, a j * h j (S i).1 (S i).2 -
            (univ.erase (S i).2).sup' univ_nontrivial.erase_nonempty
              (fun l => ∑ j, a j * h j (S i).1 l) ≤ θ).card : ℝ) +
          Fintype.card L * Real.exp (-(N * θ ^ 2 / 8)) +
          Real.sqrt (Real.log (N * (N + 1) ^ 2 * Fintype.card J ^ N / δ) / (2 * m)) := by
  set μ := Measure.pi fun _ : Fin m => D with hμ
  set δn : ℕ → ℝ := fun n => δ / (((n : ℝ) + 1) * ((n : ℝ) + 2)) with hδn
  have hδn0 : ∀ n, 0 < δn n := fun n => by simp only [hδn]; positivity
  have hE := fun n : ℕ => FoundationsML.MultiClass.multiclass_vote_margin_bound_finite D h hh
    hmeas m (n + 1) hm (Nat.succ_pos n) (δn n) (hδn0 n)
  choose E hEm hEp hEb using hE
  refine ⟨⋂ n, E n, MeasurableSet.iInter hEm, ?_, ?_⟩
  · -- probability: union bound over n with weights δ/((n+1)(n+2))
    have hc : ∀ n, μ (E n)ᶜ ≤ ENNReal.ofReal (δn n) := by
      intro n
      have h1 : μ.real (E n)ᶜ ≤ δn n := by
        rw [measureReal_compl (hEm n), probReal_univ]; linarith [hEp n]
      rw [measureReal_def] at h1
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hδn0 n).le).2 h1
    have htel : ∀ M : ℕ, ∑ n ∈ range M, δn n = δ * (1 - 1 / ((M : ℝ) + 1)) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [sum_range_succ, ih]
        simp only [hδn]
        push_cast
        field_simp
        ring
    have hU : μ (⋃ n, (E n)ᶜ) ≤ ENNReal.ofReal δ := by
      refine (measure_iUnion_le _).trans ?_
      refine (ENNReal.tsum_le_tsum hc).trans ?_
      refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => (hδn0 n).le), htel M]
      apply ENNReal.ofReal_le_ofReal
      have : 0 < 1 / ((M : ℝ) + 1) := by positivity
      nlinarith
    have hUr : μ.real (⋃ n, (E n)ᶜ) ≤ δ := by
      rw [measureReal_def]
      exact (ENNReal.toReal_le_of_le_ofReal hδ.le hU)
    have hcompl : (⋂ n, E n) = (⋃ n, (E n)ᶜ)ᶜ := by
      rw [Set.compl_iUnion]; simp
    rw [hcompl, measureReal_compl (MeasurableSet.iUnion fun n => (hEm n).compl), probReal_univ]
    linarith
  · intro S hS a ha0 ha1 θ hθ N hN
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hb := hEb n S (Set.mem_iInter.1 hS n) a ha0 ha1 θ hθ
    have heq : ((↑(n + 1) : ℝ) + 1) * (Fintype.card J : ℝ) ^ (n + 1) / δn n =
        (↑(n + 1) : ℝ) * ((↑(n + 1) : ℝ) + 1) ^ 2 * (Fintype.card J : ℝ) ^ (n + 1) / δ := by
      simp only [hδn]; push_cast; field_simp; ring
    rw [heq] at hb
    exact hb
