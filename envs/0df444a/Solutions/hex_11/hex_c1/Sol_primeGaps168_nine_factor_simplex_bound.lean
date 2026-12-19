-- Prove2me | solution 1 for primeGaps168_nine_factor_simplex_bound
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:29:24.218004+00:00
-- url     : https://prove2.me/submissions/57e45035-a8e3-46e3-b695-5a6ab00fd6cd

import Mathlib
open MeasureTheory Finset

/- Simplex estimate for the row 16, nine-factor entry of Xinrui Li's
   PrimeGaps168. Integrate with an arbitrary remaining budget in each slice. -/
theorem solution (f : (Fin 8 → ℝ) → ℝ)
    (hs : ∀ x, f x ≠ 0 → (∀ i, 0.1108 ≤ x i) ∧
      0.1108 ≤ 1 - ∑ i, x i ∧
      |f x| ≤ 605^2 / 0.004 / 0.1108^9) :
    |∫ x, f x| / (Nat.factorial 9 : ℝ) ≤ 1 / 10^14 := by
  let S (n : ℕ) (r : ℝ) := {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r}
  have vol (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      volume (S n r) = ENNReal.ofReal (r^n / (n.factorial : ℝ)) := by
    induction n generalizing r with
    | zero =>
      have he : S 0 r = Set.pi Set.univ (fun _ => Set.univ) := by
        ext x
        simp [S,hr]
      rw [he, show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
        Measure.pi_pi]
      simp
    | succ n ih =>
      let T := {p : ℝ × (Fin n → ℝ) | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧
        p.1 + ∑ i, p.2 i ≤ r}
      have hm : MeasurableSet T := by
        unfold T
        simp only [Set.setOf_and, Set.setOf_forall]
        exact (measurableSet_le measurable_const measurable_fst).inter
          ((MeasurableSet.iInter fun i => measurableSet_le measurable_const
            ((measurable_pi_apply i).comp measurable_snd)).inter
              (measurableSet_le (show Measurable (fun p : ℝ × (Fin n → ℝ) => p.1 + ∑ i, p.2 i) by fun_prop) measurable_const))
      have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
      have he : S (n+1) r =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ⁻¹' T := by
        ext x
        change ((∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ r) ↔
          (0 ≤ x 0 ∧ (∀ i : Fin n, 0 ≤ x ((0 : Fin (n+1)).succAbove i)) ∧
          x 0 + ∑ i : Fin n, x ((0 : Fin (n+1)).succAbove i) ≤ r)
        simp only [Fin.zero_succAbove, Fin.sum_univ_succ, Fin.forall_fin_succ, and_assoc]
      rw [he,hp.measure_preimage hm.nullMeasurableSet,
        show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
        Measure.prod_apply hm]
      have slice (t : ℝ) : volume (Prod.mk t ⁻¹' T) =
          (Set.Icc 0 r).indicator (fun u => ENNReal.ofReal ((r-u)^n / (n.factorial : ℝ))) t := by
        by_cases ht : t ∈ Set.Icc 0 r
        · have hs' : Prod.mk t ⁻¹' T = S n (r-t) := by
            ext y
            simp only [T,S,Set.mem_preimage,Set.mem_setOf_eq,ht.1,true_and,le_sub_iff_add_le',
              add_comm t]
          rw [hs', ih _ (sub_nonneg.mpr ht.2), Set.indicator_of_mem ht]
        · have hz : Prod.mk t ⁻¹' T = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro y hy
            exact ht ⟨hy.1, (le_add_of_nonneg_right (sum_nonneg fun i _ => hy.2.1 i)).trans hy.2.2⟩
          rw [hz,measure_empty,Set.indicator_of_notMem ht]
      simp_rw [slice]
      rw [lintegral_indicator measurableSet_Icc]
      have hi : IntegrableOn (fun t : ℝ => (r-t)^n / (n.factorial : ℝ)) (Set.Icc 0 r) :=
        (show Continuous (fun t : ℝ => (r-t)^n / (n.factorial : ℝ)) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc
      have hn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 r)] fun t => (r-t)^n / (n.factorial : ℝ) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (by positivity)
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn, integral_div, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_comp_sub_left (fun t => t^n) r,
        integral_pow,sub_zero,sub_self,zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ]
      congr 1
      push_cast
      rw [div_div]
  let B := (fun x : Fin 8 → ℝ => (fun _ => (-0.1108:ℝ)) + x) ⁻¹' S 8 0.0028
  have hb : volume B = ENNReal.ofReal ((0.0028:ℝ)^8 / (Nat.factorial 8 : ℝ)) := by
    unfold B
    rw [measure_preimage_add,vol 8 _ (by norm_num)]
  have he (x : Fin 8 → ℝ) (hx : x ∉ B) : f x = 0 := by
    by_contra h
    obtain ⟨hl,hu,_⟩ := hs x h
    apply hx
    refine ⟨fun i => ?_, ?_⟩
    · simp only [Pi.add_apply]
      linarith [hl i]
    · simp only [Pi.add_apply,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      linarith
  have hh : ∀ x ∈ B, ‖f x‖ ≤ 605^2 / 0.004 / 0.1108^9 := by
    intro x _
    rw [Real.norm_eq_abs]
    by_cases h : f x = 0
    · rw [h,abs_zero]; norm_num
    exact (hs x h).2.2
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (show volume B < ⊤ by rw [hb]; exact ENNReal.ofReal_lt_top) hh
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero he,Real.norm_eq_abs,
    measureReal_def,hb,ENNReal.toReal_ofReal (by positivity)] at hi
  refine (div_le_div_of_nonneg_right hi (by positivity : 0 ≤ (Nat.factorial 9 : ℝ))).trans ?_
  norm_num [Nat.factorial]
