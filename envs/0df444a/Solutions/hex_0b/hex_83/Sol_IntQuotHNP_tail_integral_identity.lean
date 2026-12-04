-- Prove2me | solution 1 for IntQuotHNP.tail_integral_identity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:59:29.641082+00:00
-- url     : https://prove2.me/submissions/a7173025-cb9f-4ab4-91ce-53e7fc34b3ed

import Mathlib

open MeasureTheory Set

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : ∀ᵐ ω ∂μ, 1 ≤ Z ω) (T : ℝ)
    (hT : 1 ≤ T) (k : ℕ) (hk : 1 ≤ k) :
    ∫ ω, min T (Z ω ^ k) ∂μ =
        1 + ∫ t in (1 : ℝ)..T, (μ {ω | t ^ (1 / (k : ℝ)) < Z ω}).toReal ∧
      ∫ ω, min T (Z ω ^ k) ∂μ =
        1 + k * ∫ u in (1 : ℝ)..T ^ (1 / (k : ℝ)), u ^ (k - 1) * (μ {ω | u < Z ω}).toReal := by
  have hk0 : k ≠ 0 := by omega
  have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  set f : Ω → ℝ := fun ω => min T (Z ω ^ k) with hf
  have hfm : Measurable f := measurable_const.min (hZm.pow_const k)
  have hf_nn : 0 ≤ᵐ[μ] f := hZ.mono fun ω h => show 0 ≤ f ω from
    le_min (by linarith) (pow_nonneg (by linarith) _)
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound hfm.aestronglyMeasurable T (hf_nn.mono fun ω h => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg h]
    exact min_le_left _ _
  set g : ℝ → ℝ := fun t => μ.real {a | t < f a} with hg
  have hg_anti : Antitone g := fun t s hts =>
    measureReal_mono (fun ω (h : s < f ω) => show t < f ω from lt_of_le_of_lt hts h)
  have hlc := hf_int.integral_eq_integral_meas_lt hf_nn
  have hIoi : ∫ t in Ioi (0:ℝ), g t = ∫ t in (0:ℝ)..T, g t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self ?_
    intro t ht
    have htT : T < t := by
      simp only [mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht
      exact ht.2 ht.1
    have : {a | t < f a} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (min_le_left _ _).trans htT.le
    simp [hg, this]
  have h01 : ∫ t in (0:ℝ)..1, g t = 1 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [setIntegral_congr_fun measurableSet_Ioo (g := fun _ => (1:ℝ))]
    · simp
    intro t ht
    have : μ {a | t < f a} = 1 := by
      rw [← measure_univ (μ := μ)]
      refine (ae_iff_measure_eq (measurableSet_lt measurable_const hfm).nullMeasurableSet).1 ?_
      refine hZ.mono fun ω h => ?_
      show t < min T (Z ω ^ k)
      exact lt_of_lt_of_le ht.2 (le_min hT (one_le_pow₀ h))
    simp [hg, measureReal_def, this]
  have h1T : ∫ t in (1:ℝ)..T, g t =
      ∫ t in (1 : ℝ)..T, (μ {ω | t ^ (1 / (k : ℝ)) < Z ω}).toReal := by
    rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [hg, measureReal_def]
    congr 1
    refine measure_congr (Filter.eventuallyEq_set.mpr (hZ.mono fun ω h => ?_))
    show t < min T (Z ω ^ k) ↔ t ^ (1 / (k : ℝ)) < Z ω
    have ht0 : 0 ≤ t := by linarith [ht.1]
    rw [lt_min_iff, one_div, Real.rpow_inv_lt_iff_of_pos ht0 (by linarith) hkpos,
      Real.rpow_natCast]
    exact ⟨fun h => h.2, fun h => ⟨ht.2, h⟩⟩
  have hfirst : ∫ ω, min T (Z ω ^ k) ∂μ =
      1 + ∫ t in (1 : ℝ)..T, (μ {ω | t ^ (1 / (k : ℝ)) < Z ω}).toReal := by
    rw [← h1T]
    calc ∫ ω, min T (Z ω ^ k) ∂μ = ∫ t in (0:ℝ)..T, g t := hlc.trans hIoi
      _ = (∫ t in (0:ℝ)..1, g t) + ∫ t in (1:ℝ)..T, g t :=
        (intervalIntegral.integral_add_adjacent_intervals
          hg_anti.intervalIntegrable hg_anti.intervalIntegrable).symm
      _ = _ := by rw [h01]
  refine ⟨hfirst, hfirst.trans ?_⟩
  congr 1
  set S : ℝ := T ^ (1 / (k : ℝ)) with hS
  have hS1 : 1 ≤ S := Real.one_le_rpow hT (by positivity)
  have hSk : S ^ k = T := by rw [hS, one_div]; exact Real.rpow_inv_natCast_pow (by linarith) hk0
  have himg : (fun u : ℝ => u ^ k) '' Ioc 1 S = Ioc 1 T := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨one_lt_pow₀ hu.1 hk0, hSk ▸ pow_le_pow_left₀ (by linarith [hu.1]) hu.2 k⟩
    · intro ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      refine ⟨t ^ (1 / (k : ℝ)), ⟨Real.one_lt_rpow ht.1 (by positivity),
        Real.rpow_le_rpow ht0 ht.2 (by positivity)⟩, ?_⟩
      show (t ^ (1 / (k : ℝ))) ^ k = t
      rw [one_div]; exact Real.rpow_inv_natCast_pow ht0 hk0
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hS1, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun u _ => (hasDerivAt_pow k u).hasDerivWithinAt)
      (fun a ha b hb h => (pow_left_inj₀ (by linarith [ha.1]) (by linarith [hb.1]) hk0).1 h),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
  have hu0 : 0 ≤ u := by linarith [hu.1]
  simp only [smul_eq_mul]
  rw [abs_of_nonneg (by positivity), one_div, Real.pow_rpow_inv_natCast hu0 hk0]
  ring
