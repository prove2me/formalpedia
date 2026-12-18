-- Prove2me | solution 1 for StratMisrep.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:45:39.835896+00:00
-- url     : https://prove2.me/submissions/d663b329-90bc-47ad-b3fa-be2a8267aa20

import Mathlib
import Definitions.hex_64.hex_90.Def_StratMisrep_UEn
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1

open StratMisrep
open MeasureTheory NNReal ENNReal

private lemma cdf_eq_intervalIntegral_8 (D : CHMSPricing.SpmMatroid.ValueDist)
    {θ : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) :
    D.cdf θ = ∫ x in D.lo..θ, D.f x := by
  have hle : D.lo ≤ θ := hθ.1
  have hhi : θ ≤ D.hi := hθ.2
  have hlaw : D.law (Set.Iic θ) =
      ∫⁻ x in Set.Icc D.lo θ, ENNReal.ofReal (D.f x) := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ measurableSet_Iic]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic θ ∩ Set.Icc D.lo D.hi = Set.Icc D.lo θ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨hx1, hx2, _⟩ => ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ => ⟨hx2, hx1, hx2.trans hhi⟩⟩
    rw [hinter]
  have hint_icc : IntegrableOn D.f (Set.Icc D.lo θ) volume := by
    have hI : IntegrableOn D.f (Set.Ioc D.lo θ) volume :=
      (D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hle, hhi⟩)))).1
    exact hI.congr_set_ae Ioc_ae_eq_Icc.symm
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc D.lo θ)), 0 ≤ D.f x := by
    refine ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => ?_)
    exact (D.f_pos x ⟨hx.1, hx.2.trans hhi⟩).le
  have htoReal : (∫⁻ x in Set.Icc D.lo θ, ENNReal.ofReal (D.f x)).toReal =
      ∫ x in Set.Icc D.lo θ, D.f x :=
    (integral_eq_lintegral_of_nonneg_ae hnn hint_icc.aestronglyMeasurable).symm
  rw [CHMSPricing.SpmMatroid.ValueDist.cdf, hlaw, htoReal]
  rw [intervalIntegral.integral_of_le hle]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma cdf_mono_and_bounds (D : CHMSPricing.SpmMatroid.ValueDist) :
    Monotone D.cdf ∧ (∀ x, 0 ≤ D.cdf x ∧ D.cdf x ≤ 1) ∧
      D.cdf D.lo = 0 ∧ D.cdf D.hi = 1 := by
  have hlaw_univ : D.law Set.univ = 1 := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ MeasurableSet.univ]
    rw [Measure.restrict_univ]
    have hI : IntegrableOn D.f (Set.Icc D.lo D.hi) volume :=
      D.f_intervalIntegrable.1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc D.lo D.hi)), 0 ≤ D.f x :=
      ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (D.f_pos x hx).le)
    have hlint : ∫⁻ x in Set.Icc D.lo D.hi, ENNReal.ofReal (D.f x) =
        ENNReal.ofReal (∫ x in Set.Icc D.lo D.hi, D.f x) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI hnn]
    have hint_eq : ∫ x in Set.Icc D.lo D.hi, D.f x = 1 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le D.lo_lt_hi.le]
      exact D.f_integral
    rw [hlint, hint_eq, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  refine ⟨fun a b hab => ?_, fun x => ⟨ENNReal.toReal_nonneg, ?_⟩, ?_, ?_⟩
  · exact ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.Iic_subset_Iic.mpr hab))
  · exact (ENNReal.toReal_mono (by simp) (measure_mono (Set.subset_univ _))).trans_eq (by simp)
  · rw [cdf_eq_intervalIntegral_8 D (Set.left_mem_Icc.mpr D.lo_lt_hi.le),
      intervalIntegral.integral_same]
  · rw [cdf_eq_intervalIntegral_8 D (Set.right_mem_Icc.mpr D.lo_lt_hi.le), D.f_integral]

private lemma cdf_continuousOn (D : CHMSPricing.SpmMatroid.ValueDist) :
    ContinuousOn D.cdf (Set.Icc D.lo D.hi) := by
  have hint_uicc : IntegrableOn D.f (Set.uIcc D.lo D.hi) volume := by
    rw [Set.uIcc_of_le D.lo_lt_hi.le]
    exact D.f_intervalIntegrable.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hcont_prim : ContinuousOn (fun x => ∫ t in D.lo..x, D.f t) (Set.Icc D.lo D.hi) := by
    simpa [Set.uIcc_of_le D.lo_lt_hi.le] using
      intervalIntegral.continuousOn_primitive_interval hint_uicc
  exact hcont_prim.congr (fun θ hθ => cdf_eq_intervalIntegral_8 D hθ)

private lemma UEn_props (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (n : ℕ) :
    (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ UEn D η n θ ∧ UEn D η n θ ≤ 1) ∧
    (∀ θ ∈ Set.Icc D.lo D.hi, ∀ t ∈ Set.Icc D.lo θ,
      UEn D η n θ ≤ QE D n 1 t + η * (θ - t)) ∧
    ContinuousOn (UEn D η n) (Set.Icc D.lo D.hi) := by
  rcases cdf_mono_and_bounds D with ⟨hcdf_mono, hcdf_b, _, _⟩
  have hQE_nn : ∀ x, 0 ≤ QE D n 1 x := fun x => by
    simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, Nat.sub_zero, one_mul]
    exact pow_nonneg (hcdf_b x).1 _
  have hQE_le : ∀ x, QE D n 1 x ≤ 1 := fun x => by
    simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, Nat.sub_zero, one_mul]
    exact pow_le_one₀ (hcdf_b x).1 (hcdf_b x).2
  have hQE_mono : Monotone (QE D n 1) := fun x y hxy => by
    simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
      pow_zero, mul_one, Nat.sub_zero, one_mul]
    exact pow_le_pow_left₀ (hcdf_b x).1 (hcdf_mono hxy) _
  have hBdd : ∀ θ ∈ Set.Icc D.lo D.hi,
      BddBelow ((fun t => QE D n 1 t + η * (θ - t)) '' Set.Icc D.lo θ) := by
    intro θ _
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have := hQE_nn t
    have : 0 ≤ η * (θ - t) := mul_nonneg hη.le (sub_nonneg.mpr ht.2)
    linarith
  have hle_t : ∀ θ ∈ Set.Icc D.lo D.hi, ∀ t ∈ Set.Icc D.lo θ,
      UEn D η n θ ≤ QE D n 1 t + η * (θ - t) := by
    intro θ hθ t ht
    simp only [UEn, formula2]
    exact (min_le_right _ _).trans (csInf_le (hBdd θ hθ) ⟨t, ht, rfl⟩)
  have hbounds : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ UEn D η n θ ∧ UEn D η n θ ≤ 1 := by
    intro θ hθ
    refine ⟨?_, ?_⟩
    · simp only [UEn, formula2]
      refine le_min ?_ ?_
      · have := hQE_nn D.lo
        have : 0 ≤ η * (θ - D.lo) := mul_nonneg hη.le (sub_nonneg.mpr hθ.1)
        linarith
      · refine le_csInf ⟨_, ⟨θ, ⟨hθ.1, le_rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        have := hQE_nn t
        have : 0 ≤ η * (θ - t) := mul_nonneg hη.le (sub_nonneg.mpr ht.2)
        linarith
    · calc UEn D η n θ ≤ QE D n 1 θ + η * (θ - θ) := hle_t θ hθ θ ⟨hθ.1, le_rfl⟩
        _ = QE D n 1 θ := by ring
        _ ≤ 1 := hQE_le θ
  have hmono_lip : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, x ≤ y →
      0 ≤ UEn D η n y - UEn D η n x ∧ UEn D η n y - UEn D η n x ≤ η * (y - x) := by
    intro x hx y hy hxy
    refine ⟨?_, ?_⟩
    · simp only [sub_nonneg, UEn, formula2]
      refine le_min ?_ ?_
      · exact (min_le_left _ _).trans (by nlinarith)
      · refine le_csInf ⟨_, ⟨y, ⟨hy.1, le_rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        rcases le_or_gt t x with htx | hxt
        · exact (min_le_right _ _).trans ((csInf_le (hBdd x hx) ⟨t, ⟨ht.1, htx⟩, rfl⟩).trans (by nlinarith))
        · have h1 : min (QE D n 1 D.lo + η * (x - D.lo))
              (sInf ((fun t => QE D n 1 t + η * (x - t)) '' Set.Icc D.lo x)) ≤ QE D n 1 x :=
            (min_le_right _ _).trans ((csInf_le (hBdd x hx) ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩).trans (by ring_nf; rfl))
          have h2 : QE D n 1 x ≤ QE D n 1 t + η * (y - t) := by
            have := hQE_mono hxt.le
            have : 0 ≤ η * (y - t) := mul_nonneg hη.le (sub_nonneg.mpr ht.2)
            linarith
          exact h1.trans h2
    · have hsub : UEn D η n y - η * (y - x) ≤ UEn D η n x := by
        simp only [UEn, formula2]
        refine le_min ?_ ?_
        · have := min_le_left (QE D n 1 D.lo + η * (y - D.lo))
              (sInf ((fun t => QE D n 1 t + η * (y - t)) '' Set.Icc D.lo y))
          linarith
        · refine le_csInf ⟨_, ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          have ht_y : t ∈ Set.Icc D.lo y := ⟨ht.1, ht.2.trans hxy⟩
          have hyt := hle_t y hy t ht_y
          simp only [UEn, formula2] at hyt
          dsimp only
          linarith
      linarith
  have hcont : ContinuousOn (UEn D η n) (Set.Icc D.lo D.hi) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / η, div_pos hε hη, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · obtain ⟨h0, h1⟩ := hmono_lip x hx y hy hle
      have hxy' : y - x < ε / η := (abs_lt.mp hxy).2
      rw [abs_of_nonneg h0]
      calc UEn D η n y - UEn D η n x ≤ η * (y - x) := h1
        _ < η * (ε / η) := mul_lt_mul_of_pos_left hxy' hη
        _ = ε := mul_div_cancel₀ ε hη.ne'
    · obtain ⟨h0, h1⟩ := hmono_lip y hy x hx hle
      have hxy' : x - y < ε / η := by linarith [(abs_lt.mp hxy).1]
      rw [abs_sub_comm, abs_of_nonneg h0]
      calc UEn D η n x - UEn D η n y ≤ η * (x - y) := h1
        _ < η * (ε / η) := mul_lt_mul_of_pos_left hxy' hη
        _ = ε := mul_div_cancel₀ ε hη.ne'
  exact ⟨hbounds, hle_t, hcont⟩

theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (b1lo b1hi b2 : ℝ)
    (hA : Assumption1 D b1lo b1hi b2) :
    ∀ ε > 0, ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ n ≥ N0,
      (n : ℝ) * ∫ θ, UEn D η n θ ∂D.law ≤ 1 - Real.exp (-1) + ε := by
  rcases hA with ⟨hb1lo, _, _, hfA⟩
  rcases cdf_mono_and_bounds D with ⟨hcdf_mono, hcdf_b, hcdf_lo, hcdf_hi⟩
  have hcdf_cont := cdf_continuousOn D
  have hf_cont : ContinuousOn D.f (Set.Icc D.lo D.hi) := fun θ hθ => by
    rcases hfA θ hθ with ⟨_, _, d, hd, _⟩
    exact hd.continuousWithinAt
  have hlaw_univ : D.law Set.univ = 1 := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ MeasurableSet.univ]
    rw [Measure.restrict_univ]
    have hI : IntegrableOn D.f (Set.Icc D.lo D.hi) volume :=
      D.f_intervalIntegrable.1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc D.lo D.hi)), 0 ≤ D.f x :=
      ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (D.f_pos x hx).le)
    have hlint : ∫⁻ x in Set.Icc D.lo D.hi, ENNReal.ofReal (D.f x) =
        ENNReal.ofReal (∫ x in Set.Icc D.lo D.hi, D.f x) :=
      (ofReal_integral_eq_lintegral_ofReal hI hnn).symm
    have hint_eq : ∫ x in Set.Icc D.lo D.hi, D.f x = 1 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le D.lo_lt_hi.le]
      exact D.f_integral
    rw [hlint, hint_eq, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  have hlaw_compl : D.law (Set.Icc D.lo D.hi)ᶜ = 0 := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ measurableSet_Icc.compl]
    rw [Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  intro ε hε
  refine ⟨max 10 (Nat.ceil (25 * η / (ε * b1lo))), le_trans (by omega) (le_max_left _ _), fun n hn => ?_⟩
  have hn10 : 10 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ceil : 25 * η / (ε * b1lo) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hn))
  -- Find θn ∈ [D.lo, D.hi] with D.cdf θn = 1 - 5 / n
  have htarget_mem : (1 - 5 / (n : ℝ)) ∈ Set.Icc (D.cdf D.lo) (D.cdf D.hi) := by
    rw [hcdf_lo, hcdf_hi]
    constructor
    · have : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
      rw [sub_nonneg, div_le_one hn_pos]
      exact this
    · linarith [show (0 : ℝ) ≤ 5 / n by positivity]
  obtain ⟨θn, hθn_icc, hθn_cdf⟩ :=
    intermediate_value_Icc D.lo_lt_hi.le hcdf_cont htarget_mem
  -- Bound D.hi - θn ≤ 5 / (n * b1lo)
  have hdiff_le : D.hi - θn ≤ 5 / ((n : ℝ) * b1lo) := by
    have hcdf_sub : D.cdf D.hi - D.cdf θn = ∫ x in θn..D.hi, D.f x := by
      rw [cdf_eq_intervalIntegral_8 D (Set.right_mem_Icc.mpr D.lo_lt_hi.le),
        cdf_eq_intervalIntegral_8 D hθn_icc]
      have h1 : IntervalIntegrable D.f volume D.lo θn :=
        D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl hθn_icc)))
      have h2 : IntervalIntegrable D.f volume θn D.hi :=
        D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl hθn_icc)) Set.right_mem_uIcc)
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hlb : (D.hi - θn) * b1lo ≤ ∫ x in θn..D.hi, D.f x := by
      have hconst : ∫ _ in θn..D.hi, b1lo = (D.hi - θn) * b1lo := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hθn_icc.2 intervalIntegrable_const ?_ ?_
      · exact D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl hθn_icc)) Set.right_mem_uIcc)
      · intro x hx
        exact (hfA x ⟨hθn_icc.1.trans hx.1, hx.2⟩).1
    rw [hcdf_hi, hθn_cdf] at hcdf_sub
    have hle5 : (D.hi - θn) * b1lo ≤ 5 / (n : ℝ) := by linarith
    have hle5' : (D.hi - θn) * b1lo * (n : ℝ) ≤ 5 := (le_div_iff₀ hn_pos).mp hle5
    rw [le_div_iff₀ (mul_pos hn_pos hb1lo)]
    linarith
  -- Integrability of UEn
  obtain ⟨hU_b, hU_le_t, hU_cont⟩ := UEn_props D η hη n
  have hU_int : Integrable (UEn D η n) D.law := by
    have hae : AEStronglyMeasurable (UEn D η n) D.law := by
      have h1 : AEStronglyMeasurable (UEn D η n) (D.law.restrict (Set.Icc D.lo D.hi)) :=
        hU_cont.aestronglyMeasurable measurableSet_Icc
      have hrestr : D.law.restrict (Set.Icc D.lo D.hi) = D.law := by
        rw [Measure.restrict_eq_self_of_ae_mem]
        exact ae_iff.mpr hlaw_compl
      rwa [hrestr] at h1
    refine Integrable.of_bound hae 1 ?_
    filter_upwards [ae_iff.mpr hlaw_compl] with θ hθ
    rw [Real.norm_of_nonneg (hU_b θ hθ).1]
    exact (hU_b θ hθ).2
  -- Split D.law integral at θn using Iic θn and (Iic θn)ᶜ
  have hsplit : ∫ θ, UEn D η n θ ∂D.law =
      ∫ θ in Set.Iic θn, UEn D η n θ ∂D.law + ∫ θ in (Set.Iic θn)ᶜ, UEn D η n θ ∂D.law :=
    (integral_add_compl measurableSet_Iic hU_int).symm
  -- Compute ∫ θ in Set.Iic θn, QE D n 1 θ ∂D.law
  have hpiece1 : ∫ θ in Set.Iic θn, UEn D η n θ ∂D.law ≤ (1 - 5 / (n : ℝ)) ^ n / (n : ℝ) := by
    have hQE_int : Integrable (QE D n 1) (D.law.restrict (Set.Iic θn)) := by
      have hmeas : AEStronglyMeasurable (QE D n 1) (D.law.restrict (Set.Iic θn)) := by
        have : QE D n 1 = fun θ => D.cdf θ ^ (n - 1) := by ext θ; simp [QE]
        rw [this]
        have hmono_pow : Monotone (fun θ => D.cdf θ ^ (n - 1)) := fun a b hab =>
          pow_le_pow_left₀ (hcdf_b a).1 (hcdf_mono hab) _
        exact hmono_pow.measurable.aestronglyMeasurable
      refine Integrable.of_bound hmeas 1 (ae_of_all _ fun θ => ?_)
      simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
        pow_zero, mul_one, Nat.sub_zero, one_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (pow_nonneg (hcdf_b θ).1 _)]
      exact pow_le_one₀ (hcdf_b θ).1 (hcdf_b θ).2
    have hle1 : ∫ θ in Set.Iic θn, UEn D η n θ ∂D.law ≤
        ∫ θ in Set.Iic θn, QE D n 1 θ ∂D.law := by
      refine setIntegral_mono_ae_restrict hU_int.integrableOn hQE_int ?_
      have hae : ∀ᵐ θ ∂D.law, θ ∈ Set.Icc D.lo D.hi := ae_iff.mpr hlaw_compl
      filter_upwards [ae_restrict_of_ae hae] with θ hθ_icc
      calc UEn D η n θ ≤ QE D n 1 θ + η * (θ - θ) := hU_le_t θ hθ_icc θ ⟨hθ_icc.1, le_rfl⟩
        _ = QE D n 1 θ := by ring
    have hcomp1 : ∫ θ in Set.Iic θn, QE D n 1 θ ∂D.law = (1 - 5 / (n : ℝ)) ^ n / (n : ℝ) := by
      have hwith : ∫ θ in Set.Iic θn, QE D n 1 θ ∂D.law =
          ∫ θ in Set.Icc D.lo θn, D.f θ * QE D n 1 θ := by
        have hfun : (fun x => ENNReal.ofReal (D.f x)) = fun x => ((Real.toNNReal (D.f x) : ℝ≥0) : ℝ≥0∞) := by
          ext x; rfl
        rw [CHMSPricing.SpmMatroid.ValueDist.law, hfun,
          setIntegral_withDensity_eq_setIntegral_smul₀ (D.f_measurable.real_toNNReal.aemeasurable.restrict)
            (QE D n 1) measurableSet_Iic]
        rw [Measure.restrict_restrict measurableSet_Iic]
        have hinter : Set.Iic θn ∩ Set.Icc D.lo D.hi = Set.Icc D.lo θn := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
          exact ⟨fun ⟨hx1, hx2, _⟩ => ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ => ⟨hx2, hx1, hx2.trans hθn_icc.2⟩⟩
        rw [hinter]
        refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
        have hx_pos : 0 ≤ D.f x := (D.f_pos x ⟨hx.1, hx.2.trans hθn_icc.2⟩).le
        simp [NNReal.smul_def, Real.coe_toNNReal _ hx_pos]
      rw [hwith, ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hθn_icc.1]
      have hcont_pow : ContinuousOn (fun x => D.cdf x ^ n / (n : ℝ)) (Set.Icc D.lo θn) :=
        ((hcdf_cont.mono (Set.Icc_subset_Icc_right hθn_icc.2)).pow n).div_const _
      have hderiv_pow : ∀ θ ∈ Set.Ioo D.lo θn,
          HasDerivAt (fun x => D.cdf x ^ n / (n : ℝ)) (D.f θ * QE D n 1 θ) θ := by
        intro θ hθ
        have hθ_icc : θ ∈ Set.Icc D.lo D.hi := ⟨hθ.1.le, hθ.2.le.trans hθn_icc.2⟩
        have hI : HasDerivAt (fun u => ∫ x in D.lo..u, D.f x) (D.f θ) θ := by
          have hint : IntervalIntegrable D.f volume D.lo θ :=
            D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
              (Set.mem_uIcc.mpr (Or.inl hθ_icc)))
          have hmeas : StronglyMeasurableAtFilter D.f (nhds θ) volume :=
            D.f_measurable.stronglyMeasurable.stronglyMeasurableAtFilter
          have hcont_at : ContinuousAt D.f θ :=
            (hf_cont θ hθ_icc).continuousAt (Icc_mem_nhds hθ.1 (hθ.2.trans_le hθn_icc.2))
          exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
        have hcdf_d : HasDerivAt D.cdf (D.f θ) θ := by
          refine hI.congr_of_eventuallyEq ?_
          filter_upwards [Icc_mem_nhds hθ.1 (hθ.2.trans_le hθn_icc.2)] with u hu
          exact cdf_eq_intervalIntegral_8 D hu
        have hp : HasDerivAt (fun x => D.cdf x ^ n / (n : ℝ))
            (((n : ℝ) * D.cdf θ ^ (n - 1) * D.f θ) / (n : ℝ)) θ :=
          (hcdf_d.pow n).div_const (n : ℝ)
        have hval : ((n : ℝ) * D.cdf θ ^ (n - 1) * D.f θ) / (n : ℝ) = D.f θ * QE D n 1 θ := by
          simp only [QE, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, Nat.cast_one,
            pow_zero, mul_one, Nat.sub_zero, one_mul]
          field_simp
        rwa [hval] at hp
      have hint_df : IntervalIntegrable (fun θ => D.f θ * QE D n 1 θ) volume D.lo θn := by
        have hQEc : ContinuousOn (QE D n 1) (Set.Icc D.lo D.hi) := by
          have : QE D n 1 = fun θ => D.cdf θ ^ (n - 1) := by ext θ; simp [QE]
          rw [this]; exact hcdf_cont.pow (n - 1)
        exact ((hf_cont.mono (Set.Icc_subset_Icc_right hθn_icc.2)).mul
          (hQEc.mono (Set.Icc_subset_Icc_right hθn_icc.2))).intervalIntegrable_of_Icc hθn_icc.1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hθn_icc.1 hcont_pow hderiv_pow hint_df]
      rw [hθn_cdf, hcdf_lo, zero_pow (by omega : n ≠ 0), zero_div, sub_zero]
    exact hle1.trans_eq hcomp1
  -- Second piece: ≤ ((1 - 5/n)^(n-1) + η * (D.hi - θn)) * (5 / n)
  have hpiece2 : ∫ θ in (Set.Iic θn)ᶜ, UEn D η n θ ∂D.law ≤
      ((1 - 5 / (n : ℝ)) ^ (n - 1) + η * (5 / ((n : ℝ) * b1lo))) * (5 / (n : ℝ)) := by
    have hconst_int : Integrable (fun _ => (1 - 5 / (n : ℝ)) ^ (n - 1) + η * (5 / ((n : ℝ) * b1lo)))
        (D.law.restrict (Set.Iic θn)ᶜ) := integrable_const _
    have hle2 : ∫ θ in (Set.Iic θn)ᶜ, UEn D η n θ ∂D.law ≤
        ∫ _ in (Set.Iic θn)ᶜ, ((1 - 5 / (n : ℝ)) ^ (n - 1) + η * (5 / ((n : ℝ) * b1lo))) ∂D.law := by
      refine setIntegral_mono_ae_restrict hU_int.integrableOn hconst_int ?_
      have hae : ∀ᵐ θ ∂D.law, θ ∈ Set.Icc D.lo D.hi := ae_iff.mpr hlaw_compl
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Iic.compl] with θ hθ_icc hθ_gt
      simp only [Set.mem_compl_iff, Set.mem_Iic, not_le] at hθ_gt
      have h1 := hU_le_t θ hθ_icc θn ⟨hθn_icc.1, hθ_gt.le⟩
      have hQE_val : QE D n 1 θn = (1 - 5 / (n : ℝ)) ^ (n - 1) := by
        simp [QE, hθn_cdf]
      rw [hQE_val] at h1
      have hdiff_θ : θ - θn ≤ 5 / ((n : ℝ) * b1lo) := by linarith [hθ_icc.2]
      nlinarith
    have hmeas_compl : D.law.real (Set.Iic θn)ᶜ = 5 / (n : ℝ) := by
      rw [measureReal_def]
      have hcompl_eq : D.law (Set.Iic θn)ᶜ = 1 - D.law (Set.Iic θn) := by
        rw [measure_compl measurableSet_Iic (measure_ne_top D.law _), hlaw_univ]
      rw [hcompl_eq, ENNReal.toReal_sub_of_le (measure_mono (Set.subset_univ _) |>.trans_eq hlaw_univ)
        ENNReal.one_ne_top, ENNReal.toReal_one]
      change 1 - D.cdf θn = 5 / (n : ℝ)
      rw [hθn_cdf]
      ring
    calc ∫ θ in (Set.Iic θn)ᶜ, UEn D η n θ ∂D.law
        ≤ ∫ _ in (Set.Iic θn)ᶜ, ((1 - 5 / (n : ℝ)) ^ (n - 1) + η * (5 / ((n : ℝ) * b1lo))) ∂D.law := hle2
      _ = ((1 - 5 / (n : ℝ)) ^ (n - 1) + η * (5 / ((n : ℝ) * b1lo))) * D.law.real (Set.Iic θn)ᶜ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ = ((1 - 5 / (n : ℝ)) ^ (n - 1) + η * (5 / ((n : ℝ) * b1lo))) * (5 / (n : ℝ)) := by
          rw [hmeas_compl]
  -- Combine estimates!
  have hexp_bound : (1 - 5 / (n : ℝ)) ^ n ≤ Real.exp (-5) := by
    have h1 : 0 ≤ 1 - 5 / (n : ℝ) := by
      have : (5 : ℝ) ≤ n := by exact_mod_cast (by omega : 5 ≤ n)
      rw [sub_nonneg, div_le_one hn_pos]
      exact this
    have h2 : 1 - 5 / (n : ℝ) ≤ Real.exp (-5 / (n : ℝ)) := by
      have hexp := Real.add_one_le_exp (-5 / (n : ℝ))
      linarith [show -5 / (n : ℝ) + 1 = 1 - 5 / (n : ℝ) by ring]
    calc (1 - 5 / (n : ℝ)) ^ n ≤ (Real.exp (-5 / (n : ℝ))) ^ n := pow_le_pow_left₀ h1 h2 n
      _ = Real.exp ((n : ℝ) * (-5 / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-5) := by congr 1; field_simp
  have hexp_bound1 : (1 - 5 / (n : ℝ)) ^ (n - 1) ≤ 2 * Real.exp (-5) := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 5 / (n : ℝ) := by
      have : (10 : ℝ) ≤ n := by exact_mod_cast hn10
      have : 5 / (n : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hn_pos two_pos]; linarith
      linarith
    have hpow : (1 - 5 / (n : ℝ)) ^ n = (1 - 5 / (n : ℝ)) ^ (n - 1) * (1 - 5 / (n : ℝ)) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpos_pow : 0 ≤ (1 - 5 / (n : ℝ)) ^ (n - 1) := pow_nonneg (by linarith) _
    nlinarith
  have hexp_5_lt : 11 * Real.exp (-5) ≤ 1 - Real.exp (-1) := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hexp_neg1 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by norm_num) h2
    have hexp_neg5 : Real.exp (-5) = (Real.exp (-1)) ^ 5 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hexp_neg1_pos : 0 < Real.exp (-1) := Real.exp_pos _
    have hp5 : (Real.exp (-1)) ^ 5 < (1 / 2 : ℝ) ^ 5 := by gcongr
    linarith
  have h25_le : 25 * η / ((n : ℝ) * b1lo) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hn_pos hb1lo)]
    have : 25 * η ≤ (n : ℝ) * (ε * b1lo) := (div_le_iff₀ (mul_pos hε hb1lo)).mp hn_ceil
    linarith
  calc (n : ℝ) * ∫ θ, UEn D η n θ ∂D.law
      = (n : ℝ) * (∫ θ in Set.Iic θn, UEn D η n θ ∂D.law +
          ∫ θ in (Set.Iic θn)ᶜ, UEn D η n θ ∂D.law) := by rw [hsplit]
    _ ≤ (n : ℝ) * ((1 - 5 / (n : ℝ)) ^ n / (n : ℝ) +
          ((1 - 5 / (n : ℝ)) ^ (n - 1) + η * (5 / ((n : ℝ) * b1lo))) * (5 / (n : ℝ))) := by
        gcongr
    _ = (1 - 5 / (n : ℝ)) ^ n + 5 * (1 - 5 / (n : ℝ)) ^ (n - 1) + 25 * η / ((n : ℝ) * b1lo) := by
        field_simp; ring
    _ ≤ Real.exp (-5) + 5 * (2 * Real.exp (-5)) + ε := by linarith
    _ = 11 * Real.exp (-5) + ε := by ring
    _ ≤ 1 - Real.exp (-1) + ε := by linarith
