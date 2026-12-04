-- Prove2me | solution 1 for largeJumpPositiveRatioFiniteIffV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:06:44.930483+00:00
-- url     : https://prove2.me/submissions/e468ee85-8119-4401-8f08-732822f7ad71

import Theorems.hex_10.hex_d9.Thm_truncatedNegativeLargeJumpMomentV2
import Theorems.hex_4c.hex_c8.Thm_Kyprianou_Ch07_Bridges_ratioIntegralFiniteUnderBoundedAdditiveDenominator
import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Definitions.hex_0e.hex_b8.Def_Kyprianou_Ch07_LevyTailTestsV2
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch07
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution
    (Pi : Measure Real)
    (hM : Pi {z : Real | 1 ≤ |z|} < ⊤)
    (hneg : 0 < Pi (Iio (-2:Real))) :
    let M := Pi.restrict {z : Real | 1 ≤ |z|}
    let F := (M univ)⁻¹ • M
    iidPositiveRatioTest F < ⊤ ↔ negativeDriftTailTestV2 Pi < ⊤ := by
  classical
  let C := {z : Real | 1 ≤ |z|}
  let M := Pi.restrict C
  let q := M univ
  let F := q⁻¹ • M
  let B := Iio (-2:Real)
  let d := Pi B
  let m := iidNegativeTruncatedMean M
  let b := negativeIntegratedTailV2 Pi
  have hC : MeasurableSet C := measurableSet_le measurable_const measurable_id.abs
  have hB : B ⊆ C := fun x hx => by
    have hx' : x < -2 := hx
    change 1 ≤ |x|
    rw [abs_of_neg (show x < 0 by linarith)]
    linarith
  have hMB : M B = d := by
    dsimp [M,d]
    rw [Measure.restrict_apply measurableSet_Iio,inter_eq_left.mpr hB]
  have hqtop : q < ⊤ := by
    dsimp [q,M]
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact hM
  have hdq : d ≤ q := by rw [← hMB]; exact measure_mono (subset_univ _)
  have hq0 : 0 < q := hneg.trans_le hdq
  have hqinv : q⁻¹ ≠ ⊤ := (ENNReal.inv_lt_top.2 hq0).ne
  have hScale : iidPositiveRatioTest F = iidPositiveRatioTest M := by
    have hden (x : Real) : iidNegativeTruncatedMean F x = q⁻¹ * m x := by
      change (∫⁻ z : Real, ENNReal.ofReal (min (max 0 (-z)) x) ∂ (q⁻¹ • M)) =
        q⁻¹ * ∫⁻ z : Real, ENNReal.ofReal (min (max 0 (-z)) x) ∂ M
      rw [lintegral_smul_measure,smul_eq_mul]
    unfold iidPositiveRatioTest
    simp_rw [hden]
    change (∫⁻ x,(ENNReal.ofReal x)/(q⁻¹*m x) ∂ (q⁻¹ • M).restrict (Ioi (0:Real))) =
      ∫⁻ x,(ENNReal.ofReal x)/(m x) ∂ M.restrict (Ioi (0:Real))
    rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul' _ _ hqinv]
    exact lintegral_congr fun x => by
      rw [← mul_div_assoc,ENNReal.mul_div_mul_left _ _ (ENNReal.inv_ne_zero.2 hqtop.ne) hqinv]
  have hdenDiff (x : Real) (hx : 2 < x) : m x = M (Iio 0) + b x :=
    truncatedNegativeLargeJumpMomentV2 Pi x (by linarith)
  have hBounds (x : Real) (hx : 2 < x) : d ≤ b x ∧ b x < ⊤ := by
    have hInf : (∫⁻ _ : Real in Ioo 1 2,d) = d := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
      norm_num
    have hb1 : d ≤ b x := by
      unfold b negativeIntegratedTailV2
      rw [← hInf]
      apply (lintegral_mono_ae (μ := volume.restrict (Ioo (1:Real) 2)) ?_).trans
        (lintegral_mono_set (Ioo_subset_Ioo_right hx.le))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact measure_mono (Iio_subset_Iio (show (-2:Real) ≤ -t by linarith [ht.2]))
    have hb2 : b x ≤ q * volume (Ioo 1 x) := by
      change (∫⁻ t : Real in Ioo 1 x,Pi (Iio (-t))) ≤ q * volume (Ioo 1 x)
      rw [← show (∫⁻ _ : Real in Ioo 1 x,q) = q*volume (Ioo 1 x) by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have hsub : Iio (-t) ⊆ C := by
        intro z hz
        have hz' : z < -t := hz
        change 1 ≤ |z|
        rw [abs_of_neg (show z < 0 by linarith [ht.1])]
        linarith [ht.1]
      rw [show q = Pi C by
        dsimp [q,M]
        rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]]
      exact measure_mono hsub
    exact ⟨hb1,hb2.trans_lt (ENNReal.mul_lt_top hqtop (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))⟩
  let R (x : Real) := ENNReal.ofReal x / m x
  have hsmall : (∫⁻ x in Ioc (0:Real) 2,R x ∂ M) < ⊤ := by
    let k := (2:ENNReal)/d
    have hk : k < ⊤ := ENNReal.div_lt_top (by norm_num) hneg.ne'
    have hUpper : ∀ᵐ x ∂ M.restrict (Ioc (0:Real) 2), R x ≤ k := by
      filter_upwards [ae_restrict_mem (μ := M) measurableSet_Ioc] with x hx
      have hx0 : 0 < x := hx.1
      have hx2 : x ≤ 2 := hx.2
      have hl : ENNReal.ofReal x * d ≤ m x := by
        have HH : ∀ z ∈ B, ENNReal.ofReal x ≤ ENNReal.ofReal (min (max 0 (-z)) x) := by
          intro z hz
          have hz' : z < -2 := hz
          rw [min_eq_right (le_max_right _ _ |>.trans' (show x ≤ -z by linarith))]
        calc
          ENNReal.ofReal x * d = ∫⁻ _ : Real in B, ENNReal.ofReal x ∂ M := by
            rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,hMB]
          _ ≤ ∫⁻ z in B, ENNReal.ofReal (min (max 0 (-z)) x) ∂ M :=
            lintegral_mono_ae ((ae_restrict_mem (μ := M) measurableSet_Iio).mono HH)
          _ ≤ m x := lintegral_mono' Measure.restrict_le_self le_rfl
      have hX : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.2 hx0).ne'
      have hdiv : ENNReal.ofReal x / (ENNReal.ofReal x*d) = (1:ENNReal)/d :=
        by simpa only [mul_one] using (ENNReal.mul_div_mul_left 1 d hX ENNReal.ofReal_ne_top)
      exact (ENNReal.div_le_div_left hl _).trans (hdiv.trans_le (by exact ENNReal.div_le_div_right (by norm_num) _))
    calc
      _ ≤ ∫⁻ _ : Real in Ioc (0:Real) 2,k ∂ M := lintegral_mono_ae hUpper
      _ = k * M (Ioc (0:Real) 2) := by
        rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      _ < ⊤ := ENNReal.mul_lt_top hk (lt_of_le_of_lt (measure_mono (subset_univ _)) hqtop)
  have hdomain : Ioi (0:Real) = Ioc 0 2 ∪ Ioi 2 := by
    ext x
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor <;> intro h
    · by_cases h' : x ≤ 2
      · exact Or.inl ⟨h,h'⟩
      · exact Or.inr (lt_of_not_ge h')
    · rcases h with h|h
      · exact h.1
      · linarith
  have hdisj : Disjoint (Ioc (0:Real) 2) (Ioi 2) := by
    rw [disjoint_left]
    exact fun _ hx hy => not_lt_of_ge hx.2 hy
  have hRlarge : M.restrict (Ioi (2:Real)) = Pi.restrict (Ioi 2) := by
    dsimp [M]
    rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr]
    intro z hz
    have hz' : (2:Real) < z := hz
    change 1 ≤ |z|
    rw [abs_of_pos (show 0<z by linarith)]
    linarith
  change iidPositiveRatioTest F < ⊤ ↔ _
  rw [hScale]
  change (∫⁻ x in Ioi (0:Real),R x ∂ M) < ⊤ ↔ _
  rw [hdomain,lintegral_union measurableSet_Ioi hdisj,ENNReal.add_lt_top]
  simp only [hsmall,true_and,hRlarge]
  have hInt : (∫⁻ x in Ioi (2:Real),R x ∂ Pi) =
      ∫⁻ x in Ioi (2:Real), ENNReal.ofReal x / (M (Iio 0) + b x) ∂ Pi := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := Pi) measurableSet_Ioi] with x hx
    change ENNReal.ofReal x / m x = _
    rw [hdenDiff x hx]
  rw [hInt]
  exact (Kyprianou.Ch07.Bridges.ratioIntegralFiniteUnderBoundedAdditiveDenominator
    (Pi.restrict (Ioi 2)) ENNReal.ofReal b (M (Iio 0)) d
    (lt_of_le_of_lt (measure_mono (subset_univ _)) hqtop) hneg (hdq.trans_lt hqtop)
    ((ae_restrict_mem (μ := Pi) measurableSet_Ioi).mono hBounds)).symm

