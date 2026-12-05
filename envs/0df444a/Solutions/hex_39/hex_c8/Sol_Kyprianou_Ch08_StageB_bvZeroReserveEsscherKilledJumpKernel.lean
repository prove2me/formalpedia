-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bvZeroReserveEsscherKilledJumpKernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:44:40.73289+00:00
-- url     : https://prove2.me/submissions/f0c5609f-4bd0-478e-8e95-78f7851a2f61

import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal
set_option autoImplicit false

/-- The triangular integration region for zero-reserve, bounded-variation ruin:
    for fixed negative jump z, the pre-jump reserve is in (0,-z). -/
private theorem ruin_triangle (ν : Measure ℝ) [SFinite ν]
    (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ y in Ioi (0 : ℝ), ∫⁻ z in Iio (-y), G z ∂ν ∂volume) =
      ∫⁻ z in Iio (0 : ℝ), G z * ENNReal.ofReal (-z) ∂ν := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  let f : ℝ → ℝ → ℝ≥0∞ := fun y z => (Iio (-y)).indicator G z
  have hmSet : MeasurableSet {p : ℝ × ℝ | p.2 < -p.1} :=
    measurableSet_lt measurable_snd measurable_fst.neg
  have hf : Measurable (Function.uncurry f) := by
    have h := (hG.comp measurable_snd).indicator hmSet
    convert h using 1
    funext p
    simp only [Function.uncurry, f, Set.indicator_apply, mem_Iio, mem_setOf_eq,
      Function.comp_apply]
  change (∫⁻ y, ∫⁻ z in Iio (-y), G z ∂ν ∂μ) = _
  simp_rw [← lintegral_indicator measurableSet_Iio]
  change (∫⁻ y, ∫⁻ z, f y z ∂ν ∂μ) =
    ∫⁻ z, (Iio (0 : ℝ)).indicator (fun z => G z * ENNReal.ofReal (-z)) z ∂ν
  rw [lintegral_lintegral_swap hf.aemeasurable]
  apply lintegral_congr
  intro z
  have hsection : (fun y => f y z) = fun y => (Iio (-z)).indicator (fun _ => G z) y := by
    funext y
    simp only [f, Set.indicator_apply, mem_Iio]
    have hh : z < -y ↔ y < -z := by constructor <;> intro h <;> linarith
    simp only [hh]
  rw [hsection, lintegral_indicator_const measurableSet_Iio]
  change G z * (volume : Measure ℝ).restrict (Ioi 0) (Iio (-z)) = _
  rw [Measure.restrict_apply measurableSet_Iio]
  have hI : Iio (-z) ∩ Ioi 0 = Ioo 0 (-z) := by
    ext y
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]
  rw [hI, Real.volume_Ioo, sub_zero]
  by_cases hz : z < 0
  · simp [Set.indicator_apply, hz]
  · simp [Set.indicator_apply, hz, ENNReal.ofReal_of_nonpos
      (neg_nonpos.mpr (le_of_not_gt hz))]

/-- The integrated zero-reserve jump reward against the half-line killed
    potential. The Esscher factors of the pre-jump reserve cancel. -/
private theorem weighted_ruin_triangle (ν : Measure ℝ) [SFinite ν] (c a : ℝ) (ha : 0 ≤ a) :
    (∫⁻ y, ∫⁻ z in Iio (-y), ENNReal.ofReal (Real.exp (c * (y + z))) ∂ν
      ∂((volume.restrict (Ici (0 : ℝ))).withDensity
        (fun y => ENNReal.ofReal (Real.exp (-(c * y)) * a)))) =
      ENNReal.ofReal a *
        ∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (c * z)) *
          ENNReal.ofReal (-z) ∂ν := by
  let G : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (c * z))
  let D : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-(c * y)) * a)
  let I : ℝ → ℝ≥0∞ := fun y =>
    ∫⁻ z in Iio (-y), ENNReal.ofReal (Real.exp (c * (y + z))) ∂ν
  have hG : Measurable G := by fun_prop
  have hD : Measurable D := by fun_prop
  have hI : Measurable I := by
    let s : Set (ℝ × ℝ) := {p | p.2 < -p.1}
    let F : ℝ × ℝ → ℝ≥0∞ := s.indicator
      (fun p => ENNReal.ofReal (Real.exp (c * (p.1 + p.2))))
    have hs : MeasurableSet s := measurableSet_lt measurable_snd measurable_fst.neg
    have hF : Measurable F := by
      refine Measurable.indicator ?_ hs
      fun_prop
    convert hF.lintegral_prod_right' (ν := ν) using 1
    funext y
    dsimp only [I]
    rw [← lintegral_indicator measurableSet_Iio]
    rfl
  have hInner (y : ℝ) :
      I y = ENNReal.ofReal (Real.exp (c * y)) * ∫⁻ z in Iio (-y), G z ∂ν := by
    unfold I
    simp only [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg (c * y))]
    exact lintegral_const_mul _ hG
  have hCancel (y : ℝ) :
      D y * I y = ENNReal.ofReal a * ∫⁻ z in Iio (-y), G z ∂ν := by
    rw [hInner, ← mul_assoc]
    change ENNReal.ofReal (Real.exp (-(c * y)) * a) *
          ENNReal.ofReal (Real.exp (c * y)) * _ = _
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) ha)]
    rw [mul_right_comm (Real.exp (-(c * y))) a (Real.exp (c * y)),
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hK : Measurable (fun y => ∫⁻ z in Iio (-y), G z ∂ν) := by
    let s : Set (ℝ × ℝ) := {p | p.2 < -p.1}
    have hs : MeasurableSet s := measurableSet_lt measurable_snd measurable_fst.neg
    have hF := ((hG.comp measurable_snd).indicator hs).lintegral_prod_right' (ν := ν)
    convert hF using 1
    funext y
    rw [← lintegral_indicator measurableSet_Iio]
    rfl
  change (∫⁻ y, I y ∂((volume.restrict (Ici (0 : ℝ))).withDensity D)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hD hI]
  simp only [Pi.mul_apply, hCancel]
  rw [← restrict_Ioi_eq_restrict_Ici, lintegral_const_mul _ hK, ruin_triangle ν G hG]

/-- Zero-reserve discounted Esscher crossing kernel for the actual killed
    resolvent, expressed by the exponentially tilted first jump moment. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    [SFinite D.triplet.levyMeasure] (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q : ℝ) (hq : 0 ≤ q) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let c := Phi ψ q
    ∃ U : Measure ℝ, IsHalflineKilledResolvent P (shifted D.X 0) q U ∧
      (∫⁻ y, ∫⁻ z in Iio (-y), ENNReal.ofReal (Real.exp (c * (y + z)))
        ∂D.triplet.levyMeasure ∂U) =
        ENNReal.ofReal d⁻¹ *
          ∫⁻ z in Iio (0 : ℝ), ENNReal.ofReal (Real.exp (c * z)) *
            ENNReal.ofReal (-z) ∂D.triplet.levyMeasure := by
  dsimp only
  obtain ⟨U, hU, hden⟩ :=
    source_result8_8_v2 Ω P D ψ W hψ hW q 0 hq le_rfl
  obtain ⟨hd, hWzero⟩ :=
    (source_result8_6_v3 Ω P D ψ W hψ hW q hq).2 hBV
  have hden' : U = ((volume : Measure ℝ).restrict (Ici 0)).withDensity
      (fun y => ENNReal.ofReal (Real.exp (-(Phi ψ q * y)) * W q 0)) := by
    rw [hden]
    simp only [← restrict_Ioi_eq_restrict_Ici]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    have hyn : 0 - y < 0 := by
      rw [zero_sub]
      exact neg_neg_of_pos (show 0 < y from hy)
    rw [killedHalflineDensity, (hW q hq).2.1 _ hyn, sub_zero, neg_mul]
  refine ⟨U, hU, ?_⟩
  rw [hden', hWzero]
  exact weighted_ruin_triangle D.triplet.levyMeasure _ _ (inv_nonneg.mpr hd.le)
