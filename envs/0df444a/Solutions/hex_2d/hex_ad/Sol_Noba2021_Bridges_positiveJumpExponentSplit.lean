-- Prove2me | solution 1 for Noba2021.Bridges.positiveJumpExponentSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:04:30.739933+00:00
-- url     : https://prove2.me/submissions/e3e4bea2-fd26-4795-a8ab-db857da0fa86

import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (h0 : μ {0} = 0)
    (hF : μ (Ioi 0) < ⊤) (ξ : ℝ) :
    let g (z : ℝ) : ℂ := if |z| < 1 then (z:ℂ) else 0
    (∫ z, levyCompensatedIntegrand ξ z ∂μ) =
      (∫ z in Iio 0, levyCompensatedIntegrand ξ z ∂μ) +
        (∫ z in Ioi 0, Complex.exp ((z:ℂ)*(ξ:ℂ)*Complex.I)-1 ∂μ) -
        (ξ:ℂ)*Complex.I*(∫ z in Ioi 0, g z ∂μ) := by
  dsimp only
  let μp := μ.restrict (Ioi 0)
  let μn := μ.restrict (Iio 0)
  let g (z : ℝ) : ℂ := if |z| < 1 then (z:ℂ) else 0
  let f := levyCompensatedIntegrand ξ
  let J (z : ℝ) := Complex.exp ((z:ℂ)*(ξ:ℂ)*Complex.I)-1
  let c : ℂ := (ξ:ℂ)*Complex.I
  letI : IsFiniteMeasure μp := ⟨by simpa only [μp,Measure.restrict_apply_univ] using hF⟩
  have hn : ∀ᵐ z : ℝ ∂μ, z ≠ 0 := by
    apply ae_iff.mpr
    have H : {z : ℝ | ¬ z ≠ 0} = {0} := by ext z; simp
    rw [H]
    exact h0
  have he : μ.restrict (Iio (0:ℝ))ᶜ = μp := by
    apply Measure.restrict_congr_set
    filter_upwards [hn] with z hz
    apply propext
    change (¬ z < 0) ↔ 0 < z
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) hz.symm,fun h => h.not_gt⟩
  have hsplit : μ = μn+μp := by
    have H := Measure.restrict_add_restrict_compl (μ := μ)
      (show MeasurableSet (Iio (0:ℝ)) from measurableSet_Iio)
    rw [he] at H
    exact H.symm
  have hgm : Measurable g := Measurable.ite
    (measurableSet_lt continuous_abs.measurable measurable_const)
    Complex.continuous_ofReal.measurable measurable_const
  have hgi : Integrable g μp := Integrable.of_bound hgm.aestronglyMeasurable 1
    (Eventually.of_forall (fun z => by
      unfold g
      split_ifs with h
      · simpa only [Complex.norm_real,Real.norm_eq_abs] using h.le
      · simp))
  have hfi : Integrable f μ := ProbabilityTheory.integrable_levyCompensatedIntegrand hμ ξ
  have hfp : Integrable f μp := hfi.restrict
  have hfn : Integrable f μn := hfi.restrict
  have hj : J = fun z => f z+c*g z := by
    funext z
    unfold J f c g levyCompensatedIntegrand
    split_ifs <;> push_cast <;> ring
  have hjI : Integrable J μp := hj ▸ (hfp.add (hgi.const_mul c))
  change (∫ z, f z ∂μ) = (∫ z, f z ∂μn)+(∫ z, J z ∂μp)-c*(∫ z, g z ∂μp)
  rw [hsplit,integral_add_measure hfn hfp,hj,integral_add hfp (hgi.const_mul c),
    integral_const_mul]
  ring
