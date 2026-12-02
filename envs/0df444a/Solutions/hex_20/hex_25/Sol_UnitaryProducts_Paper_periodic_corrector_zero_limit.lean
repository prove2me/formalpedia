-- Prove2me | solution 1 for UnitaryProducts.Paper.periodic_corrector_zero_limit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:54:56.87581+00:00
-- url     : https://prove2.me/submissions/d82190c3-66b7-44b0-a835-7006686b9bf9

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Theorems.hex_41.hex_44.Thm_UnitaryProducts_Separation_analyticAt_frameMult_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology
open Complex Real Set Filter MeasureTheory Matrix
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (a : ℂ) :
    Tendsto (fun x : ℝ ↦ (UnitaryProducts.Corrector.frameMult x : ℂ) * a)
      (𝓝[≠] 0) (𝓝 (a / 12)) ∧
    (∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 2 / 2 - 1 / 24) * a)
      ((τ : ℂ) * a) τ) ∧
    ((1 / 2 : ℂ) ^ 2 / 2 - 1 / 24) * a = a / 12 ∧
    ((-1 / 2 : ℂ) ^ 2 / 2 - 1 / 24) * a = a / 12 := by
  refine ⟨?_, fun τ ↦ ?_, by ring, by ring⟩
  · have hc := (Complex.continuous_ofReal.continuousAt.comp
      UnitaryProducts.Separation.analyticAt_frameMult_zero.continuousAt).mul_const a
    have he : ((UnitaryProducts.Corrector.frameMult 0 : ℝ) : ℂ) * a = a / 12 := by
      simp only [UnitaryProducts.Corrector.frameMult]; push_cast; ring
    simpa only [Function.comp_def, he] using hc.mono_left nhdsWithin_le_nhds
  · have ht : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 τ := by simpa using (hasDerivAt_id' τ).ofReal_comp
    have h1 := (((ht.pow 2).div_const (2 : ℂ)).sub_const (1 / 24 : ℂ)).mul_const a
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    try simp only [pow_one, mul_one, sub_zero, Nat.cast_ofNat]
    ring
end UnitaryProducts.Paper
