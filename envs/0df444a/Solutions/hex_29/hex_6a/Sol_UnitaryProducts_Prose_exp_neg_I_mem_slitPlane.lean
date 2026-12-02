-- Prove2me | solution 1 for UnitaryProducts.Prose.exp_neg_I_mem_slitPlane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:28:25.272673+00:00
-- url     : https://prove2.me/submissions/3485ae8b-0132-4234-9f79-0b6cb91e9f20

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_65.hex_66.Thm_UnitaryProducts_exp_mul_I_mem_argDomain
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {φ : ℝ} (hφ : φ ∈ Ioo (-π) π) :
    Complex.exp (-I * (φ : ℂ)) ∈ Complex.slitPlane := by
  have hangle : |(-φ) - 0| < π := by
    rw [sub_zero, abs_neg]
    exact abs_lt.mpr hφ
  have hh := exp_mul_I_mem_argDomain hangle
  have he : -I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * I := by push_cast; ring
  rw [he]
  simpa only [argDomain, neg_zero, ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    Set.mem_setOf_eq] using hh
end UnitaryProducts.Prose
