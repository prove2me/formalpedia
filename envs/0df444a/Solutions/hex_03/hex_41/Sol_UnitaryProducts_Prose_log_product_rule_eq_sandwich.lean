-- Prove2me | solution 1 for UnitaryProducts.Prose.log_product_rule_eq_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:11.15366+00:00
-- url     : https://prove2.me/submissions/2640ab66-7c60-472b-8568-3f3b566c7512

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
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
theorem _root_.solution {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (V D : A) (u : ℝ) (hu : IsUnit (1 + u • (V - 1))) :
    D * walkLogResolvent V u + (V - 1) *
      (-u • (walkLogResolvent V u * D * walkLogResolvent V u)) =
      walkLogResolvent V u * D * walkLogResolvent V u := by
  let Z := walkLogResolvent V u
  have hsum : Z + u • ((V - 1) * Z) = 1 := by
    calc
      _ = (1 + u • (V - 1)) * Z := by rw [add_mul, one_mul, smul_mul_assoc]
      _ = 1 := Ring.mul_inverse_cancel _ hu
  have hid : Z = 1 - u • ((V - 1) * Z) := eq_sub_iff_add_eq.mpr hsum
  change D * Z + (V - 1) * (-u • (Z * D * Z)) = Z * D * Z
  calc
    _ = (1 - u • ((V - 1) * Z)) * D * Z := by
      simp only [sub_eq_add_neg, add_mul, neg_mul, one_mul, smul_mul_assoc,
        mul_smul_comm, neg_smul, mul_neg, mul_assoc]
    _ = _ := by rw [← hid]
end UnitaryProducts.Prose
