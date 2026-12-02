-- Prove2me | solution 1 for UnitaryProducts.PaperProof.commuting_diagonal_offdiagonal_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:44:20.676374+00:00
-- url     : https://prove2.me/submissions/9c9d825c-1c12-44d9-9d7f-edb6741f434a

module
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_5f.hex_d7.Def_UnitaryProducts_PaperProof_ExamplesProse
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (eig : Fin d → ℂ) (A : 𝕄)
    (hcomm : Commute (Matrix.diagonal eig) A) {p q : Fin d} (hne : eig p ≠ eig q) :
    A p q = 0 := by
  have hentry := congrFun (congrFun hcomm.eq p) q
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
  have hzero : (eig p - eig q) * A p q = 0 := by
    linear_combination hentry
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
end UnitaryProducts.PaperProof
