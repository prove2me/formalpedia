-- Prove2me | solution 1 for UnitaryProducts.Paper.frameOp_eq_paper_value
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:26:58.881156+00:00
-- url     : https://prove2.me/submissions/c25c0637-ba2a-4c42-9a5f-2c21202c3966

module
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_70.hex_0d.Def_UnitaryProducts_Spectral_GapDistance
public import Mathlib.NumberTheory.ZetaValues
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Theorems.hex_1f.hex_d3.Thm_UnitaryProducts_Paper_frameMult_eq_partialFractions
public import Theorems.hex_19.hex_f4.Thm_UnitaryProducts_Paper_ne_two_pi_mul_of_abs_lt
public import Theorems.hex_7f.hex_07.Thm_UnitaryProducts_Paper_eigen_interval
public import Theorems.hex_39.hex_e8.Thm_UnitaryProducts_frameOp_eq_eigenbasis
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
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
noncomputable section
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution {h : 𝕄} (hh : h.IsHermitian) {w : ℝ}
    (hw : w < 2 * π) (hwid : ∀ p q, |hh.eigenvalues p - hh.eigenvalues q| ≤ w) (D : 𝕄) :
    frameOp h D = (exponentialOperators h hh D).2.2.1 := by
  rw [frameOp_eq_eigenbasis hh hw (eigen_interval hh hwid) D]
  dsimp only [exponentialOperators]
  congr 2
  ext p q
  simp only [Matrix.of_apply,
    frameMult_eq_partialFractions (ne_two_pi_mul_of_abs_lt ((hwid p q).trans_lt hw))]
end UnitaryProducts.Paper
