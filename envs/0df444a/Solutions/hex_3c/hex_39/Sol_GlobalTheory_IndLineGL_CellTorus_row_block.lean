-- Prove2me | solution 1 for GlobalTheory.IndLineGL.CellTorus.row_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:22:31.213752+00:00
-- url     : https://prove2.me/submissions/a9c6e861-28ff-4ef8-80f6-d734a1586024

import Mathlib
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCentralScalarDistinctGeometricLemmaCells
import Definitions.hex_57.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacter
import Theorems.hex_61.hex_81.Thm_GlobalTheory_IndLineGL_CellTorus_modExp_three_zero
import Theorems.hex_5d.hex_b9.Thm_GlobalTheory_IndLineGL_CellTorus_modExp_three_two
import Theorems.hex_1a.hex_0c.Thm_GlobalTheory_IndLineGL_CellTorus_row_scalar
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL GlobalTheory.IndLineGL.CellTorus
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndLineGL.CellTorus
theorem _root_.solution (χ : kˣ →* ℂˣ) (n : ℕ) (d : Fin 3 → ℕ) {X : Type} [Fintype X] [DecidableEq X]
    (e : (Σ j, Fin (d j)) ≃ X) (t₁ t₂ : kˣ) (Q : Levi k fun j : Fin 3 => Fin (d j))
    (hQ0 : Q 0 = Matrix.GeneralLinearGroup.scalar (Fin (d 0)) t₁) (hQ1 : Q 1 = 1)
    (hQ2 : Q 2 = Matrix.GeneralLinearGroup.scalar (Fin (d 2)) t₂)
    (hn : d 0 + d 1 + d 2 = n) (h0 : d 0 ≤ 1) (h2 : d 2 ≤ 1) :
    (deltaHalf k (fun j => Fin (d j)) Q)⁻¹ * χ (Matrix.GeneralLinearGroup.det (leviEmb k e Q)) =
      ((χ * absPow k ((1 - (n : ℂ)) / 2)) t₁) ^ d 0 * ((χ * absPow k (((n : ℂ) - 1) / 2)) t₂) ^ d 2 := by
  rw [deltaHalf_apply, det_leviEmb, Fin.prod_univ_three, Fin.prod_univ_three, hQ0, hQ1, hQ2,
    Matrix.GeneralLinearGroup.det_scalar, Matrix.GeneralLinearGroup.det_scalar, map_one, Fintype.card_fin,
    Fintype.card_fin]
  exact row_scalar χ n (d 0) (d 1) (d 2) hn h0 h2 _ _ _ (modExp_three_zero d) (modExp_three_two d) t₁ t₂
end GlobalTheory.IndLineGL.CellTorus
