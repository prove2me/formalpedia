-- Prove2me | solution 1 for GlobalTheory.T.integralConjugateSL2Int_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:28:05.004111+00:00
-- url     : https://prove2.me/submissions/f9fb8079-4005-4359-a047-3b0246a67087

import Mathlib
import Definitions.hex_31.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralConjugateSL2IntLaws
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_50.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralConjugateSL2IntLawsStatement
import Theorems.hex_04.hex_db.Thm_GlobalTheory_KZ_cj_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : (∀ (m : Matrix (Fin 2) (Fin 2) ℤ) (M : ℕ), 0 < m.det → ∀ δ ∈ CongruenceSubgroup.Gamma (M * m.det.natAbs), m * (δ : Matrix (Fin 2) (Fin 2) ℤ) = (cj m δ : Matrix (Fin 2) (Fin 2) ℤ) * m ∧ cj m δ ∈ CongruenceSubgroup.Gamma M) ∧ (∀ γ δ : SL(2, ℤ), cj (γ : Matrix (Fin 2) (Fin 2) ℤ) δ = γ * δ * γ⁻¹) ∧ (∀ (m : Matrix (Fin 2) (Fin 2) ℤ) (δ δ' : SL(2, ℤ)), 0 < m.det → m * (δ : Matrix (Fin 2) (Fin 2) ℤ) = (δ' : Matrix (Fin 2) (Fin 2) ℤ) * m → ∀ z ∈ Hs, mob (toGQ m) (mob (ofSL δ) z) = mob (ofSL δ') (mob (toGQ m) z)) := by
  first | exact @GlobalTheory.KZ.cj_laws | exact GlobalTheory.KZ.cj_laws | (intros; apply GlobalTheory.KZ.cj_laws <;> assumption)
end _root_.GlobalTheory.T
