-- Prove2me | solution 1 for GlobalTheory.T.upper_mul_eq_mul_diamond_diag_gamma1InterGamma0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:29:53.197556+00:00
-- url     : https://prove2.me/submissions/bfb24471-010f-4e5f-b647-1c1d07c37634

import Mathlib
import Definitions.hex_bd.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperMulEqMulDiamondDiagGamma1InterGamma0
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_3a.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperMulEqMulDiamondDiagGamma1InterGamma0Statement
import Theorems.hex_2a.hex_5d.Thm_GlobalTheory_Hk_upper_mul_eq_mul_diamond_diag


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm
open GlobalTheory.HeckeFamilyMatrices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l q j : ℕ) (σ γ : SL(2, ℤ)), q.Prime → ¬ q ∣ N * l → GlobalTheory.Hk.IsDia N l q σ → j < q → γ ∈ GlobalTheory.Hk.lev N l → (q : ℤ) ∣ mat γ 0 0 + j * mat γ 1 0 → ∃ γ' ∈ GlobalTheory.Hk.lev N l, !![(1 : ℤ), (j : ℤ); 0, (q : ℤ)] * mat γ = mat γ' * (mat σ * dg q 1) := by
  first | exact @GlobalTheory.Hk.upper_mul_eq_mul_diamond_diag | exact GlobalTheory.Hk.upper_mul_eq_mul_diamond_diag | (intros; apply GlobalTheory.Hk.upper_mul_eq_mul_diamond_diag <;> assumption)
end _root_.GlobalTheory.T
