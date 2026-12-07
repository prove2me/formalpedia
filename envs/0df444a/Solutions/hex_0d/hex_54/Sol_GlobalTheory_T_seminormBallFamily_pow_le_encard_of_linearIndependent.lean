-- Prove2me | solution 1 for GlobalTheory.T.seminormBallFamily_pow_le_encard_of_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:27:12.925134+00:00
-- url     : https://prove2.me/submissions/476f625f-f611-49c5-aedb-77da01b25ef9

import Mathlib
import Definitions.hex_1e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeminormBallFamilyPowLeEncardOfLinearIndependent
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_72.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeminormBallFamilyPowLeEncardOfLinearIndependentStatement
import Theorems.hex_09.hex_9d.Thm_GlobalTheory_VolBr_isBallFam_pow_le_encard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.VolBr
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [AddCommGroup G] (Λ : AddSubgroup G) (B : ℝ → Set G), IsBallFam Λ B → ∀ (r Q : ℕ) (R : ℝ) (v : Fin r → G), 0 ≤ R → LinearIndependent ℤ v → (∀ j, v j ∈ B R) → ((Q ^ r : ℕ) : ℕ∞) ≤ (B (r * Q * R)).encard := by
  first | exact @GlobalTheory.VolBr.isBallFam_pow_le_encard | exact GlobalTheory.VolBr.isBallFam_pow_le_encard | (intros; apply GlobalTheory.VolBr.isBallFam_pow_le_encard <;> assumption)
end _root_.GlobalTheory.T
