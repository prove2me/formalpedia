-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.negAdj_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:45:08.670305+00:00
-- url     : https://prove2.me/submissions/7c9c96ca-53ab-483b-951d-b6295c6601f6

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Theorems.hex_40.hex_7a.Thm_GlobalTheory_RadicalAlg_negAdj_apply
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.RadicalAlg
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) : negAdj ε X = X ↔ inG ε X := by
  rw [negAdj_apply, inG]
  constructor
  · intro h
    nth_rewrite 2 [← h]
    rw [mul_neg, ← mul_assoc, ← mul_assoc, Jm_mul_self, one_mul, add_neg_cancel]
  · intro h
    rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, neg_neg, ← mul_assoc, Jm_mul_self, one_mul]
end GlobalTheory.RadicalAlg
