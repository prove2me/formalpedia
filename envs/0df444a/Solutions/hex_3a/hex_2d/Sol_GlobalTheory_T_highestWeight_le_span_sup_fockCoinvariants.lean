-- Prove2me | solution 1 for GlobalTheory.T.highestWeight_le_span_sup_fockCoinvariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:38:40.969617+00:00
-- url     : https://prove2.me/submissions/5a1c5f57-4cf6-4daa-bb1c-45d47b300cdc

import Mathlib
import Definitions.hex_78.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightLeSpanSupFockCoinvariants
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_48.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightLeSpanSupFockCoinvariantsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_e3.hex_b4.Thm_GlobalTheory_HoweR_hw_le_span_sup_coinv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℚ) (μ' : Ix R S → ℚ), JointShape P Q R S (fun _ => x) μ' → ∃ f₀ : Formalism.BasicNotions.TH.Pol P Q R S, hwSub (fockAct2 P Q R S) μ' ≤ Submodule.span ℂ {f₀} ⊔ coinv P Q R S (x : ℂ) := by
  first | exact @GlobalTheory.HoweR.hw_le_span_sup_coinv | exact GlobalTheory.HoweR.hw_le_span_sup_coinv | (intros; apply GlobalTheory.HoweR.hw_le_span_sup_coinv <;> assumption)
end _root_.GlobalTheory.T
