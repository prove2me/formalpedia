-- Prove2me | solution 1 for GlobalTheory.T.fockCoinvariantKernel_stable_and_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:32:14.257461+00:00
-- url     : https://prove2.me/submissions/21f8ba5c-ee11-465f-abc9-635e67e06842

import Mathlib
import Definitions.hex_d4.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantKernelStableAndAdmissible
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_9c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantKernelStableAndAdmissibleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_15.hex_ef.Thm_GlobalTheory_HoweR_coinv_stab_adm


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
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℂ), Stab (fockAct2 P Q R S) (coinv P Q R S x) ∧ AdmMod (fockAct2 P Q R S) (coinv P Q R S x) := by
  first | exact @GlobalTheory.HoweR.coinv_stab_adm | exact GlobalTheory.HoweR.coinv_stab_adm | (intros; apply GlobalTheory.HoweR.coinv_stab_adm <;> assumption)
end _root_.GlobalTheory.T
