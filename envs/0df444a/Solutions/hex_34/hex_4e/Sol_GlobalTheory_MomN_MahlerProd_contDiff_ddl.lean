-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.contDiff_ddl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:25.23931+00:00
-- url     : https://prove2.me/submissions/4ae06642-e71e-46a9-8175-20a5a3ca9d0a

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_87.hex_0c.Thm_GlobalTheory_MomN_MahlerProd_contDiff_dd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution {κ : Type} (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) :
    ∀ L : List κ, ContDiff ℂ ∞ (ddl v L f)
  | [] => hf
  | a :: L => contDiff_dd (v a) (solution v hf L)
end GlobalTheory.MomN.MahlerProd
