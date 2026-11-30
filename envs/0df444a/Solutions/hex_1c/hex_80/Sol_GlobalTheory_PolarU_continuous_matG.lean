-- Prove2me | solution 1 for GlobalTheory.PolarU.continuous_matG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:19:08.896183+00:00
-- url     : https://prove2.me/submissions/a8009a60-f5ce-4154-9ced-e7cb66446232

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Matrix
variable {p q : ℕ}
namespace GlobalTheory.PolarU
theorem _root_.solution (T : GrpData p q) : Continuous (matG T) := by
  show Continuous fun x => ((T.cov x : GL (Ix p q) ℂ) : Mat p q)
  exact Units.continuous_val.comp (continuous_fst.comp T.emb.continuous)
end GlobalTheory.PolarU
