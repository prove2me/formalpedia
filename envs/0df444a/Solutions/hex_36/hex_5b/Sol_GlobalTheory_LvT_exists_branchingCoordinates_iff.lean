-- Prove2me | solution 1 for GlobalTheory.LvT.exists_branchingCoordinates_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:14:53.458421+00:00
-- url     : https://prove2.me/submissions/0971b4a6-00f3-4b49-bcfd-ba2f34a5cec3

import Mathlib
import Definitions.hex_d2.hex_74.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelChainSharpColumnValuationOwnChainIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsBranchingCoordinatesIff
import Theorems.hex_fb.hex_8c.Thm_GlobalTheory_LvT_branchingLaw_ofRecord_iff
import Theorems.hex_ad.hex_86.Thm_GlobalTheory_LvT_branchingCoordinates_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
variable {D : D7} {u : D.what₂.Word}
variable {X : Ch D u}
namespace GlobalTheory.LvT
theorem _root_.solution : (∃ P : Pend (own D u), ArchimedeanSignatureMatching P) ↔ ∃ P : Formalism.MainNotions.product_first_zeroth_parts.Pend D u, Formalism.MainNotions.product_first_zeroth_parts.ArchimedeanSignatureMatching P := by
  constructor
  · rintro ⟨P, hP⟩
    exact ⟨P.toRecord, (branchingCoordinates_iff P).2 hP⟩
  · rintro ⟨P, hP⟩
    exact ⟨Pend.ofRecord P, (branchingLaw_ofRecord_iff P).2 hP⟩
end GlobalTheory.LvT
