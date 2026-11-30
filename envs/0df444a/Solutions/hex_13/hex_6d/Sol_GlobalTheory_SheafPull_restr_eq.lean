-- Prove2me | solution 1 for GlobalTheory.SheafPull.restr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:07:01.652697+00:00
-- url     : https://prove2.me/submissions/9e6f624d-e30d-4493-ae22-62aa994ebce8

import Mathlib
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FreeYonedaHomEquivFreeToPullbackComp
import Definitions.hex_df.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PushComparisonBijectiveOfIsClosedEmbedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Abelian Opposite Limits TopologicalSpace
universe w w' w'' u
noncomputable section
open GlobalTheory
open GlobalTheory.SheafPull
open SheafLES Flasque
variable {X Y : TopCat.{u}}
namespace GlobalTheory.SheafPull
theorem _root_.solution {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j) :
    restr hj = hj.sheafPullback AddCommGrpCat.{u} := rfl
end GlobalTheory.SheafPull
