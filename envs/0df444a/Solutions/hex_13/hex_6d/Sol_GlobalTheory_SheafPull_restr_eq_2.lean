-- Prove2me | solution 2 for GlobalTheory.SheafPull.restr_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:54:01.123925+00:00
-- url     : https://prove2.me/submissions/f4f8aff3-aff2-4623-9e36-7bcbc2f093b6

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
theorem solution {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j) :
    restr hj = hj.sheafPullback AddCommGrpCat.{u} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
