-- Prove2me | solution 2 for GlobalTheory.SheafPull.injective_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:02:43.035853+00:00
-- url     : https://prove2.me/submissions/9c464883-40c1-4b93-87eb-eecafc7fcc70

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
variable {X Y Z : TopCat.{u}}
namespace GlobalTheory.SheafPull
theorem _root_.solution (f : Y ⟶ X) (I : AbSheaf Y) [Injective I] : Injective ((push f).obj I) :=
  have := (preservesFiniteLimits_sheafPullback f).preservesFiniteLimits WalkingCospan
  have := preservesMonomorphisms_of_preservesLimitsOfShape
    ((Opens.map f).sheafPullback AddCommGrpCat.{u} (Opens.grothendieckTopology X)
      (Opens.grothendieckTopology Y))
  Injective.injective_of_adjoint
    ((Opens.map f).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _) I
end GlobalTheory.SheafPull
