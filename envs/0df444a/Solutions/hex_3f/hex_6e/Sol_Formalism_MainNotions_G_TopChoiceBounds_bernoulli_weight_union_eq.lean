-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.bernoulli_weight_union_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:35:39.471077+00:00
-- url     : https://prove2.me/submissions/d21ae063-99d5-48e6-8de0-a0228c10616c

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {α : Type*} [Fintype α] [DecidableEq α]
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {S R a b : Finset α} (δ : ℝ) (h : Disjoint S R) (ha : a ⊆ S) (hb : b ⊆ R) :
    δ ^ (a ∪ b).card * (1 - δ) ^ ((S ∪ R).card - (a ∪ b).card) =
      (δ ^ a.card * (1 - δ) ^ (S.card - a.card)) * (δ ^ b.card * (1 - δ) ^ (R.card - b.card)) := by
  have hab : Disjoint a b := disjoint_of_subset_left ha (disjoint_of_subset_right hb h)
  rw [card_union_of_disjoint hab, card_union_of_disjoint h]
  have h1 := card_le_card ha
  have h2 := card_le_card hb
  rw [show S.card + R.card - (a.card + b.card) = (S.card - a.card) + (R.card - b.card) by omega,
    pow_add, pow_add]
  ring
end Formalism.MainNotions.G.TopChoiceBounds
