-- Prove2me | solution 1 for GlobalTheory.SemiHaar.countable_subgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T20:53:18.144602+00:00
-- url     : https://prove2.me/submissions/8113b536-e20b-4dbe-b663-521b50698029

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_eb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasIsMulLeftInvariant
import Definitions.hex_ac.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemiMeasFiniteOnCompactsAndOpenPos
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function GlobalTheory.MixPer
open scoped Pointwise NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SemiHaar
namespace GlobalTheory.SemiHaar
theorem _root_.solution {G : Type} [Group G] (Γ N : Subgroup G) [Countable Γ] : Countable (Γ.subgroupOf N) := by
  refine Function.Injective.countable (f := fun x : Γ.subgroupOf N => (⟨((x : N) : G), x.2⟩ : Γ)) ?_
  intro a b h
  have h' : ((a : N) : G) = ((b : N) : G) := congrArg (fun y : Γ => (y : G)) h
  exact Subtype.ext (Subtype.ext h')
end GlobalTheory.SemiHaar
