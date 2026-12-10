-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.modelLet_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:19:22.202204+00:00
-- url     : https://prove2.me/submissions/8ea17c7a-7833-418f-b3bc-a98c118929ae

import Definitions.hex_60.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DigOKAddInl
import Definitions.hex_03.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TouchCOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (v0 : TL J Dt.nL r × Fin r) : Dt.modelLet.vec (Dt.liftVar v0).1 = Dt.trueLet.vec v0.1 := by
  rcases v0 with ⟨⟨j, l | m⟩, a⟩ <;> rfl
end Formalism.MainNotions.PairMembershipBlocks
