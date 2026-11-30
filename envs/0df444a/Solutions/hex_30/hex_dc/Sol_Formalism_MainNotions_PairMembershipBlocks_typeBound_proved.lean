-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.typeBound_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:22:19.298764+00:00
-- url     : https://prove2.me/submissions/bcec9f02-1ed7-4862-853b-035b6d3f78a5

import Definitions.hex_d5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_TypeBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_95.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_TypeBd
import Theorems.hex_34.hex_68.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_field


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) : TypeBound := by

  have hV := Formalism.MainNotions.G.GLWeightTheory.valuation_field D
  unfold Formalism.MainNotions.CovariantDegrees.ValuationLemmaField Formalism.MainNotions.CovariantDegrees.ShaLengthVersionTwo at hV
  unfold TypeBound
  intro K _ _ ι _ LL n _ S e he _ G lam hne
  obtain ⟨hval, hlam⟩ := hV.2 K ι LL n S e he
  exact ⟨fun M hM => (hlam G M).1 hM lam hne, fun th hth => (hval G th).1 hth lam hne⟩
end Formalism.MainNotions.PairMembershipBlocks
