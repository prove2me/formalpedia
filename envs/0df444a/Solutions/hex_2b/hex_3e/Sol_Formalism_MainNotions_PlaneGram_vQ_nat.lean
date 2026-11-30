-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.vQ_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:35:08.165888+00:00
-- url     : https://prove2.me/submissions/21661be9-9f13-4f8b-afd7-45e95b86f929

import Definitions.hex_87.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_LiftBoundOfHypotheses
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Theorems.hex_30.hex_0d.Thm_Formalism_MainNotions_PlaneGram_vQ_apply
import Theorems.hex_11.hex_77.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_natCast_padicVal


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
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution (hp : p.Prime) (S : Formalism.MainNotions.G.UniformizedDVR p O) (n : ℕ) (hn : n ≠ 0) :
    vQ p S (n : Formalism.MainNotions.G.KK O) = ((padicValNat p n : ℚ) : WithTop ℚ) := by
  rw [vQ_apply]
  exact valuation_natCast_padicVal hp S n hn
end Formalism.MainNotions.PlaneGram
