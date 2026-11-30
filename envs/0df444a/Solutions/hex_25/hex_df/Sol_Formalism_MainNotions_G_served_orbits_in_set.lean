-- Prove2me | solution 1 for Formalism.MainNotions.G.served_orbits_in_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:40:36.165027+00:00
-- url     : https://prove2.me/submissions/3318a865-0ff8-4c1f-9064-cdf07bb3a1ed

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero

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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.G
theorem _root_.solution (X : Inst D L) (K : Consts) (a b : HH D → ℤ) : ServedOrbitsContained X K a b := by
  intro p hc hs
  have hv : VV X K a b p = goodReps X p := by
    unfold VV
    exact if_pos ⟨hc, hs⟩
  exact hv ▸ Finset.Subset.refl (goodReps X p)
end Formalism.MainNotions.G
