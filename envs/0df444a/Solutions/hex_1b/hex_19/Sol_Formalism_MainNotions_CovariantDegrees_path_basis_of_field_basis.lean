-- Prove2me | solution 1 for Formalism.MainNotions.CovariantDegrees.path_basis_of_field_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:15.990144+00:00
-- url     : https://prove2.me/submissions/34da6418-e72a-425b-bf45-3e45c498f810

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ca.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_ObjPol
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.CovariantDegrees
attribute [instance] GLMod.fi GLMod.de
attribute [instance] ColFam.fJ ColFam.dJ
namespace Formalism.MainNotions.CovariantDegrees
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : PathBasisOverRing D) : PathColumnBasis D := by
  unfold PathColumnBasis HyperplaneRank
  intro O _ _ _ N n _ LL B
  exact h O N n LL B
end Formalism.MainNotions.CovariantDegrees
