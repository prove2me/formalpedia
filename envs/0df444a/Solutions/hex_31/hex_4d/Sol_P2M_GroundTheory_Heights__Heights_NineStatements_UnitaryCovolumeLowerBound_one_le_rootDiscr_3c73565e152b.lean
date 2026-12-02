-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryCovolumeLowerBound_one_le_rootDiscr_3c73565e152b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:36:36.800721+00:00
-- url     : https://prove2.me/submissions/c94a423d-5bb8-4023-af5e-85d2e36320d1

import Mathlib
import Definitions.hex_47.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ULogBound
import Definitions.hex_d6.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CocycleZeroMemInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace UnitaryCovolumeLowerBound
theorem _root_.solution (Em : Type) [Field Em] [NumberField Em] : 1 ≤ rootDiscr Em := by
  unfold rootDiscr
  refine Real.one_le_rpow ?_ (by positivity)
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero Em)
end UnitaryCovolumeLowerBound
end GroundTheory.Heights₂.Heights.NineStatements
