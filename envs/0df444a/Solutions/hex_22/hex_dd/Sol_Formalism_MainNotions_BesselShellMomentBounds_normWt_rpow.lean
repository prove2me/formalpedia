-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.normWt_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:40:57.300312+00:00
-- url     : https://prove2.me/submissions/127d892d-3f11-4d0e-83d3-5fab0f3a46af

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_da.hex_77.Thm_Formalism_MainNotions_BesselShellMomentBounds_WLoc_nonneg
import Theorems.hex_24.hex_65.Thm_Formalism_MainNotions_BesselShellMomentBounds_normWt_eq_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.S.TopsChoicePartA Formalism.MainNotions.S.Pv.Frames
variable (D : D7)
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (T T' : ℕ) (γ : Point D.host.E (D.R.rS + 1)) (p : ℝ) :
    normWt D T T' γ ^ p = ∏ v, WLoc D T T' v γ ^ p := by
  rw [normWt_eq_prod]
  exact (Real.finset_prod_rpow _ _ (fun v _ => WLoc_nonneg D T T' v γ) p).symm
end Formalism.MainNotions.BesselShellMomentBounds
