-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DimX_hyps_inhabited_f04cc0122aea
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:21:48.514158+00:00
-- url     : https://prove2.me/submissions/143046d1-e68e-4d72-9a77-72a6a8567f52

import Mathlib
import Definitions.hex_da.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsIntersectionFamily
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_89.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsDimX
import Theorems.hex_71.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ArithBezout_isArithVar_projLine__cd77cc611d02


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsArithVar PBlk)
namespace GroundTheory.Heights₂.Heights
namespace DimX
theorem _root_.solution : IsArithVar (⊥ : Ideal (MRing (PBlk 2))) (1 + 1) :=
  IndefiniteRowSideFullHecke.ArithBezout.isArithVar_projLine'
end DimX
end GroundTheory.Heights₂.Heights
