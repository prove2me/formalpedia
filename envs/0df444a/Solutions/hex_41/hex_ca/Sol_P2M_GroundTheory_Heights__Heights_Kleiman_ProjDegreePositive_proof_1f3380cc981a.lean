-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_proof_1f3380cc981a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:56:37.816692+00:00
-- url     : https://prove2.me/submissions/35481058-07a4-4ffd-928b-652a54e204a0

import Mathlib
import Definitions.hex_21.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StatementsDegreePos
import Definitions.hex_6b.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbertDimZero
import Definitions.hex_5f.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntersectionRecursion
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_01.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PProjDegreePositive
import Theorems.hex_56.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_pos_6be530f4ed5d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace ProjDegreePositive
theorem _root_.solution : ProjDegreePositive.Statement.{u} := by
  intro F _ ι₀ _ q D hq hd
  exact ProjDegreePositive.pos D q hq hd
end ProjDegreePositive
end GroundTheory.Heights₂.Heights.Kleiman
