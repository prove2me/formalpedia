-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_LineFuller_lineFuller_cuspU_13808d2c32b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:47.806681+00:00
-- url     : https://prove2.me/submissions/da1393e6-ca06-46fd-a424-26a255886b4b

import Mathlib
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_83.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GaussCM
import Definitions.hex_2e.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_TwistVecLinearIndependent
import Definitions.hex_68.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_Objects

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
  GroundTheory.Heights₂.Heights.LowerBoundFree.Line GroundTheory.Heights₂.Heights.NineStatements.Twist
open scoped Matrix
open GroundTheory.Heights₂.Heights.NineStatements.LineFuller
variable (II : IntersectionSystem)
  (hII : ∀ W : Ideal (MRing (PBlk 2)), IsArithVar W 1 → 0 ≤ II Unit (PBlk 2) W 1 ![fsLine 2])
namespace GroundTheory.Heights₂.Heights.NineStatements.LineFuller
theorem _root_.solution (z : (Σ _ : Unit, Fin 2) → ℂ) : (lineFuller II hII).cuspU z = 0 := by
  simp [FullerData.cuspU, lineFuller, Real.iSup_of_isEmpty]
end GroundTheory.Heights₂.Heights.NineStatements.LineFuller
