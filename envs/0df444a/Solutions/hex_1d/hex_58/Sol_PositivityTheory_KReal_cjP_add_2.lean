-- Prove2me | solution 2 for PositivityTheory.KReal.cjP_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:14:33.896718+00:00
-- url     : https://prove2.me/submissions/52c98f56-6201-494b-bda1-9198c93a6136

import Definitions.hex_55.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreGraph
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Definitions.hex_5d.hex_26.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreProj
import Definitions.hex_55.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreNonv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
variable {p q r s : ℕ}
theorem solution (P Q : Pol p q r s) : cjP (P + Q) = cjP P + cjP Q := by 
  first | rfl | exact map_add _ _ _
