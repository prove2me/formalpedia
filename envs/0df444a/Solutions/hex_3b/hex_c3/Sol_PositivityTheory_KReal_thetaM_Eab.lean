-- Prove2me | solution 1 for PositivityTheory.KReal.thetaM_Eab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:58:38.994285+00:00
-- url     : https://prove2.me/submissions/3e34a413-5da7-4c8b-a795-6574a4e61b09

import Definitions.hex_55.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreGraph
import Definitions.hex_99.hex_52.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreDelta
import Definitions.hex_5d.hex_26.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreProj
import Definitions.hex_55.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreNonv
import Theorems.hex_27.hex_84.Thm_PositivityTheory_KReal_epsB_symm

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
variable {p q : ℕ}
namespace PositivityTheory.KReal
theorem _root_.solution (a b : Ix p q) : thetaM p q (Eab a b) = epsB a b • Eab b a := by
  ext i j
  simp only [thetaM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Eab, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : a = j <;> by_cases h2 : b = i
  · subst h1 h2
    simp [epsB_symm a b]
  all_goals simp [h1, h2]
end PositivityTheory.KReal
