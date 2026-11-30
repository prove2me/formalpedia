-- Prove2me | solution 1 for GlobalTheory.RunIn.ScalSize.size_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:07:44.732682+00:00
-- url     : https://prove2.me/submissions/55fed3cb-6f6d-450d-9bf6-ba7946c97873

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RamifiedPrimePowersSizeBounds
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLatticeWeightScalarNeZeroAndLogBoundsStatement
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunScalarsNeZeroAndLogBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.ScalSize
variable {D : D7} {j : ℕ}
namespace GlobalTheory.RunIn.ScalSize
theorem _root_.solution (w : WeightFamilies.Wt D j) :
    w.size = (WeightAlgebra.DF w : ℝ) + (D.R.f : ℝ) * ((max (D.R.sigW j).2 1 : ℕ) : ℝ) * (D.R.r : ℝ) * (w.n : ℝ) + 1 := by
  unfold WeightFamilies.Wt.size WeightAlgebra.DF degP
  push_cast
  ring
end GlobalTheory.RunIn.ScalSize
