-- Prove2me | solution 1 for GlobalTheory.ChernCalc.isForm_evalF_chernF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:37:01.872803+00:00
-- url     : https://prove2.me/submissions/cedd2c33-a452-4348-b937-770df5576622

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFieldDbarCohomologousTwoConnectionsStatement
import Definitions.hex_87.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramConnectionPairOfTwoFlaggedMetricsStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_18.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFormEvalRealPolyChernFormsFlaggedMetric
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas
import Theorems.hex_03.hex_f1.Thm_GlobalTheory_T_chernFormField_dbarCohomologous_two_connections
import Theorems.hex_6d.hex_86.Thm_GlobalTheory_T_isGramConnectionPair_of_two_flagged_metrics
import Theorems.hex_8c.hex_f2.Thm_GlobalTheory_T_smoothForms_calculus_holomorphicAtlas


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
open GlobalTheory GlobalTheory.ChernCalc
namespace GlobalTheory.ChernCalc
theorem _root_.solution : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (ι : Type) [Finite ι] (m k : ι → ℕ)
    (E : Fr (ratOf X) m k) (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ), IsMetricFr E H →
    ∀ R : MvPolynomial (ι × ℕ) ℝ, (atlas X σ).IsForm (evalF (atlas X σ) (chernF E H) R) := by
  intro F _ σ X ι _ m k E H h R
  exact ((GlobalTheory.T.smoothForms_calculus_holomorphicAtlas _ _ (atlas X σ)).2.2.2.1 _ (chernF E H) R fun x =>
    (GlobalTheory.T.chernFormField_dbarCohomologous_two_connections _ _ (atlas X σ) _ _ _ (GlobalTheory.T.isGramConnectionPair_of_two_flagged_metrics F σ X ι m k E H H h h x.1) x.2).1).1
end GlobalTheory.ChernCalc
