-- Prove2me | solution 1 for GlobalTheory.ChernCalc.GradedForm.dbarCoh_grF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:57:46.689194+00:00
-- url     : https://prove2.me/submissions/e62f6faa-7e70-40ad-aa3c-c252930956b0

import Mathlib
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_35.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormFieldDbarCohomologousTwoConnectionsStatement
import Definitions.hex_29.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameEventuallyFrameNearComplexPointStatement
import Definitions.hex_7b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorLowerTriangularConjStatement
import Definitions.hex_5e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorPosDefPropertiesStatement
import Definitions.hex_0e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramLowerTriangularFactorGradedLengthSmoothStatement
import Definitions.hex_8d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormTriangularEqEsymmFirstChernFormsStatement
import Definitions.hex_94.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlaggedBundleMetricSmoothUnitEtaleChartStatement
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolomorphicUnitMatrixAtRationalMatrixValuesStatement
import Definitions.hex_c1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFlagGradedLineChernFormsSmoothDbarClosed
import Theorems.hex_24.hex_e5.Thm_GlobalTheory_ChernCalc_GradedForm_isGramPair_lineGram
import Theorems.hex_e3.hex_df.Thm_GlobalTheory_ChernCalc_GradedForm_chernFld_lineGram
import Theorems.hex_1d.hex_e0.Thm_GlobalTheory_Reg_atlas
import Theorems.hex_03.hex_f1.Thm_GlobalTheory_T_chernFormField_dbarCohomologous_two_connections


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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernCalc GlobalTheory.ChernCalc.GradedForm
variable {F : Type} [Field F] {σ : F →+* ℂ} {X : Var F} {ι : Type} {m : ι → ℕ}
variable [Finite ι] {E : Fr (ratOf X) m m} {H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ}
namespace GlobalTheory.ChernCalc.GradedForm
theorem _root_.solution : ∀ (F : Type) [Field F] (σ : F →+* ℂ) (X : Var F) (ι : Type) [Finite ι] (m : ι → ℕ)
    (E : Fr (ratOf X) m m) (H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ), IsMetricFr E H →
    ∀ x : Root m, DbarCoh (atlas X σ) (grF E H x) (grF E H x) := by
  intro F _ σ X ι _ m E H h x
  rw [← chernFld_lineGram h x]
  exact GlobalTheory.T.chernFormField_dbarCohomologous_two_connections _ _ _ _ _ _ (isGramPair_lineGram h x) 1
end GlobalTheory.ChernCalc.GradedForm
