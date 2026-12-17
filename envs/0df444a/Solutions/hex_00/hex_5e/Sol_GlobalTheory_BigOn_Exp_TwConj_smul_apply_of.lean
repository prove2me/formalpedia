-- Prove2me | solution 1 for GlobalTheory.BigOn.Exp.TwConj.smul_apply_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:45:53.461805+00:00
-- url     : https://prove2.me/submissions/95cbf556-8018-4e76-be8e-f3457bfa0322

import Mathlib
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_c9.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LevelOfOfSameBut
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_a0.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAlgebraicOfRoot
import Definitions.hex_8c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesVecFlatEqSum
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ChartIndependenceUnconditional
import Definitions.hex_3e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSmallGenerationStatement
import Definitions.hex_2e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticCurveMapToAbelianStatement
import Definitions.hex_59.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteSideRealisationsCoefMapDifferRootOfUnityStatement
import Definitions.hex_d6.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoefficientPolynomialGLFunctionNeZeroStatement
import Definitions.hex_91.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjTupleAtStatement
import Definitions.hex_fd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjFixAtStatement
import Definitions.hex_96.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjCoefAtStatement
import Definitions.hex_e1.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateTwistOfDiscreteSeries
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.TwConj
open GlobalTheory.ConjTwist
namespace GlobalTheory.BigOn.Exp.TwConj
theorem _root_.solution {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] (L : M →ₗ[ℂ] N) {ν a b : ℂ} {P Q : M}
    (h : ν • P = (a * b) • Q) : ν • L P = a • b • L Q := by
  rw [← map_smul, h, map_smul, mul_smul]
end GlobalTheory.BigOn.Exp.TwConj
