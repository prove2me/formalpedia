-- Prove2me | solution 1 for GlobalTheory.T.exists_continuousRep_rightTranslation_maxCompactStable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:25:03.619851+00:00
-- url     : https://prove2.me/submissions/108783bf-c73a-432c-b018-f9ea099b6df0

import Mathlib
import Definitions.hex_69.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousRepRightTranslationMaxCompactSta
import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAllTiedNotStable
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AutomorphicFormUniformLimitDiscreteSeriesSeriesStatement
import Definitions.hex_7a.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_MultLemmas
import Definitions.hex_06.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSumOfMemMultSpan
import Definitions.hex_50.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KStableOfIsGKSub
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAutomorphicFormRightTranslateFiniteAdelic
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterActionSmoothCommuting
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_9e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunSmOfMemGkGen
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousRepRightTranslationMaxCompactStaStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_KTypeRep_exists_contRep_types
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped TensorProduct
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D) (S : D.what₂.Tau → SPar)
    (M : Formalism.IndefR.Mult.DSModel V S), IsInfFam (D := D) θ →
    ∀ Y : Submodule ℂ (GA D V → ℂ), FiniteDimensional ℂ Y → GlobalTheory.KTypeProj.KStable θ M Y → (∀ f ∈ Y, Continuous f) →
    ∀ τ, ∃ ρ : Representation ℂ (Formalism.REAL.KG (M.ε τ)) Y, GlobalTheory.Published.AutFin.IsContRep ρ ∧
      ∀ T : (GA D V → ℂ) →ₗ[ℂ] (GA D V → ℂ),
        (∀ i, ∀ w ∈ Y, T (GlobalTheory.KTypeProj.rhoK θ M i w) = GlobalTheory.KTypeProj.rhoK θ M i (T w)) →
        ∀ w : Y, GlobalTheory.Published.AutFin.HasTypeAt θ V τ (M.ε τ) (M.fr τ) ρ (T w) := by
  first | exact @GlobalTheory.KTypeRep.exists_contRep_types | exact GlobalTheory.KTypeRep.exists_contRep_types | (intros; apply GlobalTheory.KTypeRep.exists_contRep_types <;> assumption)
end _root_.GlobalTheory.T
