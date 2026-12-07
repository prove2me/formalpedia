-- Prove2me | Definitions.hex_71.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspFormFiniteDimCompactStable
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspFormFiniteDimCompactStable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:25:57.086125+00:00
-- url     : https://prove2.me/theorems/711baadf-fa49-524b-bdea-dc0cb8084613
-- title:
--   Cusp Form Finite Dim Compact Stable
-- statement:
--   Definitions and structural lemmas for Cusp Form Finite Dim Compact Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CuspFormFiniteDimCompactStable.lean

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
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_e6.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotient
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Theorems.hex_f1.hex_ad.Thm_Formalism_IndefR_Mult_isAutFunSm_smul
import Theorems.hex_ed.hex_27.Thm_Formalism_IndefR_Mult_isAutFunSm_zero
import Theorems.hex_fb.hex_2a.Thm_Formalism_IndefR_Mult_isCuspFun_smul
import Theorems.hex_4f.hex_3e.Thm_Formalism_IndefR_Mult_isCuspFun_zero
import Theorems.hex_8a.hex_3a.Thm_GlobalTheory_CuspDecay_Model_isCuspFun_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d3.hex_4e.Thm_GlobalTheory_Mem_AutSpace_isAutFunSm_add
import Theorems.hex_5e.hex_80.Thm_GlobalTheory_Mem_AutSpace_isAutFunSm_smul
import Theorems.hex_ca.hex_d4.Thm_GlobalTheory_Mem_AutSpace_isAutFunSm_zero
import Theorems.hex_8a.hex_91.Thm_GlobalTheory_MultMem_isAutFunSm_add
import Theorems.hex_87.hex_74.Thm_GlobalTheory_MultMem_isAutFunSm_smul
import Theorems.hex_03.hex_57.Thm_GlobalTheory_MultMem_isCuspFun_add
import Theorems.hex_49.hex_78.Thm_GlobalTheory_MultMem_isCuspFun_smul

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
noncomputable section
namespace GlobalTheory.CuspGKPet
open Matrix GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.RealTranslate GlobalTheory.CuspGK GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
variable (θ V) in

def cuspSub : Submodule ℂ (GA D V → ℂ) where
  carrier := {f | IsAutFunSm θ V f ∧ IsCuspFun V f}
  zero_mem' := ⟨Formalism.IndefR.Mult.isAutFunSm_zero θ V, Formalism.IndefR.Mult.isCuspFun_zero V⟩
  add_mem' := fun a b => ⟨GlobalTheory.Mem.AutSpace.isAutFunSm_add a.1 b.1,
    GlobalTheory.MultMem.isCuspFun_add a.1.toIsAutFun b.1.toIsAutFun a.2 b.2⟩
  smul_mem' := fun c _ a => ⟨GlobalTheory.Mem.AutSpace.isAutFunSm_smul c a.1, Formalism.IndefR.Mult.isCuspFun_smul V a.2 c⟩
end GlobalTheory.CuspGKPet
end


