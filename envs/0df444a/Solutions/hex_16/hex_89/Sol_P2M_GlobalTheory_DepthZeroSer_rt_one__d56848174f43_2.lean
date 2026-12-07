-- Prove2me | solution 2 for P2M_GlobalTheory_DepthZeroSer_rt_one__d56848174f43
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T22:05:47.376118+00:00
-- url     : https://prove2.me/submissions/4a9f90ce-2fb5-4fbb-8358-295aaf8f6c8f

import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_81.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryFiniteAdelesSplitPlaceDecompositionStatement
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmSplitPlaceEqOfPrimeEqStatement
import Definitions.hex_2a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ValuationLtOneIffNormLtOnePadicCmCompletionStatement
import Definitions.hex_59.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPadicLiftMulPrincipalCongruenceOfReductionStatement
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrincipalCongruenceMapCompletionSubOneValuedLtStatement
import Definitions.hex_47.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIndependentSubfamilySameISupStatement
import Definitions.hex_e0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteTypeEqISupSplitTrivialTranslatesLocalStatement
import Definitions.hex_92.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitTrivialTranslateLocalComponentDisjointOrLeStatement
import Definitions.hex_3e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DepthZeroIdentityFiniteTypeOfTypePrimeComponent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_b5.hex_18.Thm_GlobalTheory_LabFix_rt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.TypeRec GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys Formalism.MainNotions.ArithmeticCylinders
attribute [local instance] GlobalTheory.TypeRec.factG GlobalTheory.LabPin.instCM
noncomputable section
open GlobalTheory.LabPin
open GlobalTheory GlobalTheory.DepthZeroSer
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
theorem _root_.solution {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} (f : GAf L n → ℂ) :
    NG.rt L n 1 f = f := by
  first
  | exact (GlobalTheory.LabFix.rt_one f)
  | (intros; exact (GlobalTheory.LabFix.rt_one f))
  | (apply GlobalTheory.LabFix.rt_one <;> first | assumption | infer_instance)
