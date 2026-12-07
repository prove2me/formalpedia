-- Prove2me | solution 2 for GlobalTheory.ThK.PlaneCo.Std.incM_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:16:35.512719+00:00
-- url     : https://prove2.me/submissions/d3cb5c67-da8d-4b2d-b563-7ee01bd8bbd9

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionDerivativeGlueCommute
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_MixedLagrX_incM_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.Std
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {m k : Type} (c : F) (u : Matrix m k E) :
    incM F (c • u) = algebraMap F (AF F) c • incM F u := by
  first
  | exact (GlobalTheory.MixedLagrX.incM_smul c u)
  | (intros; exact (GlobalTheory.MixedLagrX.incM_smul c u))
  | (apply GlobalTheory.MixedLagrX.incM_smul <;> first | assumption | infer_instance)
