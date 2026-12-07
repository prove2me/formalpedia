-- Prove2me | solution 2 for P2M_GlobalTheory_FourierIsolation_trace_baseChange_tmul__545778d9b3a8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:34:12.613636+00:00
-- url     : https://prove2.me/submissions/e9552b21-4bbb-4334-b6f9-af703e512789

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_78.hex_42.Thm_GlobalTheory_ExpandDenom_trace_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FourierIsolation
variable {F : Type} [Field F] [NumberField F]
omit [NumberField F]
theorem _root_.solution {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] (R : Type) [CommRing R]
    [Algebra F R] (a : R) (e : E) :
    Algebra.trace R (R ⊗[F] E) (a ⊗ₜ[F] e) = a * algebraMap F R (Algebra.trace F E e) := by
  first
  | exact (GlobalTheory.ExpandDenom.trace_tmul R a e)
  | (intros; exact (GlobalTheory.ExpandDenom.trace_tmul R a e))
  | (apply GlobalTheory.ExpandDenom.trace_tmul <;> first | assumption | infer_instance)
