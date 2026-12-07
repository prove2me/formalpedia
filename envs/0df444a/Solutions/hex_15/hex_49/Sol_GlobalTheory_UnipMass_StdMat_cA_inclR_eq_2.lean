-- Prove2me | solution 2 for GlobalTheory.UnipMass.StdMat.cA_inclR_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:27:34.323339+00:00
-- url     : https://prove2.me/submissions/84837ff1-a1a4-4c89-998b-cf64e19265cb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_b8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecomposition
import Theorems.hex_e6.hex_9c.Thm_GlobalTheory_AdelicPlaneLevi_cA_incl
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
noncomputable section
open GlobalTheory GlobalTheory.UnipMass GlobalTheory.UnipMass.StdMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution (σ : E →ₐ[F] E) (e : E) : cA σ (inclR (AF F) e) = inclR (AF F) (σ e) := by
  first
  | exact (GlobalTheory.AdelicPlaneLevi.cA_incl σ e)
  | (intros; exact (GlobalTheory.AdelicPlaneLevi.cA_incl σ e))
  | (apply GlobalTheory.AdelicPlaneLevi.cA_incl <;> first | assumption | infer_instance)
