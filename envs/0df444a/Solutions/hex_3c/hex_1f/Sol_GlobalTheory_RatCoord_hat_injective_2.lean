-- Prove2me | solution 2 for GlobalTheory.RatCoord.hat_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:42:21.49453+00:00
-- url     : https://prove2.me/submissions/3965aa2b-b40c-4c2f-8057-4fae2b1c07b0

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticModelRationalCoordinates
import Theorems.hex_fe.hex_22.Thm_GlobalTheory_MixedLagrX_hat_injective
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
open GlobalTheory GlobalTheory.RatCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {κ : Type} : Function.Injective (hat (F := F) (κ := κ)) := by
  first
  | exact GlobalTheory.MixedLagrX.hat_injective
  | (intros; exact GlobalTheory.MixedLagrX.hat_injective)
  | (apply GlobalTheory.MixedLagrX.hat_injective <;> first | assumption | infer_instance)
