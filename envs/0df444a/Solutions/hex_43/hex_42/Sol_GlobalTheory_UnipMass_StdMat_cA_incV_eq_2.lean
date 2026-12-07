-- Prove2me | solution 2 for GlobalTheory.UnipMass.StdMat.cA_incV_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:29:10.718986+00:00
-- url     : https://prove2.me/submissions/2c44b735-40a1-4d18-bb21-00e5949206c2

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_b8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecomposition
import Theorems.hex_e8.hex_38.Thm_GlobalTheory_MixedLagrX_incV_map_cA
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
theorem _root_.solution (σ : E →ₐ[F] E) {n : ℕ} (x : Fin n → E) :
    (fun i => cA σ (incV F x i)) = incV F (fun i => σ (x i)) := by
  first
  | exact (GlobalTheory.MixedLagrX.incV_map_cA x)
  | (intros; exact (GlobalTheory.MixedLagrX.incV_map_cA x))
  | (apply GlobalTheory.MixedLagrX.incV_map_cA <;> first | assumption | infer_instance)
