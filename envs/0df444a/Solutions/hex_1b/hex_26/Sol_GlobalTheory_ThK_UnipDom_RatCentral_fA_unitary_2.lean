-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.RatCentral.fA_unitary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:33:56.701766+00:00
-- url     : https://prove2.me/submissions/57701fa0-6f82-4946-a3ac-3c6223b39836

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalCentralUnipotentTranslate
import Theorems.hex_0d.hex_25.Thm_GlobalTheory_ThK_UnipDom_Inverse_fA_mulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : UA σ J) (v w : Fin n → AE F E) :
    fA σ J (mat g *ᵥ v) (mat g *ᵥ w) = fA σ J v w := by
  first
  | exact (GlobalTheory.ThK.UnipDom.Inverse.fA_mulVec σ J g v w)
  | (intros; exact (GlobalTheory.ThK.UnipDom.Inverse.fA_mulVec σ J g v w))
  | (apply GlobalTheory.ThK.UnipDom.Inverse.fA_mulVec <;> first | assumption | infer_instance)
