-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.CoSkew.fA_add_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:47:34.288344+00:00
-- url     : https://prove2.me/submissions/675d4e01-c02e-4b71-ae84-44601c4f7b1f

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
import Theorems.hex_d4.hex_44.Thm_GlobalTheory_ThK_UnipDom_Additive_fA_add_left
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
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.CoSkew
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
theorem _root_.solution (v v' w : Fin n → AE F E) : fA σ J (v + v') w = fA σ J v w + fA σ J v' w := by
  first
  | exact (GlobalTheory.ThK.UnipDom.Additive.fA_add_left σ J v v' w)
  | (intros; exact (GlobalTheory.ThK.UnipDom.Additive.fA_add_left σ J v v' w))
  | (apply GlobalTheory.ThK.UnipDom.Additive.fA_add_left <;> first | assumption | infer_instance)
