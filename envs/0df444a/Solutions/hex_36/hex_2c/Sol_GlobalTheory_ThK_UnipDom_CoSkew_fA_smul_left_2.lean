-- Prove2me | solution 2 for GlobalTheory.ThK.UnipDom.CoSkew.fA_smul_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:46:31.612987+00:00
-- url     : https://prove2.me/submissions/adcdd32c-76d4-4b80-8581-82406fe962ce

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_0f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCentralCoordinateDetermined
import Theorems.hex_6b.hex_e9.Thm_GlobalTheory_ThK_UnipDom_Additive_fA_smul_left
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
theorem _root_.solution (a : AE F E) (v w : Fin n → AE F E) : fA σ J (a • v) w = a * fA σ J v w := by
  first
  | exact (GlobalTheory.ThK.UnipDom.Additive.fA_smul_left σ J a v w)
  | (intros; exact (GlobalTheory.ThK.UnipDom.Additive.fA_smul_left σ J a v w))
  | (apply GlobalTheory.ThK.UnipDom.Additive.fA_smul_left <;> first | assumption | infer_instance)
