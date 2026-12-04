-- Prove2me | solution 1 for GlobalTheory.RealWeilF.norm_rhoBF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:36:18.776061+00:00
-- url     : https://prove2.me/submissions/ad5bb21d-5166-4868-ac29-82e2dbadb751

import Mathlib
import Definitions.hex_ad.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfPartFPlaceIdem
import Definitions.hex_5a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNormSqEqToL2
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Theorems.hex_9c.hex_39.Thm_GlobalTheory_RealWeilF_norm_heisOF
import Theorems.hex_7c.hex_f5.Thm_GlobalTheory_RealWeilF_coe_rhoBF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix
open GlobalTheory GlobalTheory.RealWeilF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.RealWeil
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E)
  (ψ : AddChar (AF F) ℂ)
variable {σ JS JT xi0 ψ}
namespace GlobalTheory.RealWeilF
theorem _root_.solution (hψ : IsCharAF F ψ) (w : WOF F E nS nT) (f : BBF σ JS JT xi0 ψ) :
    ‖rhoBF σ JS JT xi0 ψ hψ w f‖ = ‖f‖ := by
  refine le_antisymm (norm_QB_le _ (norm_nonneg _) fun x => ?_) (norm_QB_le _ (norm_nonneg _) fun x => ?_)
  · rw [coe_rhoBF, norm_heisOF hψ]; exact norm_ev_le _ f
  · have := norm_ev_le (x - w) (rhoBF σ JS JT xi0 ψ hψ w f)
    rwa [coe_rhoBF, norm_heisOF hψ, sub_add_cancel] at this
end GlobalTheory.RealWeilF
