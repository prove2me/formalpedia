-- Prove2me | solution 1 for P2M_Formalism_L2_Forms_exists_isTr__9eed13463614
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:11:07.458798+00:00
-- url     : https://prove2.me/submissions/a1523978-c2cf-4e7f-9ea1-9606659ed085

import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_48.hex_37.Thm_Formalism_L2_Forms_isUnit_det_atInf
import Theorems.hex_9a.hex_69.Thm_Formalism_L2_Forms_atInf_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
variable {ι : Type} [Fintype ι] {n : ℕ} {G : ι → Matrix (Fin n) (Fin n) ℂ}
variable {E : Type} [Field E]
namespace Formalism.L2.Forms
theorem _root_.solution (emb : ι → E →+* ℂ) (γ : GL (Fin n) E) (y : Frames G) :
    ∃ y' : Frames G, IsTr (atInf emb (γ : Matrix (Fin n) (Fin n) E)) y' y :=
  ⟨y.tr _ (isUnit_det_atInf emb γ⁻¹), fun τ => by
    show y.1 τ = atInf emb (γ : Matrix (Fin n) (Fin n) E) τ *
      (atInf emb ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ * y.1 τ)
    rw [← Matrix.mul_assoc, atInf_mul_inv, Matrix.one_mul]⟩
end Formalism.L2.Forms
