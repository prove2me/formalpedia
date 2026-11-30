-- Prove2me | solution 1 for GlobalTheory.KeyOriginBaseChangeCons.tensor_ringHom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:08:52.30525+00:00
-- url     : https://prove2.me/submissions/0bc8e1c6-3faf-4640-9658-f08da0348808

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_de.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensorAlt
import Definitions.hex_00.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeRetract
import Theorems.hex_aa.hex_75.Thm_GlobalTheory_TensorRingHomExtensionality_ringHom_ext_tensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBaseChangeCons
namespace GlobalTheory.KeyOriginBaseChangeCons
theorem _root_.solution {R S B C : Type} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    [Algebra R S] [Algebra R B] (φ ψ : S ⊗[R] B →+* C)
    (h₁ : ∀ s : S, φ (s ⊗ₜ[R] (1 : B)) = ψ (s ⊗ₜ[R] (1 : B)))
    (h₂ : ∀ b : B, φ ((1 : S) ⊗ₜ[R] b) = ψ ((1 : S) ⊗ₜ[R] b)) : φ = ψ := by
  first
  | exact @_root_.GlobalTheory.TensorRingHomExtensionality.ringHom_ext_tensor
  | exact _root_.GlobalTheory.TensorRingHomExtensionality.ringHom_ext_tensor
  | (apply _root_.GlobalTheory.TensorRingHomExtensionality.ringHom_ext_tensor <;> assumption)
  | (intros; apply _root_.GlobalTheory.TensorRingHomExtensionality.ringHom_ext_tensor <;> assumption)
  | (intros; apply @_root_.GlobalTheory.TensorRingHomExtensionality.ringHom_ext_tensor <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.TensorRingHomExtensionality.ringHom_ext_tensor ..)
end GlobalTheory.KeyOriginBaseChangeCons
