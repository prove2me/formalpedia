-- Prove2me | Definitions.hex_71.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormEquationFromLocalAssociates
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:40:05.544731+00:00
-- url     : https://prove2.me/theorems/71e57039-df25-4b20-b212-1688d8e11c4f
-- title:
--   Ideal Norm Equation From Local Associates
-- statement:
--   Definitions and structural lemmas for Ideal Norm Equation From Local Associates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealNormEquationFromLocalAssociates.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory.CmIdealGlue
variable {Λ : Type} [CommRing Λ]
theorem castRingHom_pow_eq_zero (ℓ k : ℕ) :
    (Int.castRingHom (Λ ⧸ Ideal.span {((ℓ ^ k : ℕ) : Λ)})) ((ℓ ^ k : ℕ) : ℤ) = 0 := by
  rw [eq_intCast, Int.cast_natCast, ← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _
noncomputable def padicToQuot (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    ℤ_[ℓ] →+* Λ ⧸ Ideal.span {((ℓ ^ k : ℕ) : Λ)} :=
  ((Ideal.Quotient.lift (Ideal.span {((ℓ ^ k : ℕ) : ℤ)})
      (Int.castRingHom (Λ ⧸ Ideal.span {((ℓ ^ k : ℕ) : Λ)})) (fun a ha => by
        obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
        rw [map_mul, castRingHom_pow_eq_zero, mul_zero])).comp
    (Int.quotientSpanNatEquivZMod (ℓ ^ k)).symm.toRingHom).comp (PadicInt.toZModPow k)
noncomputable def toQuot (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ) :
    ℤ_[ℓ] ⊗[ℤ] Λ →+* Λ ⧸ Ideal.span {((ℓ ^ k : ℕ) : Λ)} :=
  (Algebra.TensorProduct.lift (padicToQuot ℓ k).toIntAlgHom (Ideal.Quotient.mk _).toIntAlgHom
    (fun _ _ => Commute.all _ _)).toRingHom
noncomputable def glued (δ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℤ_[ℓ] ⊗[ℤ] Λ) : Ideal Λ :=
  ⨅ (ℓ : ℕ) (_ : Fact ℓ.Prime), (Ideal.span {δ ℓ}).comap
    (Algebra.TensorProduct.includeRight : Λ →ₐ[ℤ] ℤ_[ℓ] ⊗[ℤ] Λ).toRingHom
end GlobalTheory.CmIdealGlue


