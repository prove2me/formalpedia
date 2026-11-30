-- Prove2me | Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:42:36.050082+00:00
-- url     : https://prove2.me/theorems/31ec5bd2-63dd-5b25-a93e-b6c360bddc86
-- title:
--   Torsion Free Over
-- statement:
--   Definitions and structural lemmas for Torsion Free Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionFreeOver.lean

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
noncomputable section
namespace GlobalTheory.GoodEtale
def Hart (A R M : Type) [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup M] [Module R M] : Prop :=
  ∀ a : A, a ≠ 0 → ∀ m : M,
    (∀ p : Ideal A, p.IsPrime → p.height ≤ 1 →
      ∃ u : A, u ∉ p ∧ ∃ m' : M, algebraMap A R u • m = algebraMap A R a • m') →
    ∃ m' : M, m = algebraMap A R a • m'
def TorsionFreeOver (A R M : Type) [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ a : A, a ≠ 0 → ∀ m : M, algebraMap A R a • m = 0 → m = 0
def EtaleLow (A R C : Type) [CommRing A] [CommRing R] [Algebra A R] [CommRing C] [Algebra R C] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime], (P.comap (algebraMap A R)).height ≤ 1 →
    Algebra.Etale (Localization.AtPrime P) (Localization.AtPrime P ⊗[R] C)
end GlobalTheory.GoodEtale
example (k : Type) [Field k] : GlobalTheory.GoodEtale.Hart k k k := fun a ha m _ =>
  ⟨a⁻¹ * m, by simp [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha]⟩
example (A : Type) [CommRing A] : GlobalTheory.GoodEtale.TorsionFreeOver A A Unit := fun _ _ _ _ => rfl


