-- Prove2me | Definitions.hex_4f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegers
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegers
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:36:58.721097+00:00
-- url     : https://prove2.me/theorems/4fad6fda-386d-4c3a-a7a8-e8b80c41b9a1
-- title:
--   Exists Mul Mem Span Algebraic Over Padic Integers
-- statement:
--   Definitions and structural lemmas for Exists Mul Mem Span Algebraic Over Padic Integers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMulMemSpanAlgebraicOverPadicIntegers.lean

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.K5.ReprSpan
open Polynomial
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
theorem isAlgZp_one : IsAlgZp p (1 : Ω) :=
  ⟨X - C 1, X_sub_C_ne_zero 1, by simp⟩
theorem isAlgZp_mul {x y : Ω} (hx : IsAlgZp p x) (hy : IsAlgZp p y) : IsAlgZp p (x * y) := by
  letI : Algebra ℤ_[p] Ω := Algebra.compHom Ω (algebraMap ℤ_[p] (O0 p))
  haveI : IsScalarTower ℤ_[p] (O0 p) Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have key : ∀ z : Ω, IsAlgZp p z ↔ IsAlgebraic ℤ_[p] z := fun z => by
    simp only [IsAlgZp, IsAlgebraic, aeval_map_algebraMap]
  rw [key] at hx hy ⊢
  exact hx.mul hy
variable (p Ω) in

def algZpMonoid : Submonoid Ω where
  carrier := {x | IsAlgZp p x}
  one_mem' := isAlgZp_one
  mul_mem' := isAlgZp_mul
end GlobalTheory.K5.ReprSpan


