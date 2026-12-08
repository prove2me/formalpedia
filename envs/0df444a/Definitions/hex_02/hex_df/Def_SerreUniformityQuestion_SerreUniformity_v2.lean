-- Prove2me | Definitions.hex_02.hex_df.Def_SerreUniformityQuestion_SerreUniformity_v2
-- name    : SerreUniformityQuestion_SerreUniformity_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:34.979366+00:00
-- url     : https://prove2.me/theorems/02df3a33-491a-56e2-a55c-b6577f01baea
-- title:
--   Serre uniformity over number fields
-- statement:
--   The statement that for primes $p$ above an explicit bound in the field degree and discriminant, and not dividing the discriminant, the mod $p$ Galois representation of an elliptic curve without complex multiplication is surjective.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:67

import Mathlib
import Definitions.hex_7c.hex_04.Def_SerreUniformityQuestion_GaloisImages_WithoutComplexMultiplication_v2
import Definitions.hex_4e.hex_cd.Def_SerreUniformityQuestion_GaloisImages_arithmeticAction_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SerreUniformityQuestion
section
open NumberField Module WeierstrassCurve
open scoped Classical

def SerreUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) * (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p →
    ¬ (p : ℤ) ∣ discr F →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)


