-- Prove2me | Definitions.hex_7d.hex_2b.Def_SerreUniformityQuestion_StrongUniformity_v2
-- name    : SerreUniformityQuestion_StrongUniformity_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:28.125825+00:00
-- url     : https://prove2.me/theorems/7d2bf839-5624-5ca2-ac64-c3e65bcbee3a
-- title:
--   Strong uniformity for number fields
-- statement:
--   The statement that for large primes $p$ in a bound doubly exponential in the field degree, elliptic curves without complex multiplication have a mod $p$ Galois image containing all of $GL_2$ up to a determinant condition.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:47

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

def StrongUniformity : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → 2 ^ 2 ^ 2 ^ (360 * finrank ℚ F ^ 2 + 13) < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure F)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1 ∨ ¬ (p : ℤ) ∣ discr F →
          ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ v,
            Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)


