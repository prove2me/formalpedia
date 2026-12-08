-- Prove2me | Definitions.hex_67.hex_85.Def_SerreUniformityQuestion_SerreUniformityRatAbove_v2
-- name    : SerreUniformityQuestion_SerreUniformityRatAbove_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:00.829476+00:00
-- url     : https://prove2.me/theorems/67851c56-78f2-5120-9968-43e7a37d38ae
-- title:
--   Serre uniformity over the rationals above a bound
-- statement:
--   A predicate on $B$: for every elliptic curve over $\mathbb{Q}$ without complex multiplication and every prime $p > B$, the mod $p$ Galois representation is surjective.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:87

import Mathlib
import Definitions.hex_7c.hex_04.Def_SerreUniformityQuestion_GaloisImages_WithoutComplexMultiplication_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SerreUniformityQuestion
section
open WeierstrassCurve Polynomial
open scoped Classical

def SerreUniformityRatAbove (B : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℚ) (p : ℕ), W.Δ ≠ 0 →
    (∀ (σ : ℚ →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 →
      ∀ α : ℂ, (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n) →
    p.Prime → B < p →
      ∃ e : (Fin 2 → ZMod p) →+ (W.baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        (Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : GL (Fin 2) (ZMod p), ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ v,
          Affine.Point.map (W' := W) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) =
            e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)


