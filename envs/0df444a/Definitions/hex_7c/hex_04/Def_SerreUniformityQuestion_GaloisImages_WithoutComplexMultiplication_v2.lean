-- Prove2me | Definitions.hex_7c.hex_04.Def_SerreUniformityQuestion_GaloisImages_WithoutComplexMultiplication_v2
-- name    : SerreUniformityQuestion_GaloisImages_WithoutComplexMultiplication_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:48.43283+00:00
-- url     : https://prove2.me/theorems/7c047af4-b8a5-5945-b58f-0b22a6fac65c
-- title:
--   No complex multiplication
-- statement:
--   A predicate on a Weierstrass curve that, for every complex embedding and lattice with matching invariants, any complex number preserving the lattice under multiplication is an integer.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:25

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SerreUniformityQuestion
section
open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups
namespace GaloisImages
variable {F : Type} [Field F]

def WithoutComplexMultiplication (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n


