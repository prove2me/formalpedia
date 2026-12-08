-- Prove2me | Definitions.hex_f8.hex_b5.Def_SzpiroConjecture_Corollaries_ConductorCount_conductor
-- name    : SzpiroConjecture_Corollaries_ConductorCount_conductor
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:29.006989+00:00
-- url     : https://prove2.me/theorems/f8b5d0d0-d3c1-5752-8343-9292892cbc98
-- title:
--   Conductor of an elliptic curve over the rationals
-- statement:
--   The product over primes $p$ of $p$ raised to the local conductor exponent of the curve over $\mathbb{Q}_p$.
-- source:
--   alpo.ge/statements_only, SzpiroConjecture.lean:157

import Mathlib
import Definitions.hex_28.hex_e2.Def_SzpiroConjecture_Corollaries_ConductorCount_conductorExponent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjecture
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

noncomputable def conductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponent (E.baseChange ℚ_[p])


