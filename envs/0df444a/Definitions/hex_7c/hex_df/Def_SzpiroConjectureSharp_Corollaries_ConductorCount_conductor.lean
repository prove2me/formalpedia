-- Prove2me | Definitions.hex_7c.hex_df.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_conductor
-- name    : SzpiroConjectureSharp_Corollaries_ConductorCount_conductor
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:07.986051+00:00
-- url     : https://prove2.me/theorems/7cdf1f9e-3caa-5941-a242-b06c42efaf7f
-- title:
--   Conductor over the rationals (sharp version)
-- statement:
--   The product over primes $p$ of $p$ raised to the local conductor exponent of the curve over $\mathbb{Q}_p$.
-- source:
--   alpo.ge/statements_only, SzpiroConjectureSharp.lean:198

import Mathlib
import Definitions.hex_d7.hex_e4.Def_SzpiroConjectureSharp_Corollaries_ConductorCount_conductorExponent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SzpiroConjectureSharp
namespace Corollaries.ConductorCount
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

noncomputable def conductor (E : WeierstrassCurve ℚ) : ℕ :=
  ∏ᶠ p : Nat.Primes,
    haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
    (p : ℕ) ^ conductorExponent (E.baseChange ℚ_[p])


