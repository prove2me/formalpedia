-- Prove2me | Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
-- name    : Young_Hybrid_GcdParam
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:51.550614+00:00
-- url     : https://prove2.me/theorems/9d07a344-dc23-5e84-97bb-849dc7f924f7
-- title:
--   Young hybrid large sieve: GcdParam definitions
-- statement:
--   Definitions for module `GcdParam` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.smoothDivisors`: The $g$-smooth divisors of $D$: $r \mid  D$ with every prime factor of $r$ dividing $g$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/GcdParam.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The gcd structure and the key Möbius identity (blueprint, Sections S_∞ and main term)

Two elementary facts behind the blueprint of Young's Sections 5.4–5.5.

* `gcd_mul_cross` (**Lemma A**): if `(a₁, b₁) = (a₂, b₂) = 1` then
  `gcd(a₁b₂, a₂b₁) = (a₁, a₂)(b₁, b₂)`. This is what makes the cross terms
  `m₁ = a₁b₂/(g₁g₂)`, `m₂ = a₂b₁/(g₁g₂)` coprime.
* `sum_moebius_smooth_eq` (**the key identity**): for `g, D ≠ 0` and any `G`,
  `∑_{d ∣ g} μ(d) ∑_{r ∣ D, r ∣ g^∞, dr ∣ D} G(dr) = G(1)`.
  It replaces Young's four-way split (5.39) in the main-term cancellation: the per-pair weight of
  `S⁽⁰⁾_{∞,1}` minus that of `S⁽⁰⁾_{≤Y}` becomes a single error sum.

Here `r ∣ g^∞` is expressed as `r.primeFactors ⊆ g.primeFactors`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Young.Hybrid



/-- The `g`-smooth divisors of `D`: `r ∣ D` with every prime factor of `r` dividing `g`. -/
noncomputable def smoothDivisors (g D : ℕ) : Finset ℕ :=
  D.divisors.filter fun r ↦ r.primeFactors ⊆ g.primeFactors







end Young.Hybrid


