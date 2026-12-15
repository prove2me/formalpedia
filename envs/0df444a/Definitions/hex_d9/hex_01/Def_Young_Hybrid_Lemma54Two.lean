-- Prove2me | Definitions.hex_d9.hex_01.Def_Young_Hybrid_Lemma54Two
-- name    : Young_Hybrid_Lemma54Two
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:39.461397+00:00
-- url     : https://prove2.me/theorems/d90100a9-c758-53b8-9bc6-f27555d380a8
-- title:
--   Young hybrid large sieve: Lemma54Two definitions
-- statement:
--   Definitions for module `Lemma54Two` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.bilin2`: The bilinear form with the coprimality condition, sides of sizes $M_1$ and $M_2$.
--   - `Young.Hybrid.bilinG2`: The integrand of $S_\gamma $ with two sizes.
--   - `Young.Hybrid.bilinSum2`: $S_\gamma (Q, k, T; M_1, M_2)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Lemma54Two.lean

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
# Lemma 5.4 with two sizes

In the blueprint the two sides of the bilinear forms have sizes `M₁ = a₁′b₁′` and `M₂ = a₂′b₂′`,
which need not be equal. The proof of `lemma54` goes through unchanged: detect
`(a₁b₁, a₂b₂) = 1` by Möbius over `e ≤ max(M₁, M₂)` and use `|A₁ A₂| ≤ (|A₁|² + |A₂|²)/2`.

`lemma54_two`: if `Δ_Θ(Q, k, T, M₁) ≤ D₁` and `Δ_Θ(Q, k, T, M₂) ≤ D₂` then
`S_γ ≤ (D₁/2) ∑ τ(ab)|γ⁽¹⁾|² + (D₂/2) ∑ τ(ab)|γ⁽²⁾|²`.
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid

open scoped Classical in
/-- The bilinear form with the coprimality condition, sides of sizes `M₁` and `M₂`. -/
noncomputable def bilin2 (M₁ M₂ : ℝ) (γ₁ γ₂ L : ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs M₁, ∑ y ∈ pairs M₂,
    if Nat.Coprime (x.1 * x.2) (y.1 * y.2) then γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))
    else 0







open scoped Classical in
/-- The integrand of `S_γ` with two sizes. -/
noncomputable def bilinG2 (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (M₁ M₂ : ℝ) (γ₁ γ₂ : ℕ × ℕ → ℂ)
    (t : ℝ) : ℝ :=
  ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖bilin2 M₁ M₂ γ₁ γ₂ (lamΘ Θ χ θ t)‖

/-- `S_γ(Q, k, T; M₁, M₂)`. -/
noncomputable def bilinSum2 (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T M₁ M₂ : ℝ)
    (γ₁ γ₂ : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t in dyadic T, bilinG2 Θ Q k M₁ M₂ γ₁ γ₂ t

variable {Θ : ThetaSel}







end Young.Hybrid


