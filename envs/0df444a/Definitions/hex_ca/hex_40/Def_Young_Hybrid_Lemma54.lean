-- Prove2me | Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
-- name    : Young_Hybrid_Lemma54
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:00.4374+00:00
-- url     : https://prove2.me/theorems/ca40fa6f-3d0f-579b-adeb-7e21eb420522
-- title:
--   Young hybrid large sieve: Lemma54 definitions
-- statement:
--   Definitions for module `Lemma54` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.bilin`: The bilinear form with the coprimality condition, for a kernel $L$.
--   - `Young.Hybrid.bilinG`: The integrand of Young's $S_\gamma $.
--   - `Young.Hybrid.bilinSum`: Young's $S_\gamma (Q, k, T, M)$, with the characters $\theta $ selected by $\Theta $.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Lemma54.lean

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
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Young's Lemma 5.4: removing the coprimality `(a₁b₁, a₂b₂) = 1`

For coefficients `γ⁽¹⁾, γ⁽²⁾` on the pairs of size `M`, Young's Lemma 5.4 bounds

`S_γ = ∫ ∑_q ∑*_χ ∑_θ |∑_{(a₁b₁, a₂b₂) = 1} γ⁽¹⁾_{a₁,b₁} γ⁽²⁾_{a₂,b₂} λ_{χθ,t}(a₁, b₁) \bar{λ_{χθ,t}(a₂, b₂)}| dt`

by `Δ(Q, k, T, M)` times the norms of the `γ⁽ⁱ⁾`. Young's proof: detect `(a₁b₁, a₂b₂) = 1` by
Möbius inversion, so the sum factors as `∑_e μ(e) A₁(e) \bar{A₂(e)}`, and use
`|A₁ A₂| ≤ (|A₁|² + |A₂|²)/2`. We use a single Möbius variable `e ∣ (a₁b₁, a₂b₂)` (Young uses four);
the loss is the divisor function, which the divisor bound makes `≪ M^ε`.

`lemma54`: `S_γ ≤ (D/2) ∑_{(a,b)} τ(ab) (|γ⁽¹⁾_{a,b}|² + |γ⁽²⁾_{a,b}|²)` when `Δ_Θ(Q, k, T, M) ≤ D`,
for every selection `Θ`. We use the dyadic range `T/2 ≤ |t| ≤ T` of our norms (Young prints
`[-T, T]` here, a harmless mismatch: cover `[-T, T]` dyadically).
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid







open scoped Classical in
/-- The bilinear form with the coprimality condition, for a kernel `L`. -/
noncomputable def bilin (M : ℝ) (γ₁ γ₂ L : ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs M, ∑ y ∈ pairs M,
    if Nat.Coprime (x.1 * x.2) (y.1 * y.2) then γ₁ x * γ₂ y * (L x * (starRingEnd ℂ) (L y))
    else 0







open scoped Classical in
/-- The integrand of Young's `S_γ`. -/
noncomputable def bilinG (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (M : ℝ) (γ₁ γ₂ : ℕ × ℕ → ℂ) (t : ℝ) :
    ℝ :=
  ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖bilin M γ₁ γ₂ (lamΘ Θ χ θ t)‖

/-- Young's `S_γ(Q, k, T, M)`, with the characters `θ` selected by `Θ`. -/
noncomputable def bilinSum (Θ : ThetaSel) (Q : ℝ) (k : ℕ) (T M : ℝ) (γ₁ γ₂ : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t in dyadic T, bilinG Θ Q k M γ₁ γ₂ t

variable {Θ : ThetaSel}









end Young.Hybrid


