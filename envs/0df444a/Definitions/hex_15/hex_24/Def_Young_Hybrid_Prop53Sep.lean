-- Prove2me | Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
-- name    : Young_Hybrid_Prop53Sep
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:35.334098+00:00
-- url     : https://prove2.me/theorems/15240156-a574-5684-a782-87ce6086d5c1
-- title:
--   Young hybrid large sieve: Prop53Sep definitions
-- statement:
--   Definitions for module `Prop53Sep` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.primeBox`: A finite set of primes containing those of $k a b$ for every $(a, b) \in  pairs N$.
--   - `Young.Hybrid.sepF`: $f_p(s) = \delta _p(s)^{-1} - 1$, the separating factor.
--   - `Young.Hybrid.sepCoeff`: $A^S_x = 1[S \subseteq  P(kx_1x_2)] \alpha _x \delta _{kx_1x_2}(s)$.
--   - `Young.Hybrid.sepCoeff'`: $A'^S_y = 1[S \subseteq  P(ky_1y_2)] \alpha _y \bar{\delta _{ky_1y_2}(s)}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Prop53Sep.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# The separated shifted integrand (blueprint, Prop. 5.3)

In the shifted integral of `S_{≤Y}` the pair `(x, y)` carries
`1[(c, kg) = 1] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁)\bar χ(y₂)} δ_{kg}^{(c)}(s)`, `g = x₁x₂y₁y₂`.

* `charPart_delta_eq`: this is `1[(c, k) = 1] Σ_{S} ∏_{p ∈ S} f_p(s) · A^S_x χ \bar{A'^S_y χ}`,
  with `S` running over the subsets of a fixed finite set of primes (`primeBox k N`),
  `A^S_x = 1[S ⊆ P(kx₁x₂)] α_x δ_{kx₁x₂}(s)` (`sepCoeff`) and `A'^S` the same with `\bar δ`.
  The coprimality `(c, g) = 1` is automatic, since otherwise a character value vanishes, and on
  it `δ^{(c)} = δ^{(1)}`.
* `sum_sepCoeff_le`: `Σ_S |∏_S f_p| Σ_x |A^S_x|² ≪ (kN)^{3ε} Σ |α|²` on `Re s ≥ ε`, and the
  same for `A'^S`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid

/-- A finite set of primes containing those of `k a b` for every `(a, b) ∈ pairs N`. -/
noncomputable def primeBox (k : ℕ) (N : ℝ) : Finset ℕ := (k * (⌊N⌋₊).factorial).primeFactors

/-- `f_p(s) = δ_p(s)⁻¹ − 1`, the separating factor. -/
noncomputable def sepF (s : ℂ) (p : ℕ) : ℂ := (deltaLoc 1 s p)⁻¹ - 1

open scoped Classical in
/-- `A^S_x = 1[S ⊆ P(kx₁x₂)] α_x δ_{kx₁x₂}(s)`. -/
noncomputable def sepCoeff (α : ℕ × ℕ → ℂ) (k : ℕ) (S : Finset ℕ) (s : ℂ) (u : ℕ × ℕ) : ℂ :=
  if S ⊆ (k * u.1 * u.2).primeFactors then α u * deltaFac 1 (k * u.1 * u.2) s else 0

open scoped Classical in
/-- `A'^S_y = 1[S ⊆ P(ky₁y₂)] α_y \bar{δ_{ky₁y₂}(s)}`. -/
noncomputable def sepCoeff' (α : ℕ × ℕ → ℂ) (k : ℕ) (S : Finset ℕ) (s : ℂ) (u : ℕ × ℕ) : ℂ :=
  if S ⊆ (k * u.1 * u.2).primeFactors then α u * conj (deltaFac 1 (k * u.1 * u.2) s) else 0



















end Young.Hybrid


