-- Prove2me | Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
-- name    : Young_Hybrid_ZSeries
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:45:32.707898+00:00
-- url     : https://prove2.me/theorems/f6ea6d67-f534-5edc-b708-7750f354ab15
-- title:
--   Young hybrid large sieve: ZSeries definitions
-- statement:
--   Definitions for module `ZSeries` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.eFac`: $e_p(s) = 1 + p^{-s}/(p-1)$.
--   - `Young.Hybrid.eProd`: $P(s) = \prod _p e_p(s)$.
--   - `Young.Hybrid.zLoc`: The value of the coefficient at the primes: $1$ for $p \mid  c$, $0$ for $p \mid  d$, $p \nmid  c$, and $p/(p-1)$ otherwise.
--   - `Young.Hybrid.zCoef`: The coefficients of $Z_{c,d}$: $zCoef c d n = \prod _{p \mid  n} zLoc c d p$.
--   - `Young.Hybrid.nuFac`: $\nu _c(s) = \prod _{p \mid  c} e_p(s)^{-1}$.
--   - `Young.Hybrid.deltaFac`: $\delta _d^{(c)}(s) = \prod _{p \mid  d, p \nmid  c} (1 - p^{-s}) e_p(s)^{-1}$.
--   - `Young.Hybrid.zCont`: The continuation $\zeta (s) P(s) \nu _c(s) \delta _d(s)$ of $Z_{c,d}$.
--   - `Young.Hybrid.zTerm`: The summand $zCoef c d n n^{-s}$.
--   - `Young.Hybrid.hLoc`: The correction at $p$: $e_p^{-1}$ for $p \mid  c$, $(1 - p^{-s}) e_p^{-1}$ for $p \mid  d$, $p \nmid  c$, and $1$ otherwise.
--   - `Young.Hybrid.fractTail`: ${t}$ for $t > 1$, and $0$ otherwise.
--   - `Young.Hybrid.zetaTail`: $G(s) = \int _1^\infty  {t} t^{-s-1} dt$, as a Mellin transform.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# The Dirichlet series of Lemma 5.1 (blueprint, stage 4)

For `c, d ≥ 1` the blueprint's series is
`Z_{c,d}(s) = ∑_{m ∣ c^∞} ∑_{(n, cd) = 1} (n/φ(n)) (mn)^{-s}`.
Its coefficient at `n` depends only on the primes of `n`: a prime `p ∣ c` contributes `1`, a prime
`p ∣ d` with `p ∤ c` kills the term, and any other prime contributes `p/(p-1)`. So the coefficient
is `zCoef c d = ∏_{p ∣ n} g(p)`, a multiplicative function.

With `e_p(s) = 1 + p^{-s}/(p-1)` (this is the blueprint's `1 + p^{-1-s}/(1-p^{-1})`):

* `zSeries_hasSum`: for `Re s > 1`, `∑ zCoef c d n n^{-s} = ζ(s) P(s) ν_c(s) δ_d(s)`, where
  `P(s) = ∏_p e_p(s)`, `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹` and
  `δ_d(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`.
* `differentiableOn_eProd`: `P` is holomorphic on `Re s > 0`, so `zCont c d = ζ P ν_c δ_d` is
  holomorphic on `Re s > 0` except at `s = 1` (`differentiableAt_zCont`).
* `tendsto_zCont_residue`: `(s - 1) zCont c d s → P(1) ν_c(1) δ_d(1)` as `s → 1`.
* `eProd_one`: `P(1) = ∏_p (1 + 1/(p(p-1))) = ζ(2)ζ(3)/ζ(6)`.
* Bounds on `Re s ≥ ε`: `norm_eProd_le` (`|P(s)| ≤ C_ε`), `norm_nuFac_le` (`|ν_c(s)| ≤ C_ε c^ε`)
  and `norm_deltaFac_le` (`|δ_d(s)| ≤ C_ε d^ε`).
-/

open Finset Complex Filter Topology

namespace Young.Hybrid

/-! ### `B^{ω(n)} ≪_ε n^ε` -/



/-! ### The local factor `e_p(s)` -/

/-- `e_p(s) = 1 + p^{-s}/(p-1)`. -/
noncomputable def eFac (p : ℕ) (s : ℂ) : ℂ := 1 + (p : ℂ) ^ (-s) / ((p : ℂ) - 1)



















/-! ### The Euler product `P(s) = ∏_p e_p(s)` -/

/-- `P(s) = ∏_p e_p(s)`. -/
noncomputable def eProd (s : ℂ) : ℂ := ∏' p : Nat.Primes, eFac p s

















/-! ### The coefficients and the finite correction factors -/

/-- The value of the coefficient at the primes: `1` for `p ∣ c`, `0` for `p ∣ d`, `p ∤ c`, and
`p/(p-1)` otherwise. -/
noncomputable def zLoc (c d p : ℕ) : ℂ :=
  if p ∣ c then 1 else if p ∣ d then 0 else (p : ℂ) / ((p : ℂ) - 1)

/-- The coefficients of `Z_{c,d}`: `zCoef c d n = ∏_{p ∣ n} zLoc c d p`. -/
noncomputable def zCoef (c d : ℕ) : ArithmeticFunction ℂ :=
  ArithmeticFunction.prodPrimeFactors (zLoc c d)

/-- `ν_c(s) = ∏_{p ∣ c} e_p(s)⁻¹`. -/
noncomputable def nuFac (c : ℕ) (s : ℂ) : ℂ := ∏ p ∈ c.primeFactors, (eFac p s)⁻¹

/-- `δ_d^{(c)}(s) = ∏_{p ∣ d, p ∤ c} (1 - p^{-s}) e_p(s)⁻¹`. -/
noncomputable def deltaFac (c d : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ d.primeFactors with ¬ p ∣ c, (1 - (p : ℂ) ^ (-s)) * (eFac p s)⁻¹

/-- The continuation `ζ(s) P(s) ν_c(s) δ_d(s)` of `Z_{c,d}`. -/
noncomputable def zCont (c d : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s * eProd s * nuFac c s * deltaFac c d s







/-- The summand `zCoef c d n n^{-s}`. -/
noncomputable def zTerm (c d : ℕ) (s : ℂ) (n : ℕ) : ℂ := zCoef c d n * (n : ℂ) ^ (-s)











/-- The correction at `p`: `e_p⁻¹` for `p ∣ c`, `(1 - p^{-s}) e_p⁻¹` for `p ∣ d`, `p ∤ c`, and `1`
otherwise. -/
noncomputable def hLoc (c d p : ℕ) (s : ℂ) : ℂ :=
  if p ∣ c then (eFac p s)⁻¹ else if p ∣ d then (1 - (p : ℂ) ^ (-s)) * (eFac p s)⁻¹ else 1











/-! ### Holomorphy and the residue at `s = 1` -/











/-! ### The residue constant `P(1) = ζ(2)ζ(3)/ζ(6)` -/







/-! ### Bounds for the correction factors on `Re s ≥ ε` -/





/-! ### `ζ` on the strip `Re s > 0`: `ζ(s) = 1/(s-1) + 1 - s ∫_1^∞ {t} t^{-s-1} dt` -/

open MeasureTheory Set

/-- `{t}` for `t > 1`, and `0` otherwise. -/
noncomputable def fractTail (t : ℝ) : ℂ := (Ioi (1 : ℝ)).indicator (fun t ↦ ((Int.fract t : ℝ) : ℂ)) t

/-- `G(s) = ∫_1^∞ {t} t^{-s-1} dt`, as a Mellin transform. -/
noncomputable def zetaTail (s : ℂ) : ℂ := mellin fractTail (-s)





















end Young.Hybrid


