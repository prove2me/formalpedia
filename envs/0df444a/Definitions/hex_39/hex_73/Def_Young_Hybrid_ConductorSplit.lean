-- Prove2me | Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
-- name    : Young_Hybrid_ConductorSplit
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:15.640416+00:00
-- url     : https://prove2.me/theorems/39736f01-9311-5b32-8995-9568280df301
-- title:
--   Young hybrid large sieve: ConductorSplit definitions
-- statement:
--   Definitions for module `ConductorSplit` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.kPart`: The $k$-smooth part $r_k$ of $q$: the product of $p^{v_p(q)}$ over primes $p \mid  (q, k)$.
--   - `Young.Hybrid.kCompl`: The $k$-coprime part $q'$ of $q$.
--   - `Young.Hybrid.charSize`: Young's size $cond_{q'}(\psi ) \cdot  r_k$ of a character $\psi  mod qk$.
--   - `Young.Hybrid.smoothGP`: The integrand of $S_P$: Young's smooth sum over the $\psi  mod qk$ with $P q \psi $.
--   - `Young.Hybrid.smoothSumP`: Young's $S_P$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/ConductorSplit.lean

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
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The conductor split `S ≤ S_∞ − S_{≤Y}` (Young's Section 5.2)

Write `q = r_k q'` with `r_k ∣ k^∞` the `k`-smooth part of `q` and `(q', k) = 1`
(`kPart`, `kCompl`). For `ψ mod qk` Young measures the size `cond_{q'}(ψ) · r_k`, where
`cond_{q'}(ψ) = (cond ψ, q')` is the conductor of the `q'`-component of `ψ` (`charSize`).
For primitive `ψ` this is `q`. Since `w(q/Q) = 0` unless `q > Q/4`, for `Y ≤ Q/4` the
primitive characters all have size `> Y`, so

`S ≤ S_{>Y} = S_∞ − S_{≤Y}` (`smoothSum_le_sub`),

where `S_∞` sums over all `ψ mod qk` and `S_{≤Y}` over those of size `≤ Y`.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- The `k`-smooth part `r_k` of `q`: the product of `p^{v_p(q)}` over primes `p ∣ (q, k)`. -/
noncomputable def kPart (q k : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors with p ∣ k, p ^ q.factorization p

/-- The `k`-coprime part `q'` of `q`. -/
noncomputable def kCompl (q k : ℕ) : ℕ :=
  ∏ p ∈ q.primeFactors with ¬ p ∣ k, p ^ q.factorization p









/-- Young's size `cond_{q'}(ψ) · r_k` of a character `ψ mod qk`. -/
noncomputable def charSize {q k : ℕ} (ψ : DirichletCharacter ℂ (q * k)) : ℕ :=
  Nat.gcd ψ.conductor (kCompl q k) * kPart q k



open scoped Classical in
/-- The integrand of `S_P`: Young's smooth sum over the `ψ mod qk` with `P q ψ`. -/
noncomputable def smoothGP (w : YWeight) {k : ℕ} (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop)
    (Q : ℝ) (T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) : ℝ :=
  w.w (|t| / T) * ∑ q ∈ moduliW Q, w.w (q / Q) *
    ∑ ψ : DirichletCharacter ℂ (q * k) with P q ψ,
      ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2

/-- Young's `S_P`. -/
noncomputable def smoothSumP (w : YWeight) {k : ℕ}
    (P : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop) (Q T N : ℝ) (α : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t, smoothGP w P Q T N α t













end Young.Hybrid


