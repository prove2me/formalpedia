-- Prove2me | Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
-- name    : RNotes_Foundation_FiniteAnalyticQPochhammer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:57:29.048742+00:00
-- url     : https://prove2.me/theorems/3f778807-fab5-51cf-b670-fa18d5b1626c
-- title:
--   Lost Notebook formalization support module Foundation.FiniteAnalyticQPochhammer
-- statement:
--   Support module `RNotes.Foundation.FiniteAnalyticQPochhammer` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.FiniteAnalyticQPochhammer of the rnote repository at 163a232e.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Finite-to-analytic q-Pochhammer bridge

The public dependency defines `(a;q)_n` recursively, while the analytic
interface defines `(a;q)_∞` as a topological infinite product. This file
identifies the recursive finite symbol with Mathlib's range product and then
uses `HasProd` to prove convergence to the analytic value.
-/

namespace RNotes

open Filter
open scoped Topology

/--
Over the complex numbers, the finite q-Pochhammer symbol is exactly the
partial product of `qPochhammerFactor`.
-/
theorem finiteQPoch_eq_qPochhammerFactor_prod (a q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch a q n =
      ∏ k ∈ Finset.range n, qPochhammerFactor a q k := by
  simpa [qPochhammerFactor] using
    (finiteQPoch_eq_prod_range a q n)

/--
Finite analogue of `qPochhammerInfinity_mul_neg`: multiplying the finite
symbol at `a` and at `-a` doubles the base, with no convergence hypothesis
needed since the product is finite.
-/
theorem finiteQPoch_mul_neg (a q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch a q n * Upstream.finiteQPoch (-a) q n =
      Upstream.finiteQPoch (a ^ 2) (q ^ 2) n := by
  rw [finiteQPoch_eq_prod_range, finiteQPoch_eq_prod_range, finiteQPoch_eq_prod_range,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  rw [show (q ^ 2) ^ k = (q ^ k) ^ 2 by ring]
  ring

/-! ## Analytic limit -/

/--
When `‖q‖ < 1`, the upstream finite symbol `(a;q)_n` converges to the raw
analytic product `(a;q)_∞`. The proof uses the explicit `HasProd` certificate,
not totalized `tprod` semantics alone.
-/
theorem tendsto_finiteQPoch_atTop (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => Upstream.finiteQPoch a q n) atTop
      (𝓝 (qPochhammerInfinity a q)) := by
  have hproduct :=
    (qPochhammer_converges a q hq).tendsto_prod_nat
  simpa only [finiteQPoch_eq_qPochhammerFactor_prod] using hproduct

/--
For a fixed finite length, `(a*q^N;q)_n` tends to one as the parameter is
shifted to zero along the geometric orbit.
-/
theorem tendsto_finiteQPoch_parameter_qpow (a q : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto
      (fun N : ℕ => Upstream.finiteQPoch (a * q ^ N) q n)
      atTop (𝓝 1) := by
  rw [show
    (fun N : ℕ => Upstream.finiteQPoch (a * q ^ N) q n) =
      fun N : ℕ =>
        ∏ k ∈ Finset.range n, (1 - (a * q ^ N) * q ^ k) by
          funext N
          exact finiteQPoch_eq_prod_range (a * q ^ N) q n]
  have hprod :
      Tendsto
        (fun N : ℕ =>
          ∏ k ∈ Finset.range n, (1 - (a * q ^ N) * q ^ k))
        atTop
        (𝓝 (∏ k ∈ Finset.range n, (1 : ℂ))) := by
    apply tendsto_finset_prod (Finset.range n)
    intro k _
    have hone :
        Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hqpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have ha :
        Tendsto (fun N : ℕ => a * q ^ N) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds.mul hqpow :
          Tendsto (fun N : ℕ => a * q ^ N) atTop (𝓝 (a * 0)))
    simpa using hone.sub (ha.mul_const (q ^ k))
  simpa using hprod

/-! ## Finite-prefix and infinite-tail factorization -/

/--
Splitting the analytic product after `n` factors gives the finite symbol
times the shifted infinite tail:
`(a;q)_∞ = (a;q)_n (a q^n;q)_∞`.
-/
theorem qPochhammerInfinity_eq_finite_mul_shift (a q : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity a q =
      Upstream.finiteQPoch a q n *
        qPochhammerInfinity (a * q ^ n) q := by
  have hshifted :=
    qPochhammer_converges (a * q ^ n) q hq
  have htail :
      HasProd (fun k : ℕ => qPochhammerFactor a q (k + n))
        (qPochhammerInfinity (a * q ^ n) q) := by
    apply hshifted.congr_fun
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hsplit :
      HasProd (qPochhammerFactor a q)
        ((∏ k ∈ Finset.range n, qPochhammerFactor a q k) *
          qPochhammerInfinity (a * q ^ n) q) :=
    htail.prod_range_mul
  have hvalue :=
    (qPochhammer_converges a q hq).unique hsplit
  rw [← finiteQPoch_eq_qPochhammerFactor_prod] at hvalue
  exact hvalue

/--
For `‖q‖ < 1`, an analytic q-Pochhammer product whose parameter is shifted
along `a*q^N` tends to one.  After a finite shift the parameter has norm less
than one, so the corresponding product is nonzero; finite-prefix
factorization then reduces the claim to the convergence of finite products.
-/
theorem tendsto_qPochhammerInfinity_parameter_qpow (a q : ℂ)
    (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPochhammerInfinity (a * q ^ N) q)
      atTop (𝓝 1) := by
  have hqpow : Tendsto (fun N : ℕ => a * q ^ N) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq) :
        Tendsto (fun N : ℕ => a * q ^ N) atTop (𝓝 (a * 0)))
  have heventually :
      ∀ᶠ N : ℕ in atTop, ‖a * q ^ N‖ < 1 :=
    (tendsto_norm.comp hqpow).eventually
      (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
  obtain ⟨K, hK⟩ := heventually.exists
  have hfactors :
      ∀ n : ℕ, qPochhammerFactor (a * q ^ K) q n ≠ 0 := by
    intro n
    rw [qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro hfactor
    have hnorm : ‖a * q ^ K‖ * ‖q‖ ^ n = 1 := by
      rw [← norm_pow, ← norm_mul, ← hfactor]
      simp
    have hlt : ‖a * q ^ K‖ * ‖q‖ ^ n < 1 := by
      have hqpow_le : ‖q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      nlinarith [norm_nonneg (a * q ^ K), pow_nonneg (norm_nonneg q) n]
    exact (ne_of_lt hlt) hnorm
  have hbase :
      qPochhammerInfinity (a * q ^ K) q ≠ 0 :=
    qPochhammerInfinity_ne_zero (a * q ^ K) q hq hfactors
  have hfinite :
      Tendsto
        (fun N : ℕ => Upstream.finiteQPoch (a * q ^ K) q N)
        atTop (𝓝 (qPochhammerInfinity (a * q ^ K) q)) :=
    tendsto_finiteQPoch_atTop (a * q ^ K) q hq
  have hquotient :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (a * q ^ K) q /
            Upstream.finiteQPoch (a * q ^ K) q N)
        atTop (𝓝 1) := by
    have hconstant :
        Tendsto
          (fun _ : ℕ => qPochhammerInfinity (a * q ^ K) q)
          atTop (𝓝 (qPochhammerInfinity (a * q ^ K) q)) :=
      tendsto_const_nhds
    first | exact hconstant.div hfinite hbase | (have hsimpa_aux := hconstant.div hfinite hbase; simp [hbase] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hconstant.div hfinite hbase; simp [hbase] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [hbase] using hconstant.div hfinite hbase
  rw [← Filter.tendsto_add_atTop_iff_nat K]
  apply hquotient.congr'
  filter_upwards with N
  have hfiniteNonzero :
      Upstream.finiteQPoch (a * q ^ K) q N ≠ 0 := by
    rw [finiteQPoch_eq_qPochhammerFactor_prod]
    exact Finset.prod_ne_zero_iff.mpr fun n _hn => hfactors n
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (a * q ^ K) q hq N
  have hshift :
      (a * q ^ K) * q ^ N = a * q ^ (N + K) := by
    rw [pow_add]
    ring
  rw [hshift] at hsplit
  apply (div_eq_iff hfiniteNonzero).mpr
  simpa [mul_comm] using hsplit

/--
If the shifted tail is nonzero, division of the infinite product by that tail
recovers the finite q-Pochhammer prefix.
-/
theorem qPochhammerInfinity_div_shift (a q : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ)
    (htail :
      qPochhammerInfinity (a * q ^ n) q ≠ 0) :
    qPochhammerInfinity a q /
        qPochhammerInfinity (a * q ^ n) q =
      Upstream.finiteQPoch a q n := by
  rw [qPochhammerInfinity_eq_finite_mul_shift a q hq n]
  exact mul_div_cancel_right₀ _ htail

/--
Nonvanishing of every analytic factor implies nonvanishing of every finite
q-Pochhammer prefix.
-/
theorem finiteQPoch_ne_zero_of_factors (a q : ℂ)
    (hfactors : ∀ n : ℕ, qPochhammerFactor a q n ≠ 0)
    (n : ℕ) :
    Upstream.finiteQPoch a q n ≠ 0 := by
  rw [finiteQPoch_eq_qPochhammerFactor_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => hfactors k

/-- If both the product parameter and base lie in the open unit disk, every
finite q-Pochhammer prefix is nonzero.  Indeed, each factor has product norm
strictly below one and therefore cannot equal `1`. -/
theorem finiteQPoch_ne_zero_of_norm_lt_one
    (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch a q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖a‖ * ‖q‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hpow : ‖q‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hlt : ‖a‖ * ‖q‖ ^ k < 1 := by
    calc
      ‖a‖ * ‖q‖ ^ k ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg a)
      _ = ‖a‖ := by ring
      _ < 1 := ha
  exact (ne_of_lt hlt) hnorm

/--
If every finite q-Pochhammer prefix is nonzero, then every individual factor
is nonzero. The factor at index `n` occurs in the prefix of length `n + 1`.
-/
theorem qPochhammerFactor_ne_zero_of_finiteQPoch (a q : ℂ)
    (hfinite : ∀ n : ℕ, Upstream.finiteQPoch a q n ≠ 0)
    (n : ℕ) :
    qPochhammerFactor a q n ≠ 0 := by
  intro hfactor
  apply hfinite (n + 1)
  rw [finiteQPoch_eq_qPochhammerFactor_prod, Finset.prod_range_succ, hfactor]
  simp

/--
Finite-prefix admissibility is equivalent to nonvanishing of every analytic
q-Pochhammer factor.
-/
theorem finiteQPoch_ne_zero_iff_factors (a q : ℂ) :
    (∀ n : ℕ, Upstream.finiteQPoch a q n ≠ 0) ↔
      ∀ n : ℕ, qPochhammerFactor a q n ≠ 0 := by
  constructor
  · exact qPochhammerFactor_ne_zero_of_finiteQPoch a q
  · exact finiteQPoch_ne_zero_of_factors a q

/--
Finite-prefix admissibility is preserved when the product parameter is
shifted from `a` to `a*q`.
-/
theorem finiteQPoch_shift_ne_zero (a q : ℂ)
    (hfinite : ∀ n : ℕ, Upstream.finiteQPoch a q n ≠ 0) :
    ∀ n : ℕ, Upstream.finiteQPoch (a * q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro n
  have hfactor :=
    qPochhammerFactor_ne_zero_of_finiteQPoch a q hfinite (n + 1)
  simpa [qPochhammerFactor, pow_succ', mul_assoc] using hfactor

/--
Under `‖q‖ < 1`, finite-prefix admissibility implies that the corresponding
analytic q-Pochhammer product is nonzero.
-/
theorem qPochhammerInfinity_ne_zero_of_finiteQPoch (a q : ℂ)
    (hq : ‖q‖ < 1)
    (hfinite : ∀ n : ℕ, Upstream.finiteQPoch a q n ≠ 0) :
    qPochhammerInfinity a q ≠ 0 :=
  qPochhammerInfinity_ne_zero a q hq
    ((finiteQPoch_ne_zero_iff_factors a q).mp hfinite)

/--
When `‖q‖ < 1`, none of the factors `1 - q^(n+1)` in `(q;q)_∞`
vanishes.
-/
theorem eulerPochhammerFactor_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) :
    qPochhammerFactor q q n ≠ 0 := by
  rw [qPochhammerFactor, ← pow_succ']
  apply sub_ne_zero.mpr
  intro hpow
  have hnorm : ‖q‖ ^ (n + 1) = 1 := by
    rw [← norm_pow, ← hpow]
    simp
  have hlt : ‖q‖ ^ (n + 1) < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  exact (ne_of_lt hlt) hnorm

/-- Every finite denominator `(q;q)_n` is nonzero when `‖q‖ < 1`. -/
theorem finiteEulerPochhammer_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) :
    Upstream.finiteQPoch q q n ≠ 0 :=
  finiteQPoch_ne_zero_of_factors q q
    (eulerPochhammerFactor_ne_zero q hq) n

/-- The Euler q-Pochhammer product `(q;q)_∞` is nonzero when `‖q‖ < 1`. -/
theorem eulerPochhammerInfinity_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q q ≠ 0 :=
  qPochhammerInfinity_ne_zero q q hq
    (eulerPochhammerFactor_ne_zero q hq)

end RNotes


