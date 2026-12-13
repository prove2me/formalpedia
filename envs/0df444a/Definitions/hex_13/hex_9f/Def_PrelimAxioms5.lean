-- Prove2me | Definitions.hex_13.hex_9f.Def_PrelimAxioms5
-- name    : PrelimAxioms5
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T09:18:47.586581+00:00
-- url     : https://prove2.me/theorems/139f29fc-81e4-5e72-8969-cfc1d737ceff
-- title:
--   Axiom stubs v5 (fsq_le+abs_moebius_le_one_real)
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_3d.hex_61.Def_TG2_Circle
import Mathlib
open MeasureTheory
open scoped BigOperators Classical
open Real Finset
open ArithmeticFunction (vonMangoldt)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius ArithmeticFunction.zeta ArithmeticFunction.sigma
open TernaryGoldbach (e)

namespace TernaryGoldbach.Prelim

/-- Rosser–Schoenfeld type bound `q/φ(q)` (axiom stub). -/
axiom div_totient_lt {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : 3 ≤ r) (hqr : (q : ℝ) ≤ r) :
    (q : ℝ) / Nat.totient q < Real.exp Real.eulerMascheroniConstant * Real.log (Real.log r) +
      2.50637 / Real.log (Real.log r)

/-- `∑_{v ≤ x} Λ(v)/v ≤ log x` (axiom stub). -/
axiom sum_vonMangoldt_div_le_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ) / n ≤ Real.log x

/-- `∑_{v ≤ y} Λ(v) < 1.03883 y` (axiom stub). -/
axiom sum_vonMangoldt_lt {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) < 1.03883 * y

/-- `∑_{v ≤ y} Λ(v) ≤ 1.0004 y` (axiom stub). -/
axiom sum_vonMangoldt_le_a14 {y : ℝ} (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) ≤ 1.0004 * y

/-- `∑_{v ≤ y} Λ(v) v < 1.0008 y^2 / 2` (axiom stub). -/
axiom sum_vonMangoldt_mul_lt_a17 {y : ℝ} (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) * n < 1.0008 * y ^ 2 / 2

/-- `∑_{v ≤ y, v not prime} Λ(v) < 1.4262 √y` (axiom stub). -/
axiom sum_vonMangoldt_nonprime_lt {y : ℝ} (hy : 0 < y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (if n.Prime then 0 else (Λ n : ℝ)) < 1.4262 * √y

/-- `log x - log(3/√2) ≤ ∑ Λ(v)/v` (axiom stub). -/
axiom log_sub_le_sum_vonMangoldt_div {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - Real.log (3 / √2) ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ) / n

/-- `∑_{p ≤ y} (log p)^2 ≤ y log y / 2` for primes in `(y/2, y]` (axiom stub). -/
axiom sum_log_sq_primes_le {y : ℝ} (hy : 2e6 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * y * Real.log y

/-- `|∑_{n ≤ x, (n,q)=1} μ(n)/n| ≤ 2.8 q/φ(q) / log(x/q)` (axiom stub). -/
axiom abs_sum_moebius_div_coprime_le_log {x : ℝ} {q : ℕ} (hq : 1 ≤ q) (hxq : (q : ℝ) < x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (μ n : ℝ) / n else 0)| ≤
      2.8 * (q / Nat.totient q) / Real.log (x / q)

/-- `∑_{r ≤ N, sqfree} w r / φ(r) ≤ q/φ(q) ∑ ...` (axiom stub). -/
axiom sum_sqfree_div_totient_le {q : ℕ} (hq : 1 ≤ q) (w : ℕ → ℝ) (hw0 : ∀ n, 0 ≤ w n)
    (hw : ∀ m n, m ≤ n → w n ≤ w m) (N : ℕ) :
    ∑ r ∈ (Icc 1 N).filter Squarefree, w r / Nat.totient r ≤
      q / Nat.totient q * ∑ r ∈ (Icc 1 N).filter (fun r => Squarefree r ∧ Nat.Coprime r q),
        w r / Nat.totient r

/-- `log R + 0.25068 ≤ ∑ ...` (axiom stub). -/
axiom sum_weighted_mu_sq_div_totient {R : ℝ} (hR : 2 ≤ R) :
    Real.log R + 0.25068 ≤ ∑ r ∈ (Icc 1 ⌊R⌋₊).filter Squarefree,
      (1 + r / R)⁻¹ * (1 / Nat.totient r : ℝ)

/-- `φ(q)/q · log R ≤ ∑ ...` (axiom stub). -/
axiom log_le_sum_coprime {q : ℕ} (hq : 1 ≤ q) {R : ℝ} (hR : 0 ≤ R) :
    Nat.totient q / q * Real.log R ≤
      ∑ r ∈ (Icc 1 ⌊R⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r q),
        (1 / Nat.totient r : ℝ)

/-- Large sieve (optimal) (axiom stub). -/
axiom large_sieve_opt {ι : Type*} (s : Finset ι) (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ Ioc M (M + N), a n * e (α r * n)‖ ^ 2 ≤
      ((N : ℝ) - 1 + δ⁻¹) * ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2

/-- Large sieve (weighted) (axiom stub). -/
axiom large_sieve_weighted {ι : Type*} (s : Finset ι) (α δ : ι → ℝ)
    (hδ : ∀ r ∈ s, 0 < δ r)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → δ r ≤ |(α r - α r') - round (α r - α r')|)
    (M N : ℕ) (a : ℕ → ℂ) :
    ∑ r ∈ s, ((N : ℝ) + 3 / 2 * (δ r)⁻¹)⁻¹ * ‖∑ n ∈ Ioc M (M + N), a n * e (α r * n)‖ ^ 2 ≤
      ∑ n ∈ Ioc M (M + N), ‖a n‖ ^ 2

/-- Dirichlet convolution at prime powers (axiom stub). -/
axiom conv_pp (F G : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (F * G) (p ^ k) = ∑ i ∈ range (k + 1), F (p ^ i) * G (p ^ (k - i))

/-- Ramaré Möbius sum bound (axiom stub). -/
axiom ramare_moebius [h : Fact RamareMoebius] {x : ℝ} (hx : 11815 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (μ n : ℝ) / n| ≤ 0.03 / Real.log x

/-- `fsq` counting function (axiom stub). -/
axiom fsq (X : ℝ) : ℝ

/-- `cntSq` squarefree count (axiom stub). -/
axiom cntSq (P : ℕ) (a b : ℝ) : ℝ

/-- `cntSq_approx` approximation (axiom stub). -/
axiom cntSq_approx {P : ℕ} (hP : Squarefree P) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb2 : b ≤ 2 * a) :
    |cntSq P a b - (b - a) * (6 / Real.pi ^ 2 * (P / σ 1 P))| ≤
      ∑ e ∈ P.divisors, fsq (Real.sqrt (b / e))

/-- `fsq_le` counting bound (axiom stub). -/
axiom fsq_le {X : ℝ} (hX : 0 ≤ X) : fsq X ≤ 1.27 * X

/-- `abs_moebius_le_one_real` bound (axiom stub). -/
axiom abs_moebius_le_one_real (m : ℕ) : |(μ m : ℝ)| ≤ 1

end TernaryGoldbach.Prelim

namespace TernaryGoldbach.Prelim.RamPf

/-- Log(1+1/a) bounds via alternating series (axiom stub). -/
axiom log_one_add_inv_bounds {a : ℝ} (ha : 0 < a) (K : ℕ) :
    ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) ≤
        Real.log (1 + a⁻¹) ∧
      Real.log (1 + a⁻¹) ≤ ∑ k ∈ range K, (2 : ℝ) * (1 / (2 * k + 1)) * (1 / (2 * a + 1)) ^ (2 * k + 1) +
        2 / (2 * K + 1) * (1 / (2 * a + 1)) ^ (2 * K + 1) / (1 - (1 / (2 * a + 1)) ^ 2)

end TernaryGoldbach.Prelim.RamPf

namespace TernaryGoldbach.Prelim.SmallMoeb

/-- `Pt` (axiom stub). -/
axiom Pt (k : ℕ) : ℕ

/-- `Qt` (axiom stub). -/
axiom Qt (k : ℕ) : ℕ

/-- `sum_approx` (axiom stub). -/
axiom sum_approx (k : ℕ) :
    |1000000000000 * ∑ n ∈ Icc 1 k, (μ n : ℝ) / n - ((Pt k : ℝ) - Qt k)| ≤ (k : ℝ)

end TernaryGoldbach.Prelim.SmallMoeb


