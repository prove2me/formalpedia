-- Prove2me | Definitions.hex_15.hex_7c.Def_ExpAssortNest_FiniteSample
-- name    : ExpAssortNest_FiniteSample
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:02:44.006028+00:00
-- url     : https://prove2.me/theorems/157c02f3-eada-550b-af85-d343017d80a2
-- title:
--   Section 4.3 — the sampling law, empirical shares and the z statistic (5)
-- statement:
--   Each experimental assortment $S\in F$ and the control $[n]$ is offered to $m$ customers; all choices are independent and a choice from $T$ is $x\in T\cup\{0\}$ with probability $\phi(x,T)$. $\hat\phi(x,T)$ is the fraction of the $m$ choices from $T$ equal to $x$. The pooled two-proportion statistic is
--   $$z(i\succ j,S)=\frac{\frac{\hat\phi(i,S)}{\hat\phi(i,S)+\hat\phi(j,S)}-\frac{\hat\phi(i,[n])}{\hat\phi(i,[n])+\hat\phi(j,[n])}}{\sqrt{\hat p_{ij,S}(1-\hat p_{ij,S})\Big(\frac{1/m}{\hat\phi(i,S)+\hat\phi(j,S)}+\frac{1/m}{\hat\phi(i,[n])+\hat\phi(j,[n])}\Big)}},\quad \hat p_{ij,S}=\frac{\hat\phi(i,S)+\hat\phi(i,[n])}{\hat\phi(i,S)+\hat\phi(j,S)+\hat\phi(i,[n])+\hat\phi(j,[n])},$$
--   and $K=(|F|+1)(n+1+\binom{n+1}{2})$.
--
--   **Formalization Note** Outcomes are functions from experiments (`none` = control, `some S` for $S\in F$) and customers `Fin m` to `Option (Fin n)`; `sampleProb` sums the product probabilities over an event. The control always has its own samples. `zStat` has Lean's junk values at zero denominators; Theorem 8 asserts positivity of the frequencies on its event.
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Section 4.3, eq. (5), pp. 16–17

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit

namespace ExpAssortNest

/-!
# The finite-sample setting and the pooled two-proportion statistic (Section 4.3, eq. (5))

Yu, Ma and Zhao, *Experimental Assortments for Choice Estimation and Nest Identification*,
arXiv:2602.16137v2, Section 4.3, pp. 16–17.

Each assortment `S ∈ S ∪ {[n]}` is offered to `m` independent customers, each choosing from
`S ∪ {0}` according to `φ(·, S)`, independently across assortments; `φ̂(i, S)` is the empirical
choice frequency. The statistic of eq. (5) is
`z(i ≻ j, S) = [φ̂(i,S)/(φ̂(i,S)+φ̂(j,S)) − φ̂(i,[n])/(φ̂(i,[n])+φ̂(j,[n]))] /
  √( p̂ (1 − p̂) ( (1/m)/(φ̂(i,S)+φ̂(j,S)) + (1/m)/(φ̂(i,[n])+φ̂(j,[n])) ) )`
with `p̂ = (φ̂(i,S)+φ̂(i,[n])) / (φ̂(i,S)+φ̂(j,S)+φ̂(i,[n])+φ̂(j,[n]))`, and
`K := (|S| + 1)(n + 1 + C(n+1, 2))` (Theorem 8).

**Formalization Note.**
* The family of experimental assortments is a `Finset` `F`. The offered experiments are indexed
  by `Option {T // T ∈ F}`: `none` is the control `[n]`, `some T` the experimental assortment
  `T` (the control has its own samples even if `[n] ∈ F`).
* A sample outcome `ω : SampleSpace n m F` lists, for every experiment `e` and customer
  `t : Fin m`, the chosen alternative `ω e t : Option (Fin n)` (`none` = outside option).
* `sampleWeight` is the probability of `ω` under the product law: all choices are independent
  and a choice in experiment `e` equals `x` with probability `φ(x, assortOf e)`.
  `sampleProb E` is the probability of an event `E` (a finite sum over outcomes).
* `phiHat ω e x = #{t : ω e t = x} / m`; `phiHatExp ω S x` is `φ̂(x, S)` for `S ∈ F` (and `0`
  for `S ∉ F`), `phiHat ω none x` is `φ̂(x, [n])`.
* `zStat m a b c d` is eq. (5) with `a = φ̂(i,S)`, `b = φ̂(j,S)`, `c = φ̂(i,[n])`,
  `d = φ̂(j,[n])`. Lean's `x / 0 = 0` and `√` of a negative number `= 0` are junk values;
  the theorem that uses it also asserts that the four frequencies are positive.
-/

/-- Experiments: `none` is the control `[n]`, `some T` the experimental assortment `T ∈ F`. -/
abbrev Experiment {n : ℕ} (F : Finset (Finset (Fin n))) := Option {T // T ∈ F}

/-- The assortment offered in an experiment. -/
def assortOf {n : ℕ} {F : Finset (Finset (Fin n))} : Experiment F → Finset (Fin n)
  | none => Finset.univ
  | some T => T.1

/-- Outcomes: the alternative chosen by each of the `m` customers of each experiment. -/
abbrev SampleSpace (n m : ℕ) (F : Finset (Finset (Fin n))) :=
  Experiment F → Fin m → Option (Fin n)

/-- Probability of one outcome: independent choices, a choice in experiment `e` following
`φ(·, assortOf e)`. -/
noncomputable def sampleWeight {n : ℕ} (M : NestedLogit n) (F : Finset (Finset (Fin n)))
    (m : ℕ) (ω : SampleSpace n m F) : ℝ :=
  ∏ e : Experiment F, ∏ t : Fin m, M.phi (ω e t) (assortOf e)

/-- Probability of an event `E` under the sampling law. -/
noncomputable def sampleProb {n : ℕ} (M : NestedLogit n) (F : Finset (Finset (Fin n)))
    (m : ℕ) (E : SampleSpace n m F → Prop) : ℝ := by
  classical
  exact ∑ ω : SampleSpace n m F, if E ω then sampleWeight M F m ω else 0

/-- The empirical choice probability of `x` in experiment `e`: count of `x` among its `m`
choices, divided by `m`. -/
noncomputable def phiHat {n m : ℕ} {F : Finset (Finset (Fin n))} (ω : SampleSpace n m F)
    (e : Experiment F) (x : Option (Fin n)) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun t : Fin m => ω e t = x)).card : ℝ) / m

/-- `φ̂(x, S)` for an experimental assortment `S ∈ F` (`0` if `S ∉ F`). -/
noncomputable def phiHatExp {n m : ℕ} {F : Finset (Finset (Fin n))} (ω : SampleSpace n m F)
    (S : Finset (Fin n)) (x : Option (Fin n)) : ℝ := by
  classical
  exact if h : S ∈ F then phiHat ω (some ⟨S, h⟩) x else 0

/-- The pooled two-proportion statistic of eq. (5), in terms of `a = φ̂(i,S)`, `b = φ̂(j,S)`,
`c = φ̂(i,[n])`, `d = φ̂(j,[n])`. -/
noncomputable def zStat (m : ℕ) (a b c d : ℝ) : ℝ :=
  (a / (a + b) - c / (c + d)) /
    Real.sqrt (((a + c) / (a + b + c + d)) * (1 - (a + c) / (a + b + c + d)) *
      ((1 / (m : ℝ)) / (a + b) + (1 / (m : ℝ)) / (c + d)))

/-- `K := (|S| + 1)(n + 1 + C(n+1, 2))` (Theorem 8). -/
noncomputable def numEvents (n : ℕ) (F : Finset (Finset (Fin n))) : ℝ :=
  ((F.card : ℝ) + 1) * ((n : ℝ) + 1 + ((n + 1).choose 2 : ℕ))

end ExpAssortNest


