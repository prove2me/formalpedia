-- Prove2me | Definitions.hex_e0.hex_a3.Def_MultiunitProphetEVT_Prophet
-- name    : MultiunitProphetEVT_Prophet
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:48:56.317684+00:00
-- url     : https://prove2.me/theorems/e0a3363a-13c1-5401-9659-0a388b0839c5
-- title:
--   The prophet value $\mu_{n,k}$ (eq. (5))
-- statement:
--   For $x\in\mathbb R^n$, `topKSum k x` is the sum of its $k$ largest coordinates, $\max_{|S|=k}\sum_{i\in S}x_i$. The prophet value is
--   $$\mu_{n,k}=E\Big[\sum_{j=0}^{k-1}X_{n-j:n}\Big]$$
--   under the $n$-fold product of $\mu$ (eq. (5), p. 6).
--
--   **Formalization Note** For $k>n$ no subset of size $k$ exists and the real supremum is $0$; the paper uses $k\le n$ and all theorems take $n\to\infty$ with $k$ fixed. The expectation is Bochner's integral, the paper's number whenever it is finite.
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Section 3, eq. (5), p. 6

import Mathlib

namespace MultiunitProphetEVT

/-!
# The prophet value `µ_{n,k}` (eq. (5))

Kong and Murthy, *Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics*,
arXiv:2602.18756v2, Section 3, eq. (5), p. 6 (PDF 6); restated in Theorem 6.10, p. 16.

**Formalization Note.**
* `topKSum k x` is the sum of the `k` largest coordinates of `x : Fin n → ℝ`,
  `X_{n:n} + X_{n−1:n} + ⋯ + X_{n−k+1:n}`, written as the maximum of `∑_{i ∈ S} x_i` over the
  subsets `S` of size exactly `k` (a maximum over a finite nonempty index set when `k ≤ n`).
  For `k > n` no such subset exists and the real supremum returns `0`; the paper only uses
  `k ≤ n`, and every theorem looks at `µ_{n,k}` for fixed `k` and `n → ∞`.
* `prophetVal μ n k = E[∑_{j=0}^{k−1} X_{n−j:n}]`, the expectation under the `n`-fold product
  `Measure.pi (fun _ => μ)` of the i.i.d. law. It is the paper's number whenever that
  expectation is finite (Bochner's integral returns `0` otherwise; every theorem assumes or
  implies finiteness).
-/

open MeasureTheory

/-- Sum of the `k` largest coordinates of `x` (the order statistics `X_{n−j:n}`, `j < k`). -/
noncomputable def topKSum {n : ℕ} (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  ⨆ S : {S : Finset (Fin n) // S.card = k}, ∑ i ∈ S.1, x i

/-- `µ_{n,k} = E[∑_{j=0}^{k−1} X_{n−j:n}]` for `X_1, …, X_n` i.i.d. with law `μ` (eq. (5)). -/
noncomputable def prophetVal (μ : Measure ℝ) [IsProbabilityMeasure μ] (n k : ℕ) : ℝ :=
  ∫ x, topKSum k x ∂(Measure.pi fun _ : Fin n => μ)

end MultiunitProphetEVT


