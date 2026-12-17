-- Prove2me | Definitions.hex_cb.hex_ef.Def_ProphetLDP_InClass
-- name    : ProphetLDP_InClass
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:38.751086+00:00
-- url     : https://prove2.me/theorems/cbefdc92-9883-5b7d-863f-f9c59fde6a52
-- title:
--   The instance class C_n, means, and worst-case ratios inf over C_n
-- statement:
--   An instance of size $n$ is the list of laws $F_1,\dots,F_n$ of independent values $X_1,\dots,X_n$, indexed by arrival position (0-based `Fin n` in Lean). **$X\in\mathcal C_n$** (`InClass F`) means: each $F_i$ is a probability law on $\mathbb R_{\ge0}$ with finite mean $\mathbb E[X_i]=\int x\,dF_i<\infty$ (`IsValueLaw`). `mean F` is $\mathbb E[X]$ for $X\sim F$, in $[0,\infty]$.
--
--   For benchmarks $A,B$ (functions of the laws), `ratioInf n A B` is the worst-case ratio
--   $$\inf_{X\in\mathcal C_n,\ B(X)\neq0}\ \frac{A(X)}{B(X)},$$
--   computed in $[0,\infty]$.
--
--   **Formalization Note.** The paper prints "positive" for $\mathcal C_n$ (p. 7) but Table 1 (p. 4) says non-negative and every extremal instance takes the value $0$: values are non-negative. Instances with $B(X)=0$, where the ratio is undefined, are excluded; for every benchmark of the paper this happens only when all $X_i=0$ almost surely.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, §3.2, p. 7; Table 1, p. 4; §6.2, p. 16

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# Instances: the class `C_n` and worst-case ratios over it

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, §3.2, p. 7 (PDF 8); Table 1, p. 4 (PDF 5); §6.2, p. 16 (PDF 17).

"Let `n ∈ N*`, `C_n` be the set of `n` positive independent random variables with finite expectation
and consider `X = X_{1:n} ∈ C_n` with joint distribution `F_1 ⊗ ⋯ ⊗ F_n`." "the notations M(X), L_ε(X),
V(X), W_ε(X) … are deterministic and only depend on the distribution of `X_{1:n}`" (p. 5).

**Formalization Note.**
* An instance of size `n` is its list of laws `F : Fin n → Measure ℝ≥0`; the agent arriving at
  position `i` (0-based in `Fin n`; the paper's agent `i + 1`) has law `F i`. The `X_i` are
  independent, so the laws determine every value of the paper (they are built on the product law).
* `C_n` ("positive") is read as **non-negative**, as in Table 1 (p. 4, "non-negative") and the proofs,
  whose extremal instances take the value `0`: each `F i` is a probability law on `ℝ≥0`
  (`IsValueLaw`) with finite mean `∫⁻ x, x ∂F i < ∞` (`InClass`).
* `ratioInf n A B` is `inf_{X ∈ C_n} A(X) / B(X)`. Values are in `[0, ∞]`; under `InClass` every
  value used is finite. The infimum ranges over instances with `B(X) ≠ 0`, where the ratio is
  defined; for every benchmark of the paper `B(X) = 0` only when every `X_i = 0` almost surely.
-/

/-- A value law: a probability law on `ℝ≥0` with finite mean. -/
def IsValueLaw (F : Measure ℝ≥0) : Prop :=
  IsProbabilityMeasure F ∧ ∫⁻ x, (x : ℝ≥0∞) ∂F ≠ ∞

/-- `X ∈ C_n`: independent non-negative values with finite expectations, given by their laws. -/
def InClass {n : ℕ} (F : Fin n → Measure ℝ≥0) : Prop :=
  ∀ i, IsValueLaw (F i)

/-- The mean `E[X]` of a value law. -/
noncomputable def mean (F : Measure ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ x, (x : ℝ≥0∞) ∂F

/-- The worst-case ratio `inf_{X ∈ C_n} A(X) / B(X)`, over the instances where `B(X) ≠ 0`. -/
noncomputable def ratioInf (n : ℕ) (A B : (Fin n → Measure ℝ≥0) → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (F : Fin n → Measure ℝ≥0) (_ : InClass F) (_ : B F ≠ 0), A F / B F

end ProphetLDP


