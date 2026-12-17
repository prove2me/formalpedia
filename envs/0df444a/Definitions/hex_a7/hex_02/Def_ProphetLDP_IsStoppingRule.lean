-- Prove2me | Definitions.hex_a7.hex_02.Def_ProphetLDP_IsStoppingRule
-- name    : ProphetLDP_IsStoppingRule
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:16:41.94013+00:00
-- url     : https://prove2.me/theorems/a7022bea-f0c9-5d9e-b14a-144141a912a3
-- title:
--   Stopping rules with values in [n] ∪ {∞} adapted to an observation process, and X_τ
-- statement:
--   On a sample space carrying observations $Y_1,\dots,Y_n$ (the values $X_i$, or the private reports $Z_i$), a **stopping rule** is a function $\tau$ with values in $[n]\cup\{\infty\}$ such that each event $\{\tau=i\}$ belongs to $\sigma(Y_1,\dots,Y_i)$ (`obsUpTo Y i`). The **stopped value** is
--   $$X_\tau=\sum_{i\in[n]}X_i\,\mathbf 1[\tau=i],\qquad X_\infty=0 .$$
--
--   **Formalization Note.** $\tau$ takes values in `WithTop (Fin n)`, with $\top$ for $\infty$ (never stop); positions are 0-based. Stopping rules are deterministic functions of the observations, as in the paper. `stopped` is computed in $[0,\infty]$.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, §3.2, p. 7; §3.3, p. 8

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# Stopping rules adapted to an observation process, and the stopped value

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, §3.2, p. 7 (PDF 8) and §3.3, p. 8 (PDF 9).

"We denote by `T(n)` the set of stopping rules taking values in `[n] ∪ {∞}` adapted to `F`, so that
`τ ∈ T(n)` means that for `i ∈ [n]` the event `{τ = i}` is `F_i` measurable. … `X_τ := Σ_{i∈[n]} X_i 1[τ = i]`,
… with the convention that `X_∞ = 0`." Under LDP the filtration is `O_i = σ(Z_{1:i})` (p. 8).

**Formalization Note.**
* A sample space `S` carries observations `Y i : S → β` (the paper's `X_i`, or the reports `Z_i`);
  `obsUpTo Y i` is `σ(Y_1, …, Y_i)` (0-based positions `j ≤ i`).
* A stopping rule is a function `τ : S → WithTop (Fin n)`; `⊤` is the paper's `∞` (never stop).
  `IsStoppingRule Y τ` asks that every `{τ = i}` be `σ(Y_{1:i})`-measurable. Rules are deterministic
  functions of the observations, as in the paper.
* `stopped X τ s = Σ_i X_i(s) 1[τ(s) = i]` in `[0, ∞]`, so `X_∞ = 0`.
-/

/-- `σ(Y_j : j ≤ i)`, the information available at position `i`. -/
def obsUpTo {n : ℕ} {S β : Type*} [MeasurableSpace β] (Y : Fin n → S → β) (i : Fin n) :
    MeasurableSpace S :=
  ⨆ (j : Fin n) (_ : j ≤ i), MeasurableSpace.comap (Y j) inferInstance

/-- `τ` is a stopping rule with values in `[n] ∪ {∞}` adapted to the observations `Y`:
`{τ = i} ∈ σ(Y_{1:i})` for every position `i`. -/
def IsStoppingRule {n : ℕ} {S β : Type*} [MeasurableSpace β] (Y : Fin n → S → β)
    (τ : S → WithTop (Fin n)) : Prop :=
  ∀ i : Fin n, MeasurableSet[obsUpTo Y i] {s | τ s = (i : WithTop (Fin n))}

/-- The stopped value `X_τ = Σ_i X_i 1[τ = i]` (with `X_∞ = 0`). -/
noncomputable def stopped {n : ℕ} {S : Type*} (X : Fin n → S → ℝ≥0) (τ : S → WithTop (Fin n))
    (s : S) : ℝ≥0∞ :=
  ∑ i : Fin n, if τ s = (i : WithTop (Fin n)) then (X i s : ℝ≥0∞) else 0

end ProphetLDP


