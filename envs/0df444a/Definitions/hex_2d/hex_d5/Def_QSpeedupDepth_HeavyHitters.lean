-- Prove2me | Definitions.hex_2d.hex_d5.Def_QSpeedupDepth_HeavyHitters
-- name    : QSpeedupDepth_HeavyHitters
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:19.3414+00:00
-- url     : https://prove2.me/theorems/2dd5b551-7155-5c46-b6a5-a2c3da718dbd
-- title:
--   The estimation-oracle model of Proposition 10.6: adaptive algorithms calling Est on intervals, their output distribution and cost
-- statement:
--   An adaptive algorithm with access to an estimation oracle either returns an answer or calls $\mathrm{Est}([lo,hi],\varepsilon,\gamma)$ and continues with the returned estimate; an oracle gives, for each call, a distribution of estimates (sampled afresh at each call). The run's output distribution; its cost when a call with parameters $(\varepsilon,\gamma)$ costs $T(\varepsilon,\gamma)+1$ and returning costs $1$; $W([lo,hi])=\sum_{lo\le j\le hi}W_j$; an oracle meets the specification when $\Pr[|\hat W(S)-W(S)|\ge\varepsilon]\le\gamma$ for every interval and $\varepsilon,\gamma>0$.
--
--   **Formalization Note** The paper fixes no machine model for Proposition 10.6; the cost counts the oracle calls at their price $T$, which dominates the running time of the branch-and-prune algorithm. Intervals are 1-based.
-- source:
--   arXiv:2608.19158v1, Proposition 10.6, p. 40; Appendix D, p. 51

import Mathlib

set_option autoImplicit false

namespace QSpeedupDepth

/-! The estimation-oracle model of Proposition 10.6 (arXiv:2608.19158v1, p. 40; Appendix D, p. 51).
Cost model (declared): an algorithm adaptively calls `Est` on intervals and finally returns; a call
`Est(S, ε, γ)` costs `T(ε, γ) + 1` and returning costs `1`; the bookkeeping between calls is not
charged separately. -/

/-- An adaptive algorithm with access to an estimation oracle: either return `a`, or call
`Est([lo, hi], ε, γ)` and continue with the returned estimate. -/
inductive EstAlg (α : Type) where
  | ret : α → EstAlg α
  | call : ℕ → ℕ → ℝ → ℝ → (ℝ → EstAlg α) → EstAlg α

/-- A (randomized) estimation oracle: for each query `([lo, hi], ε, γ)` a distribution of
estimates. Each call samples afresh. -/
abbrev EstOracle := ℕ → ℕ → ℝ → ℝ → PMF ℝ

namespace EstAlg

variable {α : Type}

/-- The output distribution of an algorithm run against `Est`. -/
noncomputable def run (Est : EstOracle) : EstAlg α → PMF α
  | ret a => PMF.pure a
  | call lo hi ε γ k => (Est lo hi ε γ).bind (fun v => run Est (k v))

/-- **Cost at most `B`** on every run, when a call with parameters `(ε, γ)` costs `T(ε, γ) + 1`
and returning costs `1`. -/
def CostLE (T : ℝ → ℝ → ℝ) : EstAlg α → ℝ → Prop
  | ret _, B => 1 ≤ B
  | call _ _ ε γ k, B => ∀ v, CostLE T (k v) (B - (T ε γ + 1))

end EstAlg

open Classical in
/-- `W(S) = Σ_{j ∈ S} W_j` for the interval `S = [lo, hi] ⊆ [N]` (1-based `lo, hi`; `j : Fin N` is
the index `j + 1`). -/
noncomputable def intervalWeight {N : ℕ} (W : Fin N → ℝ) (lo hi : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N => lo ≤ j.val + 1 ∧ j.val + 1 ≤ hi), W j

/-- **Estimation-oracle specification** (Proposition 10.6): for every interval `S = [lo, hi]`,
precision `ε > 0` and failure probability `γ > 0`, `Pr[|Ŵ(S) − W(S)| ≥ ε] ≤ γ`. -/
def IsEstOracle {N : ℕ} (W : Fin N → ℝ) (Est : EstOracle) : Prop :=
  ∀ (lo hi : ℕ) (ε γ : ℝ), 0 < ε → 0 < γ →
    (Est lo hi ε γ).toOuterMeasure {v | ε ≤ |v - intervalWeight W lo hi|} ≤ ENNReal.ofReal γ

end QSpeedupDepth


