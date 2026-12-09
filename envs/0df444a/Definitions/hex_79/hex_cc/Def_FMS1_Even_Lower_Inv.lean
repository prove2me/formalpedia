-- Prove2me | Definitions.hex_79.hex_cc.Def_FMS1_Even_Lower_Inv
-- name    : FMS1_Even_Lower_Inv
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:26:52.061079+00:00
-- url     : https://prove2.me/theorems/79cc5c70-df81-5573-969c-d2aed28897a7
-- title:
--   The edge invariant $\mathrm{LInv}(k,i,a,c)$ of the $C_k$-process on $P^{\Delta}$
-- statement:
--   This bundle defines the arithmetic invariant satisfied by the indices of the endpoints of an edge present at time $i$ of the $C_k$-process on $P^{\Delta}$.
--
--   For natural numbers $k,i,a,c$, write $b=k-1$ and $\Sigma=\{\alpha(k-2)+\beta k:\alpha,\beta\in\mathbb N\}$ (`InSig k`). Then `LInv k i a c` is the conjunction of:
--
--   1. **Odd pairs.** If $a+c$ is odd, then
--   $$b^{\,i}-(a-c)\in\Sigma\qquad\text{and}\qquad b^{\,i}+(a-c)\in\Sigma .$$
--   2. **Even pairs.** If $a+c$ is even, there exist $\lambda,\mu,\beta,\delta\in\mathbb N$ and integers $\alpha,\gamma\ge -1$ with $\lambda+\mu+1\le b^{\,i-1}$ and
--   $$a=\lambda b-\alpha(k-2)-\beta k,\qquad c=\mu b-\gamma(k-2)-\delta k .$$
--
--   The integer computations are in $\mathbb Z$; the exponent $i-1$ uses natural-number subtraction (so it is $0$ when $i=0$), and the bound $\lambda+\mu+1\le b^{\,i-1}$ is in $\mathbb N$.
--
--   The docstring relates the odd part to the paper's Lemma 5.3 (in the form $\pm(a-c)\in A_i$) and describes the even part as an unconditional, inequality form of Lemma 5.4. The invariant is the inductive statement behind the even-$k$ lower bound, which shows that the target pair of $P^{\Delta}$ cannot be added early.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_6b.hex_26.Def_Cycbp_Sylvester

/-!
# Support definition `evl.inv_def`: the edge invariant `LInv k i a c` of the process on `P^Δ`

For indices `a, c` (of the endpoints of an edge present at time `i ≥ 1`), with `b = k − 1`:
* odd pair (`a + c` odd): `b^i − (a − c)` and `b^i + (a − c)` both lie in `Σ = (k−2)ℕ + kℕ`
  (`InSig`), i.e. `a − c ∈ A_i` and `c − a ∈ A_i` (main.tex (5.1), Lemma 5.3);
* even pair: `a = λ b − α (k−2) − β k`, `c = μ b − γ (k−2) − δ k` with `α, γ ≥ −1`,
  `β, δ, λ, μ ∈ ℕ` and `λ + μ + 1 ≤ b^(i−1)` (an unconditional, `≤` form of Lemma 5.4,
  which also implies Lemma 5.2: `a, c ≤ b^i − 1`).
-/

namespace Cycbp

/-- The invariant of an edge `{a, c}` (indices) at time `i` of the `C_k`-process on `P^Δ`. -/
def LInv (k i a c : ℕ) : Prop :=
  (¬ Even (a + c) →
      InSig k (((k : ℤ) - 1) ^ i - ((a : ℤ) - c)) ∧ InSig k (((k : ℤ) - 1) ^ i + ((a : ℤ) - c))) ∧
  (Even (a + c) →
      ∃ (lam mu bet del : ℕ) (alp gam : ℤ), -1 ≤ alp ∧ -1 ≤ gam ∧
        lam + mu + 1 ≤ (k - 1) ^ (i - 1) ∧
        (a : ℤ) = lam * ((k : ℤ) - 1) - alp * ((k : ℤ) - 2) - bet * k ∧
        (c : ℤ) = mu * ((k : ℤ) - 1) - gam * ((k : ℤ) - 2) - del * k)

end Cycbp


