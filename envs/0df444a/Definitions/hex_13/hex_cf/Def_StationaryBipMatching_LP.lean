-- Prove2me | Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP
-- name    : StationaryBipMatching_LP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:31.139934+00:00
-- url     : https://prove2.me/theorems/13cf4c45-067c-5e7e-aeec-df9130413948
-- title:
--   The LPs (TLPon), (TLPoff), proposal probabilities, ε-hard types and ε-VWHC instances
-- statement:
--   For an LP solution $x=(x_{i,j}, x_{i,a})$: (TLPon) maximises $\sum_{i,j} r_{i,j}x_{i,j}$ subject to (1) $x_{i,a}+\sum_j x_{i,j}=\lambda_i$; (2) $\sum_{i\in H}x_{i,j}\le\gamma_j\,(1-\exp(-\sum_{i\in H}\lambda_i/\mu_i))$ for every $j$ and every $H\subseteq I$; (3) $x_{i,j}/\gamma_j\le x_{i,a}/\mu_i$; (4) $x\ge0$. (TLPoff) drops (3). $\mathrm{OPT}(\mathrm{TLPon})$, $\mathrm{OPT}(\mathrm{TLPoff})$ are the suprema of the objective over the feasible sets (in $\overline{\mathbb R}$), and optimal solutions are feasible points attaining them.
--
--   Proposal probabilities: $p_{i,j}=(x_{i,j}/\gamma_j)/(x_{i,a}/\mu_i)$ (Algorithm 1) and $p_{i,j}=(x_{i,j}/\gamma_j)/(1-e^{-\lambda_i/\mu_i})$ (Algorithm 3). $\mathrm{LP\text{-}Gain}_S=\sum_{j\in S}\sum_i r_{i,j}x_{i,j}$ and $\mathrm{LP\text{-}Gain}_j^{[a,b]}=\sum_{i:r_{i,j}\in[a,b]}x_{i,j}r_{i,j}$.
--
--   Definition 3.4, with $\varepsilon'=b^{-1}(2\varepsilon)$ passed explicitly: $j$ is $\varepsilon$-hard if some $r_j\ge0$ has (i) $\mathrm{LP\text{-}Gain}_j^{[r_j,r_j(1+\varepsilon)]}\ge(1-\varepsilon)\mathrm{LP\text{-}Gain}_j$ and (ii) $\sum_{i\in S_j,\,p_{i,j}\ge1-\varepsilon'}x_{i,j}/\gamma_j\ge1-2\varepsilon'$, $S_j=\{i:r_{i,j}\in[r_j,r_j(1+\varepsilon)]\}$. Definition 3.6: the instance is $\varepsilon$-VWHC (for $x$) if $\mathrm{LP\text{-}Gain}_{J\setminus H_\varepsilon}<\varepsilon\,\mathrm{LP\text{-}Gain}_J$. A boost function is continuous and strictly increasing on $[0,\infty)$ with $b(0)=0$ (Observations 3.1–3.3).
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, (TLPon) p. 5; (TLPoff) p. 43; p_{i,j} pp. 6, 43; LP-Gain pp. 9–10; Definitions 3.4 and 3.6, p. 11

import Definitions.hex_e0.hex_89.Def_StationaryBipMatching_Model

/-!
# The tightened LP relaxations (TLPon), (TLPoff) and the Section 3 notions built on them

AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1: (TLPon) p. 5, constraints (1)–(4);
(TLPoff) p. 43, constraints (54)–(56); proposal probabilities p. 6 (Algorithm 1, line 2) and
p. 43 (Algorithm 3, line 2); LP-Gain notation pp. 9–10; Definition 3.4 (ε-hard) and
Definition 3.6 (ε-VWHC), p. 11.
-/

open Real
open scoped Classical

namespace StationaryBipMatching

variable {m k : ℕ}

/-- A candidate solution of (TLPon)/(TLPoff): match rates `x_{i,j}` and abandonment rates
`x_{i,a}`. -/
structure LPSol (m k : ℕ) where
  /-- `x_{i,j}`. -/
  edge : Fin m → Fin k → ℝ
  /-- `x_{i,a}`. -/
  abandon : Fin m → ℝ

namespace Market

variable (M : Market m k)

/-- Objective of both LPs: `Σ_{i,j} r_{i,j} x_{i,j}`. -/
noncomputable def lpGain (x : LPSol m k) : ℝ :=
  ∑ i, ∑ j, M.reward i j * x.edge i j

/-- Constraints (1), (2) and (4) of (TLPon), shared with (TLPoff) as (54)–(56):
(1) `x_{i,a} + Σ_j x_{i,j} = λ_i`; (2) `Σ_{i∈H} x_{i,j} ≤ γ_j (1 − exp(−Σ_{i∈H} λ_i/μ_i))`
for every online `j` and every `H ⊆ I`; (4) nonnegativity. -/
def offFeasible (x : LPSol m k) : Prop :=
  (∀ i, x.abandon i + ∑ j, x.edge i j = M.offRate i) ∧
  (∀ j (H : Finset (Fin m)), ∑ i ∈ H, x.edge i j ≤
      M.onRate j * (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i)))) ∧
  (∀ i j, 0 ≤ x.edge i j) ∧ (∀ i, 0 ≤ x.abandon i)

/-- Feasibility for (TLPon) (p. 5): (1), (2), (4) and (3) `x_{i,j}/γ_j ≤ x_{i,a}/μ_i`. -/
def onFeasible (x : LPSol m k) : Prop :=
  M.offFeasible x ∧ ∀ i j, x.edge i j / M.onRate j ≤ x.abandon i / M.patience i

/-- `OPT(TLPon)`, the optimal value of (TLPon); the feasible set is nonempty (take `x = 0`,
`x_{i,a} = λ_i`) and the objective is bounded on it. -/
noncomputable def tlpOnValue : EReal :=
  ⨆ x : {x : LPSol m k // M.onFeasible x}, (M.lpGain x.val : EReal)

/-- `OPT(TLPoff)`. -/
noncomputable def tlpOffValue : EReal :=
  ⨆ x : {x : LPSol m k // M.offFeasible x}, (M.lpGain x.val : EReal)

/-- `x` is an optimal solution of (TLPon). -/
def IsTLPonOptimal (x : LPSol m k) : Prop :=
  M.onFeasible x ∧ ∀ y, M.onFeasible y → M.lpGain y ≤ M.lpGain x

/-- `x` is an optimal solution of (TLPoff). -/
def IsTLPoffOptimal (x : LPSol m k) : Prop :=
  M.offFeasible x ∧ ∀ y, M.offFeasible y → M.lpGain y ≤ M.lpGain x

/-- Algorithm 1, line 2 (p. 6): `p_{i,j} = (x_{i,j}/γ_j) / (x_{i,a}/μ_i)`. On (TLPon)-feasible
solutions `x_{i,a} > 0` (if `x_{i,a} = 0` then (3) forces every `x_{i,j} = 0` and (1) gives
`x_{i,a} = λ_i > 0`), so Lean's total division is never at `0` there. -/
noncomputable def pOn (x : LPSol m k) (i : Fin m) (j : Fin k) : ℝ :=
  (x.edge i j / M.onRate j) / (x.abandon i / M.patience i)

/-- Algorithm 3, line 2 (p. 43): `p_{i,j} = (x_{i,j}/γ_j) / (1 − exp(−λ_i/μ_i))`; the denominator
is positive since `λ_i, μ_i > 0`. -/
noncomputable def pOff (x : LPSol m k) (i : Fin m) (j : Fin k) : ℝ :=
  (x.edge i j / M.onRate j) / (1 - Real.exp (-(M.offRate i / M.patience i)))

/-- `LP-Gain_S = Σ_{j∈S} Σ_i r_{i,j} x_{i,j}` (p. 9). -/
noncomputable def lpGainSet (x : LPSol m k) (S : Finset (Fin k)) : ℝ :=
  ∑ j ∈ S, ∑ i, M.reward i j * x.edge i j

/-- `LP-Gain_j^{[a,b]} = Σ_{i : r_{i,j} ∈ [a,b]} x_{i,j} r_{i,j}` (Observation 3.2, p. 10). -/
noncomputable def lpGainBand (x : LPSol m k) (j : Fin k) (a b : ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => a ≤ M.reward i j ∧ M.reward i j ≤ b),
    x.edge i j * M.reward i j

/-- Definition 3.4 (p. 11), with `ε' = b⁻¹(2ε)` passed explicitly: online type `j` is ε-hard
(for the fixed LP solution `x`) if some `r_j ≥ 0` satisfies
(i) `LP-Gain_j^{[r_j, r_j(1+ε)]} ≥ (1−ε)·LP-Gain_j`, and
(ii) with `S_j = {i : r_{i,j} ∈ [r_j, r_j(1+ε)]}`, `Σ_{i∈S_j, p_{i,j} ≥ 1−ε'} x_{i,j}/γ_j ≥ 1 − 2ε'`. -/
def IsHard (x : LPSol m k) (ε ε' : ℝ) (j : Fin k) : Prop :=
  ∃ rj : ℝ, 0 ≤ rj ∧
    M.lpGainBand x j rj (rj * (1 + ε)) ≥ (1 - ε) * M.lpGainSet x {j} ∧
    ∑ i ∈ Finset.univ.filter (fun i => rj ≤ M.reward i j ∧ M.reward i j ≤ rj * (1 + ε) ∧
        1 - ε' ≤ M.pOn x i j), x.edge i j / M.onRate j ≥ 1 - 2 * ε'

/-- `H_ε`, the set of ε-hard online types. -/
noncomputable def hardSet (x : LPSol m k) (ε ε' : ℝ) : Finset (Fin k) :=
  Finset.univ.filter (fun j => M.IsHard x ε ε' j)

/-- Definition 3.6 (p. 11): the instance is ε-vertex-weighted highly-connected (for the fixed LP
solution `x`) if `LP-Gain_{J∖H_ε} < ε · LP-Gain_J`. -/
def IsVWHC (x : LPSol m k) (ε ε' : ℝ) : Prop :=
  M.lpGainSet x (Finset.univ \ M.hardSet x ε ε') < ε * M.lpGainSet x Finset.univ

end Market

/-- The boost functions admitted for `b(·)` of Observations 3.1–3.3 (pp. 10–11): continuous and
strictly increasing on `[0, ∞)`, with `b(0) = 0`. -/
def IsBoost (b : ℝ → ℝ) : Prop :=
  ContinuousOn b (Set.Ici 0) ∧ StrictMonoOn b (Set.Ici 0) ∧ b 0 = 0

end StationaryBipMatching


