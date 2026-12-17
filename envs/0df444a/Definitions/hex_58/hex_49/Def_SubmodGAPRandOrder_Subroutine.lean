-- Prove2me | Definitions.hex_58.hex_49.Def_SubmodGAPRandOrder_Subroutine
-- name    : SubmodGAPRandOrder_Subroutine
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:54:19.116145+00:00
-- url     : https://prove2.me/theorems/584939ce-8d75-5b0c-abd5-e0507bcfde90
-- title:
--   The fractional β-approximate assignment subroutine and the law of a run of Algorithms 1 and 2
-- statement:
--   A **subroutine** maps an instance and a set $Q$ of revealed items to the law of a (possibly randomized) fractional assignment $\tilde x(Q)$.
--   It is **local** if its output for $Q$ depends only on what an online algorithm has seen: the budgets, the costs of the items of $Q$, and the values of $f$ on assignments of items of $Q$.
--   It is a **fractional $\beta$-approximate assignment subroutine** if it is local, every possible $\tilde x(Q)$ is feasible for the relaxation (2) on $Q$, and $\mathbb E[F(\tilde x(Q))]\ge\beta f(x^*(Q))$ for every $Q$, where $F$ is the multilinear extension of $f$.
--   It is a **$\rho$-approximation for the relaxation** if instead $\mathbb E[F(\tilde x(Q))]\ge\rho\max\{F(x):x\text{ feasible for (2) on }Q\}$ (the guarantee of the continuous greedy algorithm, $\rho=1-1/e$).
--   In round $\ell$ of Algorithms 1 and 2 with sampling length $t$: if $\ell\le t$ no agent is drawn; otherwise $\tilde x\sim\tilde x(Q_\ell)$ and $j(\ell)=j$ with probability $\tilde x_{\pi(\ell),j}$, $j(\ell)=0$ with the remaining probability.
--
--   **Formalization Note** The paper writes $F(\tilde x(Q))\ge\beta f(x^*(Q))$; its proofs use only the expectation (pp. 9–11), which is the weaker requirement. The output depends on the set $Q$, not on its arrival order.
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Section 2.2, p. 7; Algorithm 1, p. 8; pp. 9–10

import Mathlib
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_34.hex_2b.Def_SubmodGAPRandOrder_Instance
import Definitions.hex_c2.hex_5e.Def_SubmodGAPRandOrder_RandomOrder

namespace SubmodGAPRandOrder

/-!
# The fractional β-approximate subroutine and the law of a run

Klimm and Knaack, *Submodular Welfare Maximization with Budget Constraints in the Random-Order
Model*, arXiv:2606.22520v1: the random-order model (Section 2.2, pp. 6–7), the subroutine
`x̃(Q_ℓ)` "fractional β-approximate assignment of revealed items `Q_ℓ`" (p. 7, Algorithm 1 on
p. 8; "potentially randomized computation", pp. 9–10), and the draw of `j(ℓ)` (Algorithm 1, p. 8;
Algorithm 2, p. 13).

**Formalization Note.**
* A subroutine maps an instance `I` (with `n` items and `m` agents) and a revealed item set `Q`
  to the law `sub I Q` of the (possibly randomized) fractional assignment `x̃(Q)`, a probability
  mass function on `ℝ^{n×m}`. It is a function of the *set* `Q`, not of the order in which `Q`
  arrived (the analysis, pp. 8–11, relies on this).
* Online information (p. 7: the algorithm knows `n` and every `B_j`, sees the cost vectors of the
  revealed items and may query `f` on assignments of the revealed items only): `IsLocal sub`
  requires `sub I Q = sub I' Q` whenever `I` and `I'` have the same budgets, the same costs on
  the items of `Q`, and the same value of `f` on every assignment of items of `Q`.
* `IsApproxSubroutine sub β`: `sub` is local, every `x̃` in the support of `sub I Q` is feasible
  for the relaxation (2) on `Q` (`FracFeasibleOn`), and `E_x̃[F(x̃(Q))] ≥ β · f(x*(Q))`, with `F`
  the multilinear extension `NonmonotoneSubmod.Shared.F I.f`. The paper writes
  `F(x̃(Q)) ≥ β f(x*(Q))` (p. 7) and its proofs use only the expectation (pp. 9–11); the
  expectation form is the weaker requirement, so theorems assuming it are more general.
* `IsRelaxApproxSubroutine sub ρ` is the same with `E_x̃[F(x̃(Q))] ≥ ρ · max_{(2) on Q} F`, the
  guarantee of the continuous greedy algorithm (Lemma 2.2, p. 6, quoted from [7]).
* `gapDraw I sub t π k` is the law of the agent `j(ℓ)` of round `ℓ = k + 1`: in the sampling
  phase (`ℓ ≤ t`) no agent (`none`); otherwise draw `x̃ ~ sub I Q_ℓ`, then `j(ℓ) = j` with
  probability `x̃_{π(ℓ),j}` and `0` (`none`) with the remaining probability.
  `gapRunDist I sub t` is the law of a run of Algorithms 1 and 2 with sampling length `t`.
-/

variable {n m : ℕ}

/-- A (possibly randomized) subroutine: the law of the fractional assignment `x̃(Q)` computed
for the revealed item set `Q` of the instance `I`. -/
abbrev Subroutine (n m : ℕ) : Type :=
  Instance n m → Finset (Fin n) → PMF (Fin n × Fin m → ℝ)

/-- `I` and `I'` look the same to an online algorithm that has revealed the items `Q`: same
budgets, same costs of the items of `Q`, same `f` on every assignment of items of `Q`. -/
def AgreeOn (I I' : Instance n m) (Q : Finset (Fin n)) : Prop :=
  I.B = I'.B ∧ (∀ i ∈ Q, ∀ j, I.c i j = I'.c i j) ∧
    ∀ S : Finset (Fin n × Fin m), (∀ p ∈ S, p.1 ∈ Q) → I.f S = I'.f S

/-- The subroutine only uses the information revealed so far. -/
def IsLocal (sub : Subroutine n m) : Prop :=
  ∀ (I I' : Instance n m) (Q : Finset (Fin n)), AgreeOn I I' Q → sub I Q = sub I' Q

/-- A fractional `β`-approximate assignment subroutine (p. 7): local, always returning a
feasible solution of the relaxation (2) on `Q`, with `E[F(x̃(Q))] ≥ β · f(x*(Q))`. -/
def IsApproxSubroutine (sub : Subroutine n m) (β : ℝ) : Prop :=
  IsLocal sub ∧ ∀ (I : Instance n m) (Q : Finset (Fin n)),
    (∀ x ∈ (sub I Q).support, I.FracFeasibleOn Q x) ∧
      β * I.optOn Q ≤ pmfExpect (sub I Q) (NonmonotoneSubmod.Shared.F I.f)

/-- A subroutine that is a `ρ`-approximation for the relaxation (2) on `Q` (as the continuous
greedy algorithm with `ρ = 1 − 1/e`, Lemma 2.2): local, feasible for (2) on `Q`, with
`E[F(x̃(Q))] ≥ ρ · max {F(x) : x feasible for (2) on Q}`. -/
def IsRelaxApproxSubroutine (sub : Subroutine n m) (ρ : ℝ) : Prop :=
  IsLocal sub ∧ ∀ (I : Instance n m) (Q : Finset (Fin n)),
    (∀ x ∈ (sub I Q).support, I.FracFeasibleOn Q x) ∧
      ρ * I.relaxOptOn Q ≤ pmfExpect (sub I Q) (NonmonotoneSubmod.Shared.F I.f)

/-- The law of `j(ℓ)` in round `ℓ = k + 1` (Algorithms 1 and 2): `none` in the sampling phase
`ℓ ≤ t`; otherwise `x̃ ~ sub I Q_ℓ` and `P[j(ℓ) = j] = x̃_{π(ℓ),j}`,
`P[j(ℓ) = 0] = 1 − ∑_{j'} x̃_{π(ℓ),j'}`. -/
noncomputable def gapDraw (I : Instance n m) (sub : Subroutine n m) (t : ℕ)
    (π : Equiv.Perm (Fin n)) (k : Fin n) : PMF (Option (Fin m)) :=
  if t ≤ k.val then
    (sub I (revealed π (k.val + 1))).bind (fun x => selectOpt (fun j => x (π k, j)))
  else PMF.pure none

/-- The law of a run `(π, X, j)` of Algorithms 1 and 2 with sampling length `t`: uniform `π`,
fair coin `X`, and the agent draws `j(ℓ)` of all rounds. -/
noncomputable def gapRunDist (I : Instance n m) (sub : Subroutine n m) (t : ℕ) :
    PMF (Run n (Fin m)) :=
  runDist (fun π k => gapDraw I sub t π k)

end SubmodGAPRandOrder


