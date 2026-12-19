-- Prove2me | Definitions.hex_df.hex_11.Def_ProperEqExtensive_QPE
-- name    : ProperEqExtensive_QPE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T21:21:48.06978+00:00
-- url     : https://prove2.me/theorems/df115559-b53e-5010-a207-1ad0233bbb09
-- title:
--   Quasi-perfect equilibria (sequence form)
-- statement:
--   Quasi-perfect equilibria (van Damme 1984), stated in sequence form.
--
--   Let $(\Sigma,\mathcal J)$ be a tree-form decision problem with sequence-form polytope $X$. For a decision point $j$, let $p_j$ be its parent sequence and $A_j$ its actions (child sequences $ja$). For a utility vector $u\in\mathbb R^\Sigma$, let $u^*[\sigma]=\max\{\langle u,x\rangle: x\in X,\ x[\sigma]=1\}$ be the best utility of a strategy playing to $\sigma$.
--
--   A strategy $x$ is an **$\epsilon$-quasi-perfect best response** to $u$ if $x\in X$, $x[\sigma]>0$ for every $\sigma$, and for every decision point $j$ and actions $a,a'\in A_j$,
--   $$u^*[ja]<u^*[ja']\ \Longrightarrow\ x[ja]\le\epsilon\, x[p_j].$$
--   In behavioral terms, an action that is worse than another action at the same decision point, when the player's own later play is optimal, has conditional probability at most $\epsilon$.
--
--   In an extensive-form game, a profile $x=(x_i)_i$ is an **$\epsilon$-quasi-perfect equilibrium** if each $x_i$ is an $\epsilon$-quasi-perfect best response to player $i$'s utility vector $u_i(\cdot,x_{-i})$. A profile is a **quasi-perfect equilibrium** if it is the limit of $\epsilon_t$-quasi-perfect equilibria $x^{(t)}$ for some sequence $\epsilon_t>0$ with $\epsilon_t\to 0$.
--
--   Normal-form proper equilibria refine quasi-perfect equilibria (van Damme 1984). Appendix A of the source discusses a game in which the inclusion is strict.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.2 (p. 4) and Appendix A (p. 19); definition from van Damme, A relation between perfect equilibria in extensive form games and proper equilibria in normal form games, IJGT 13 (1984), and Miltersen–Sørensen (2010) in sequence form.

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

noncomputable section

namespace ProperEqExtensive

namespace TFDP

variable (T : TFDP)

/-- `x` is an `ε`-quasi-perfect best response to `u` (van Damme 1984, in sequence form): `x ∈ X`
is fully mixed, and at every decision point `j`, an action `a` whose best continuation value is
worse than that of another action `a'` (`u*(ja) < u*(ja')`) has behavioral probability at most
`ε`, i.e. `x[ja] ≤ ε · x[p_j]`. -/
def IsQuasiPerfectBR (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ) : Prop :=
  x ∈ T.seqPoly ∧ (∀ σ, 0 < x σ) ∧
    ∀ j, ∀ a ∈ T.acts j, ∀ a' ∈ T.acts j, T.ustar u a < T.ustar u a' → x a ≤ ε * x (T.parent j)

end TFDP

namespace EFG

variable (Γ : EFG)

/-- `ε`-quasi-perfect equilibrium: every player plays an `ε`-quasi-perfect best response to its
utility vector. -/
def IsEpsQuasiPerfectEq (ε : ℝ) (x : Γ.Profile) : Prop :=
  ∀ i, (Γ.T i).IsQuasiPerfectBR (Γ.uvec i x) ε (x i)

/-- Quasi-perfect equilibrium (van Damme 1984): a limit of `ε(t)`-quasi-perfect equilibria with
`ε(t) > 0`, `ε(t) → 0`. -/
def IsQuasiPerfectEq (x : Γ.Profile) : Prop :=
  ∃ (xt : ℕ → Γ.Profile) (εt : ℕ → ℝ), (∀ t, 0 < εt t) ∧ Tendsto εt atTop (𝓝 0) ∧
    Tendsto xt atTop (𝓝 x) ∧ ∀ t, Γ.IsEpsQuasiPerfectEq (εt t) (xt t)

end EFG

end ProperEqExtensive


