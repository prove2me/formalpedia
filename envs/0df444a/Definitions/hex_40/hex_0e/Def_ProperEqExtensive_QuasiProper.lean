-- Prove2me | Definitions.hex_40.hex_0e.Def_ProperEqExtensive_QuasiProper
-- name    : ProperEqExtensive_QuasiProper
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T21:59:04.908889+00:00
-- url     : https://prove2.me/theorems/400e7acc-fee8-5e06-9555-394045c4138a
-- title:
--   Quasi-proper equilibria (sequence form)
-- statement:
--   Quasi-proper equilibria (van Damme 1984), stated in sequence form.
--
--   Let $(\Sigma,\mathcal J)$ be a tree-form decision problem with sequence-form polytope $X$. For a decision point $j$, let $A_j$ be its actions (child sequences $ja$). For a utility vector $u\in\mathbb R^\Sigma$, let $u^*[\sigma]=\max\{\langle u,x\rangle: x\in X,\ x[\sigma]=1\}$.
--
--   A strategy $x$ is an **$\epsilon$-quasi-proper best response** to $u$ if $x\in X$, $x[\sigma]>0$ for every $\sigma$, and for every decision point $j$ and actions $a,a'\in A_j$,
--   $$u^*[ja]<u^*[ja']\ \Longrightarrow\ x[ja]\le\epsilon\, x[ja'].$$
--   In behavioral terms, at each decision point, an action whose value with optimal continuation is worse than that of another action is played at most $\epsilon$ times as often.
--
--   In an extensive-form game, a profile $x$ is an **$\epsilon$-quasi-proper equilibrium** if each $x_i$ is an $\epsilon$-quasi-proper best response to player $i$'s utility vector $u_i(\cdot,x_{-i})$. A **quasi-proper equilibrium** is a limit of $\epsilon_t$-quasi-proper equilibria with $\epsilon_t\to0^+$.
--
--   As shown in Figure 3 of the source, quasi-proper equilibria refine quasi-perfect equilibria and are refined by normal-form proper equilibria (van Damme 1984).
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Section 1.2 (p. 4) and Appendix B, Figure 3 (p. 20); definition from van Damme, A relation between perfect equilibria in extensive form games and proper equilibria in normal form games, IJGT 13 (1984).

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Filter Topology

noncomputable section

namespace ProperEqExtensive

namespace TFDP

variable (T : TFDP)

/-- `x` is an `ε`-quasi-proper best response to `u` (van Damme 1984, in sequence form): `x ∈ X` is
fully mixed, and at every decision point `j`, if action `a` has a worse best continuation value than
action `a'` (`u*(ja) < u*(ja')`), then `x[ja] ≤ ε · x[ja']`. -/
def IsQuasiProperBR (u : Fin T.m → ℝ) (ε : ℝ) (x : Fin T.m → ℝ) : Prop :=
  x ∈ T.seqPoly ∧ (∀ σ, 0 < x σ) ∧
    ∀ j, ∀ a ∈ T.acts j, ∀ a' ∈ T.acts j, T.ustar u a < T.ustar u a' → x a ≤ ε * x a'

end TFDP

namespace EFG

variable (Γ : EFG)

/-- `ε`-quasi-proper equilibrium: every player plays an `ε`-quasi-proper best response. -/
def IsEpsQuasiProperEq (ε : ℝ) (x : Γ.Profile) : Prop :=
  ∀ i, (Γ.T i).IsQuasiProperBR (Γ.uvec i x) ε (x i)

/-- Quasi-proper equilibrium (van Damme 1984): a limit of `ε(t)`-quasi-proper equilibria with
`ε(t) > 0`, `ε(t) → 0`. -/
def IsQuasiProperEq (x : Γ.Profile) : Prop :=
  ∃ (xt : ℕ → Γ.Profile) (εt : ℕ → ℝ), (∀ t, 0 < εt t) ∧ Tendsto εt atTop (𝓝 0) ∧
    Tendsto xt atTop (𝓝 x) ∧ ∀ t, Γ.IsEpsQuasiProperEq (εt t) (xt t)

end EFG

end ProperEqExtensive


