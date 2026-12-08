-- Prove2me | Definitions.hex_a8.hex_5d.Def_InfoCausalityGW_Info
-- name    : InfoCausalityGW_Info
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:34.387165+00:00
-- url     : https://prove2.me/theorems/a85d2124-335b-547f-a4b2-ebb63095a6ee
-- title:
--   Shannon quantities of finite laws: entropy, conditional entropy, (conditional) mutual information, KL divergence (15)
-- statement:
--   A finite law is a function $p:\Omega\to\mathbb R$ on a finite sample space (a probability vector when $p\ge0$, $\sum p=1$); a random variable is a function $X:\Omega\to\alpha$ to a finite type, with law $p_X(a)=\sum_{\omega:X(\omega)=a}p(\omega)$.
--   1. $H(X)=-\sum_a p_X(a)\log_2p_X(a)$ (the published `FuchsVdGraaf.entropy` of the law), $H(X\mid Y)=H(X,Y)-H(Y)$.
--   2. $I(X:Y)=H(X)+H(Y)-H(X,Y)$ and $I(X:Y\mid Z)=H(X,Z)+H(Y,Z)-H(X,Y,Z)-H(Z)$.
--   3. Eq. (15): $D_{KL}(q\|p)=\sum_aq(a)\log_2\frac{q(a)}{p(a)}$ with $0\log0=0$.
--   4. The prefix $R_{<s}=(R_0,\dots,R_{s-1})$ of a database $r\in[k]^n$, encoded as the vector keeping the entries of index $<s$ and erasing the others.
--
--   **Formalization Note** Logarithms are base 2; every statement of the mission is invariant under the base. `klDiv` is used only where $\operatorname{supp}q\subseteq\operatorname{supp}p$ (where $\log(q/0)$ would otherwise be read as $0$). The erased-prefix vector is in bijection with $(r_0,\dots,r_{s-1})$, so all entropies agree.
-- source:
--   arXiv:2610.06604v1, Sec. II, p. 2; Sec. III B, Eq. (15), p. 5

import Mathlib
import Definitions.hex_0a.hex_1a.Def_FuchsVdGraaf_entropy

/-!
# Shannon quantities of finite laws

Pompili and Weilenmann, *Information causality does not single out the set of quantum
correlations*, arXiv:2610.06604v1, Sec. II (p. 2), Sec. III B, Eq. (15) (p. 5).

A finite law is a function `p : Ω → ℝ` on a finite sample space (a probability vector when
`IsProbVec p`); a random variable is a function `X : Ω → α` to a finite type. Entropies are the
published `FuchsVdGraaf.entropy` (`H(q) = −∑ q log₂ q`, `0 log 0 = 0`) of the law of the
variable. Every statement of the mission is invariant under the choice of logarithm base.
-/

namespace InfoCausalityGW

open scoped BigOperators

noncomputable section

/-- `p` is a probability vector: nonnegative entries summing to `1`. -/
def IsProbVec {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1

/-- The law of the random variable `X` under `p`: `law p X a = ∑_{ω : X ω = a} p ω`. -/
def law {Ω α : Type} [Fintype Ω] [DecidableEq α] (p : Ω → ℝ) (X : Ω → α) (a : α) : ℝ :=
  ∑ ω, if X ω = a then p ω else 0

/-- Shannon entropy `H(X)` (bits) of the random variable `X` under the law `p`. -/
def ent {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α] (p : Ω → ℝ) (X : Ω → α) : ℝ :=
  FuchsVdGraaf.entropy (law p X)

/-- Conditional entropy `H(X | Y) = H(X, Y) − H(Y)`. -/
def condEnt {Ω α β : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ent p (fun ω => (X ω, Y ω)) - ent p Y

/-- Mutual information `I(X : Y) = H(X) + H(Y) − H(X, Y)`. -/
def mi {Ω α β : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) : ℝ :=
  ent p X + ent p Y - ent p (fun ω => (X ω, Y ω))

/-- Conditional mutual information `I(X : Y | Z) = H(X, Z) + H(Y, Z) − H(X, Y, Z) − H(Z)`. -/
def cmi {Ω α β γ : Type} [Fintype Ω] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (p : Ω → ℝ) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : ℝ :=
  ent p (fun ω => (X ω, Z ω)) + ent p (fun ω => (Y ω, Z ω))
    - ent p (fun ω => (X ω, Y ω, Z ω)) - ent p Z

/-- Kullback–Leibler divergence, Eq. (15): `D(q ‖ p) = ∑_a q(a) log₂ (q(a) / p(a))`, with
`0 log 0 = 0`. Used only where `supp q ⊆ supp p`, where it is the (finite) divergence. -/
def klDiv {α : Type} [Fintype α] (q p : α → ℝ) : ℝ :=
  ∑ a, q a * Real.logb 2 (q a / p a)

/-- The prefix `R_{<s} = (R_0, …, R_{s−1})` of a database `r : Fin n → Fin k`, encoded as the
vector that keeps the entries of index `< s` and erases the others (`none`); it carries exactly
the information of `(r_0, …, r_{s−1})`. -/
def prefixOf {n k : ℕ} (r : Fin n → Fin k) (s : Fin n) : Fin n → Option (Fin k) :=
  fun i => if i < s then some (r i) else none

end

end InfoCausalityGW


