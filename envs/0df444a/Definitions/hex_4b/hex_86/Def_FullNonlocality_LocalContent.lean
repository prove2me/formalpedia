-- Prove2me | Definitions.hex_4b.hex_86.Def_FullNonlocality_LocalContent
-- name    : FullNonlocality_LocalContent
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:46.340092+00:00
-- url     : https://prove2.me/theorems/4b8668b7-6ac3-564b-9c56-c63453190253
-- title:
--   Local distributions, local content $\mathrm{LC}(p)$ and full nonlocality of a Bell-scenario distribution (Sec. II A, Eqs. (2)-(4), p. 2)
-- statement:
--   Consider a finite Bell scenario: Alice has inputs $x\in[n]$ and outputs $a\in[m_A]$, Bob has inputs $y\in[n']$ and outputs $b\in[m_B]$. A distribution is a real family $p(a,b|x,y)$; it is a **behaviour** if $p\ge0$ and $\sum_{a,b}p(a,b|x,y)=1$ for every $(x,y)$.
--
--   For $\boldsymbol\alpha=[\alpha_1,\dots,\alpha_n]\in[m_A]^n$ and $\boldsymbol\beta=[\beta_1,\dots,\beta_{n'}]\in[m_B]^{n'}$ the **local deterministic strategy** is $D_{\boldsymbol\alpha,\boldsymbol\beta}(a,b|x,y)=\delta_{\alpha_x,a}\,\delta_{\beta_y,b}$. A distribution is **local** if it is a convex combination $\sum_{\boldsymbol\alpha,\boldsymbol\beta}w(\boldsymbol\alpha,\boldsymbol\beta)\,D_{\boldsymbol\alpha,\boldsymbol\beta}$ with $w\ge0$, $\sum w=1$ (Eq. (4)).
--
--   The **local content** of $p$ is
--   $$\mathrm{LC}(p)=\sup\{q\in[0,1]:\ p=q\,p_L+(1-q)\,p_{NL}\ \text{with } p_L \text{ local and } p_{NL} \text{ a behaviour}\}$$
--   (Eq. (2); $p_{NL}$ is an arbitrary probability distribution, footnote 1). A distribution $p$ is **fully nonlocal** if it is a behaviour and $\mathrm{LC}(p)=0$.
--
--   **Formalization Note** Inputs and outputs are `Fin n`, `Fin mA`, `Fin n'`, `Fin mB` (0-based; the paper's $x\in\{1,\dots,n\}$ is `x.val + 1`). Behaviours and $D_{\boldsymbol\alpha,\boldsymbol\beta}$ are the published `BellDetEff.TwoParty.IsBehaviour` and `deterministic`. The local set is taken in the form (4); the paper states that (3) and (4) describe the same set. `localContent` is the real `sSup` of the set of admissible $q$; this set is bounded above by $1$ and contains $0$ whenever $p$ is a behaviour, so for a behaviour `sSup` is the supremum (for a non-behaviour the set is empty and the value is $0$, which is why `IsFullyNonlocal` also requires `IsBehaviour`). For a scenario with no inputs ($n=0$ or $n'=0$) every behaviour is local and $\mathrm{LC}=1$.
-- source:
--   Renner, Lobo, Konderak, Augusiak, Acín, arXiv:2604.26605v1, Sec. II A, Eqs. (2)-(4), p. 2

import Mathlib
import Definitions.hex_e8.hex_c7.Def_BellDetEff_TwoParty_Behaviour

set_option autoImplicit false

open BellDetEff.TwoParty

/-!
Local behaviours, local content and full nonlocality of a Bell-scenario distribution
(Renner, Lobo, Konderak, Augusiak, Acín, *All pure entangled states can lead to fully nonlocal
correlations*, arXiv:2604.26605v1, Sec. II A, Eqs. (2)-(4), p. 2).

A distribution of a finite Bell scenario with `n` inputs `x : Fin n` and `mA` outputs `a : Fin mA`
for Alice, `n'` inputs `y : Fin n'` and `mB` outputs `b : Fin mB` for Bob is a real function
`p a b x y = p(a, b|x, y)`; it is a behaviour (`BellDetEff.TwoParty.IsBehaviour`) when it is a
probability distribution over `(a, b)` for every `(x, y)`. The local deterministic strategy
`D_{α,β}(a, b|x, y) = δ_{α_x, a} δ_{β_y, b}` (Eq. (4)) is `BellDetEff.TwoParty.deterministic α β`.
-/

namespace FullNonlocality

variable {n n' mA mB : ℕ}

/-- The local behaviour `∑_{α,β} w(α, β) D_{α,β}` of Eq. (4), p. 2, for weights
`w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ` on the local deterministic strategies
`α = [α_1, …, α_n]`, `β = [β_1, …, β_{n'}]`. -/
noncomputable def localMix (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ) :
    Fin mA → Fin mB → Fin n → Fin n' → ℝ :=
  fun a b x y => ∑ α, ∑ β, w α β * deterministic α β a b x y

/-- `w` is a probability vector on the local deterministic strategies. -/
def IsStrategyWeights (w : (Fin n → Fin mA) → (Fin n' → Fin mB) → ℝ) : Prop :=
  (∀ α β, 0 ≤ w α β) ∧ ∑ α, ∑ β, w α β = 1

/-- A local distribution (Eqs. (3)-(4), p. 2): a convex combination of the finitely many local
deterministic strategies `D_{α,β}`. -/
def IsLocal (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) : Prop :=
  ∃ w, IsStrategyWeights w ∧ p = localMix w

/-- The admissible weights of the decomposition (2), p. 2: `q ∈ [0, 1]` such that
`p = q · pL + (1 − q) · pNL` with `pL` local and `pNL` an arbitrary probability distribution
(footnote 1). -/
def LocalWeights (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) : Set ℝ :=
  {q | 0 ≤ q ∧ q ≤ 1 ∧ ∃ pL pNL : Fin mA → Fin mB → Fin n → Fin n' → ℝ,
    IsLocal pL ∧ IsBehaviour pNL ∧ ∀ a b x y, p a b x y = q * pL a b x y + (1 - q) * pNL a b x y}

/-- The local content `LC(p)` (p. 2): the largest weight `q` of a local part in a decomposition
(2), taken as the real supremum of `LocalWeights p`. The set is bounded above by `1`, and it
contains `0` whenever `p` is a behaviour (take `pNL = p`). -/
noncomputable def localContent (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) : ℝ :=
  sSup (LocalWeights p)

/-- A distribution is fully nonlocal (p. 2) if it is a behaviour with local content `0`. -/
def IsFullyNonlocal (p : Fin mA → Fin mB → Fin n → Fin n' → ℝ) : Prop :=
  IsBehaviour p ∧ localContent p = 0

end FullNonlocality


