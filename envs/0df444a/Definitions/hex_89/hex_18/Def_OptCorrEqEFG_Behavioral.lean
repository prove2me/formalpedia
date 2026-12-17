-- Prove2me | Definitions.hex_89.hex_18.Def_OptCorrEqEFG_Behavioral
-- name    : OptCorrEqEFG_Behavioral
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:04.675179+00:00
-- url     : https://prove2.me/theorems/8918ea3f-3ec6-5f39-b284-85238dac325c
-- title:
--   Behavioral strategies, Nash equilibria, reachability, δ and the map f
-- statement:
--   1. A **behavioral strategy profile** $\tau$ gives a probability distribution $\tau(I)$ on $A(I)$ at every information set; $P_\tau(v)$ is the product of the chance and action probabilities on the path to $v$, $P^v_\tau(w)$ the product on the path from $v$ to $w$ ($0$ if $w$ is not below $v$), $\mathbb E_\tau(U_i)=\sum_{v\in\mathcal L}P_\tau(v)u_i(v)$.
--   2. **Nash equilibrium**: $\mathbb E_\tau(U_i)\ge\mathbb E_{\tau|_{-i}[\tau'_i]}(U_i)$ for every player $i$ and every behavioral strategy $\tau'_i$ (p. 50).
--   3. $I\in\mathcal I_i$ is **reachable under $\tau|_{-i}$** if $P_{\tau|_{-i}[\alpha]}(I)>0$ for some behavioral strategy $\alpha$ of $i$ (p. 52).
--   4. $D^I_{\tau|_{-i}}(v)=P_{\tau|_{-i}[\alpha]}(v\mid I)$ for such an $\alpha$; $\mathbb E^I_\tau(U_i)=\sum_\ell\sum_{v\in I}D^I(v)P^v_\tau(\ell)u_i(\ell)$, and $\mathbb E^a_\tau(U_i)$ the same with $P^{a(v)}_\tau$, $a(v)$ the successor of $v$ along $a$ (p. 53).
--   5. $\delta(\tau,a)=0$ if $I$ is not reachable under $\tau|_{-i}$, else $\mathbb E^a_\tau(U_i)-\mathbb E^I_\tau(U_i)$ (p. 54).
--   6. $f(\tau)(a)=\dfrac{\tau(a)+\max(0,\delta(\tau,a))}{1+\sum_{b\sim a}\max(0,\delta(\tau,b))}$ with $b\sim a$ iff $a,b\in A(I)$ for the same $I$ (p. 54).
--   7. The product correlation plan of $\tau$: $\boldsymbol\sigma\mapsto\prod_i\prod_{I\in\mathcal I_i}\tau(I)(\sigma_i(I))$.
--
--   **Formalization Note** $\tau$ is given by its values on $A(I)$. The strategy $\alpha$ in $D^I$ is fixed by choice; Proposition 12 says the value does not depend on it. $D^I$ is set to $0$ where the paper leaves it undefined (unreachable $I$, where $\delta=0$).
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 6, pp. 17–19; Appendix H, pp. 50–54

import Mathlib
import Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game

set_option autoImplicit false

namespace OptCorrEqEFG

open Classical

/-!
# Behavioral strategies, Nash equilibria, and the map `f` of Section 6.2

Cheval, Horn, Paul and Shirmohammadi, *On the Complexity of the Optimal Correlated Equilibria in
Extensive-Form Games*, arXiv:2507.11509v2, Section 6 (pp. 17–19) and Appendix H (pp. 50–54).

**Formalization Note.**
* A behavioral strategy profile `𝝉 : 𝓘 → Δ(𝓐)` with `𝝉(I)(a) > 0 ⇒ a ∈ A(I)` (p. 50) is given by
  its values `τ i I a` on the actions `a ∈ A(I)` (the values off `A(I)` are `0` by definition);
  `IsBehavioral` says each `τ i I` is a probability vector. A behavioral strategy of player `i`
  is one component `τ i`; `τ|₋ᵢ[α]` is `Function.update τ i α`, the `i`-th component of `τ` being
  ignored wherever the paper writes the partial profile `τ|₋ᵢ`.
* `reach τ v = P_τ(v)` is the product of the edge weights (chance probabilities and action
  probabilities) along the path from the root (p. 50); `reachFrom τ v w = P^v_τ(w)` the product
  along the path from `v` to `w`, and `0` if `w` is not below `v`.
* `D^I_{τ|₋ᵢ}(v)` (p. 53) is the conditional probability `P_{τ|₋ᵢ[α]}(v | I)` for a behavioral
  strategy `α` of player `i` that reaches `I` with positive probability, chosen once and for all;
  Proposition 12 says that it does not depend on the choice. It is set to `0` when `I` is not
  reachable under `τ|₋ᵢ`, where the paper leaves it undefined (and `δ` is `0`).
* `δ(τ, a)` and `f(τ)(a)` (p. 54) are indexed by the player `i`, the information set `I ∈ 𝓘_i`
  and `a ∈ A(I)`; the sum over `b ∼ a` is the sum over `b ∈ A(I)` (including `b = a`).
-/

namespace EFG

variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

/-- Behavioral strategies of player `i`: a weight on every action of every information set. -/
abbrev BStrat (i : Fin G.n) : Type :=
  (I : Fin (G.numInfo i)) → Fin (G.numAct i I.val) → ℝ

/-- Behavioral strategy profiles. -/
abbrev BProf : Type := (i : Fin G.n) → G.BStrat i

/-- `α` is a behavioral strategy of player `i`: a probability distribution on `A(I)` at every
information set `I` (p. 50). -/
def IsBStrat {i : Fin G.n} (α : G.BStrat i) : Prop :=
  ∀ I, (∀ a, 0 ≤ α I a) ∧ ∑ a, α I a = 1

/-- `τ` is a behavioral strategy profile (p. 50). -/
def IsBehavioral (τ : G.BProf) : Prop := ∀ i, G.IsBStrat (τ i)

/-- `τ(I)(a)` read through natural-number indices (`0` outside the game). -/
noncomputable def bval (τ : G.BProf) (i : Fin G.n) (I a : ℕ) : ℝ :=
  if h : I < G.numInfo i then
    if h' : a < G.numAct i I then τ i ⟨I, h⟩ ⟨a, h'⟩ else 0
  else 0

/-- The weight of a path edge `(u, label)` under `τ`: the chance probability at a chance node,
`τ(I)(a)` at a node of information set `I` of player `i`. -/
noncomputable def edgeWeight (τ : G.BProf) (e : V × (ℚ ⊕ ℕ)) : ℝ :=
  match G.kind e.1, e.2 with
  | NodeKind.chance, Sum.inl q => (q : ℝ)
  | NodeKind.player i I, Sum.inr a => G.bval τ i I a
  | _, _ => 0

/-- `P_τ(v)`, the probability of reaching `v` under `τ` (p. 50). -/
noncomputable def reach (τ : G.BProf) (v : V) : ℝ :=
  ((G.path v).map (G.edgeWeight τ)).prod

/-- `P^v_τ(w)`, the probability of reaching `w` from `v` under `τ` (p. 50); `0` if `w` is not
reachable from `v`. -/
noncomputable def reachFrom (τ : G.BProf) (v w : V) : ℝ :=
  if G.Reaches v w then (((G.path w).drop (G.path v).length).map (G.edgeWeight τ)).prod else 0

/-- `E_τ(U_i) = Σ_{v ∈ 𝓛} P_τ(v) u_i(v)`, the expected payoff of player `i` under `τ`. -/
noncomputable def bexpPay (τ : G.BProf) (i : Fin G.n) : ℝ :=
  ∑ v ∈ G.leaves, G.reach τ v * G.util v i

/-- `E_τ(ω) = Σ_i ω_i E_τ(U_i)`. -/
noncomputable def bexpObj (τ : G.BProf) (ω : Fin G.n → ℚ) : ℝ :=
  ∑ i, (ω i : ℝ) * G.bexpPay τ i

/-- `τ|₋ᵢ[α]`: player `i` plays `α`, the others play `τ`. -/
def bdeviate (τ : G.BProf) (i : Fin G.n) (α : G.BStrat i) : G.BProf := Function.update τ i α

/-- **Nash equilibrium** in behavioral strategies (p. 50): no player `i` gains by switching to
another behavioral strategy `τ'_i`. -/
def IsNash (τ : G.BProf) : Prop :=
  ∀ (i : Fin G.n) (α : G.BStrat i), G.IsBStrat α → G.bexpPay (G.bdeviate τ i α) i ≤ G.bexpPay τ i

/-- `P_τ(I) = Σ_{v ∈ I} P_τ(v)`, the probability of reaching information set `I` of player `i`. -/
noncomputable def reachInfo (τ : G.BProf) (i : Fin G.n) (I : ℕ) : ℝ :=
  ∑ v ∈ Finset.univ.filter (G.InInfo i I), G.reach τ v

/-- `I` is **reachable under `τ|₋ᵢ`** (p. 52): some behavioral strategy `α` of player `i` gives
`P_{τ|₋ᵢ[α]}(I) > 0`. -/
def ReachableUnder (τ : G.BProf) (i : Fin G.n) (I : ℕ) : Prop :=
  ∃ α : G.BStrat i, G.IsBStrat α ∧ 0 < G.reachInfo (G.bdeviate τ i α) i I

/-- `D^I_{τ|₋ᵢ}(v) = P_{τ|₋ᵢ[α]}(v | I)` (p. 53) for a chosen behavioral strategy `α` of
player `i` reaching `I`; `0` if `I` is not reachable under `τ|₋ᵢ` or `v ∉ I`. -/
noncomputable def infoDist (τ : G.BProf) (i : Fin G.n) (I : ℕ) (v : V) : ℝ :=
  if h : G.ReachableUnder τ i I then
    ind (G.InInfo i I v) * G.reach (G.bdeviate τ i (Classical.choose h)) v /
      G.reachInfo (G.bdeviate τ i (Classical.choose h)) i I
  else 0

/-- The successor of node `v` along action `a` (if any). -/
noncomputable def actChild (v : V) (a : ℕ) : Option V :=
  if h : ∃ w, G.inEdge w = some (v, Sum.inr a) then some (Classical.choose h) else none

/-- `E^I_τ(U_i) = Σ_ℓ P^I_τ(ℓ) u_i(ℓ)` with `P^I_τ(ℓ) = Σ_{v ∈ I} D^I_{τ|₋ᵢ}(v) P^v_τ(ℓ)`
(p. 53). -/
noncomputable def expFromInfo (τ : G.BProf) (i : Fin G.n) (I : ℕ) : ℝ :=
  ∑ ℓ ∈ G.leaves, (∑ v ∈ Finset.univ.filter (G.InInfo i I),
    G.infoDist τ i I v * G.reachFrom τ v ℓ) * G.util ℓ i

/-- `E^a_τ(U_i) = Σ_ℓ P^a_τ(ℓ) u_i(ℓ)` with `P^a_τ(ℓ) = Σ_{v ∈ I} D^I_{τ|₋ᵢ}(v) P^{a(v)}_τ(ℓ)`,
`a(v)` the successor of `v` along `a` (p. 53). -/
noncomputable def expFromAct (τ : G.BProf) (i : Fin G.n) (I a : ℕ) : ℝ :=
  ∑ ℓ ∈ G.leaves, (∑ v ∈ Finset.univ.filter (G.InInfo i I),
    G.infoDist τ i I v *
      (match G.actChild v a with
       | some w => G.reachFrom τ w ℓ
       | none => 0)) * G.util ℓ i

/-- `δ(τ, a)` for `a ∈ A(I)`, `I ∈ 𝓘_i` (p. 54): `0` if `I` is not reachable under `τ|₋ᵢ`, and
`E^a_τ(U_i) − E^I_τ(U_i)` otherwise. -/
noncomputable def delta (τ : G.BProf) (i : Fin G.n) (I : Fin (G.numInfo i))
    (a : Fin (G.numAct i I.val)) : ℝ :=
  if G.ReachableUnder τ i I.val then G.expFromAct τ i I.val a.val - G.expFromInfo τ i I.val
  else 0

/-- The map `f` on behavioral strategy profiles (p. 18 and p. 54):
`f(τ)(a) = (τ(a) + max(0, δ(τ, a))) / (1 + Σ_{b ∼ a} max(0, δ(τ, b)))`, `b ∼ a` meaning that
`a` and `b` are actions of the same information set (so `b = a` is included). -/
noncomputable def fMap (τ : G.BProf) : G.BProf :=
  fun i I a => (τ i I a + max 0 (G.delta τ i I a)) / (1 + ∑ b, max 0 (G.delta τ i I b))

/-- The correlation plan of a behavioral profile: the pure profile `𝝈` has probability
`∏_i ∏_{I ∈ 𝓘_i} τ(I)(σ_i(I))` (each player mixes independently at every information set). -/
noncomputable def prodPlan (τ : G.BProf) : G.Prof → ℝ :=
  fun σ => ∏ i, ∏ I, τ i I (σ i I)

end EFG

end OptCorrEqEFG


