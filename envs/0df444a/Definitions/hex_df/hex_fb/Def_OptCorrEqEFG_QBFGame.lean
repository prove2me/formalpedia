-- Prove2me | Definitions.hex_df.hex_fb.Def_OptCorrEqEFG_QBFGame
-- name    : OptCorrEqEFG_QBFGame
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:06.876919+00:00
-- url     : https://prove2.me/theorems/dffbcd05-94e3-5ef7-8204-e83440b294e3
-- title:
--   Quantified Boolean formulas in DNF, explicit proofs, the game G_Φ and good profiles
-- statement:
--   Let $\Phi=Q_1x_1\cdots Q_nx_n\,\varphi$ with $Q_i\in\{\exists,\forall\}$ and $\varphi=t_1\vee\dots\vee t_m$ in DNF (p. 27).
--
--   1. **Truth** of $\Phi$ by the usual recursion over the quantifier prefix; $\theta\models t$ if $\theta$ satisfies every literal of $t$.
--   2. **Explicit proof** (p. 29; non-empty, p. 12): a non-empty set $P$ of pairs $(\theta,t)$ with $\theta\models t$ such that, for universal $x_i$, if $\ell_1,\dots,\ell_i$ appears in $P$ then $\ell_1,\dots,\ell_{i-1},\bar\ell_i$ appears in $P$. **Minimal**: for existential $x_i$, if $\ell_1,\dots,\ell_i$ appears then $\ell_1,\dots,\ell_{i-1},\bar\ell_i$ does not.
--   3. **The game $G_\Phi$** (pp. 27–29): a chance root moving uniformly to the gadgets $C_i$ (every $i$), ${}_jK_i$ (universal $x_j$, $i<j$) and $D_j$ (universal $x_j$). In each gadget the assignment player $\eta$ (information set $A_i$ for the gadget's variable $x_i$) plays $x_i$ or $\bar x_i$; then: in $C_i$ the formula player $f$ (single information set $C$) picks a term $t$, objective $1$ iff $\bar\ell_i\notin t$; in ${}_jK_i$ player $\forall_j$ (information set ${}_jK_i$) guesses the literal, objective $1$ iff correct; in $D_j$ player $\forall_j$ (information set $D_j$) plays $\checkmark$ (objective $1$), the same literal ($\forall_j$ gets $+1$) or the opposite one ($\forall_j$ gets $-1$). All other payoffs are $0$.
--   4. As in footnote 3 (p. 10), $G_\Phi$ has an extra **objective player** with no decision node whose payoff is the objective value of each leaf, and the objective $\omega$ is that player's payoff.
--   5. A pair $(\theta,t)$ is **valid** if $\theta\models t$; its **good profile** $\sigma^p$ plays $\theta$ at the $A_i$, $t$ at $C$, $\theta(x_i)$ at ${}_jK_i$ and $\checkmark$ at $D_j$.
--
--   **Formalization Note** Variables are $\mathrm{Fin}\,n$, terms finite sets of literals indexed by $\mathrm{Fin}\,m$. Players: $0=\eta$, $1=f$, $2=$ objective player, $3+r=\forall_j$ for the universal variable of rank $r$.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 3, pp. 10–12; Appendix C, pp. 27–30

import Mathlib
import Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game

set_option autoImplicit false

namespace OptCorrEqEFG

open Classical

/-!
# Quantified Boolean formulas in DNF, explicit proofs, and the reduction game `G_Φ`

Cheval, Horn, Paul and Shirmohammadi, *On the Complexity of the Optimal Correlated Equilibria in
Extensive-Form Games*, arXiv:2507.11509v2, Section 3 (pp. 10–12) and Appendix C (pp. 27–30).

`Φ = Q_1 x_1 Q_2 x_2 ⋯ Q_n x_n φ` with `Q_i ∈ {∃, ∀}` and `φ = t_1 ∨ ⋯ ∨ t_m` in disjunctive
normal form. The game `G_Φ` has a chance root that moves uniformly to a family of gadgets, one
Compatibility gadget `C_i` per variable, one Knowledge gadget `_jK_i` per universal `x_j` and
`i < j`, and one Doubt gadget `D_j` per universal `x_j`. In a gadget for the variable `x_i`, the
assignment player `η` (information set `A_i`) plays the literal `x_i` or `x̄_i`; then the second
player moves from one information set: the formula player `f` (information set `C`) picks a term
in `C_i`; player `∀_j` guesses `η`'s literal in `_jK_i`; player `∀_j` plays `x_j`, `x̄_j` or `✓`
in `D_j`. The outcomes are `0`, `1`, `∀_j^+`, `∀_j^-` (p. 28).

**Formalization Note.**
* Variables are `Fin n` (the paper's `x_1, …, x_n` are `x_0, …, x_{n−1}`; "`i < j`" is unchanged).
  A literal is a pair `(i, b)`: `(i, true)` is `x_i`, `(i, false)` is `x̄_i`. A term is a finite set
  of literals and the terms are indexed by `Fin m`. An assignment `θ ∈ 𝔹ⁿ` is `Fin n → Bool`.
* **Linear objective (footnote 3, p. 10).** The outcomes `0` and `1` give every player `0` and
  differ only in the objective value, which no linear function of the players' payoffs can
  express. As footnote 3 prescribes, `G_Φ` has one more player, the *objective player*, with no
  decision node, whose payoff at each leaf is the objective value of that leaf, and the objective
  is `ω = ` that player's payoff (`objΦ`). The players are `0 = η`, `1 = f`, `2 =` objective
  player, and `3 + r = ∀_j` for the universal variable `x_j` of rank `r` among the universal
  variables.
* Information sets: `η` has `A_i` = index `i` (two actions: `0 = x̄_i`, `1 = x_i`); `f` has `C` =
  index `0` (action `k` = term `t_k`); `∀_j` has `_jK_i` = index `i` for `i < j` (actions
  `0 = x̄_i`, `1 = x_i`) and `D_j` = index `j` (actions `0 = x̄_j`, `1 = x_j`, `2 = ✓`).
* "`ℓ_1, …, ℓ_i` appears in `P`" (p. 29) means that some pair of `P` has an assignment whose
  values on `x_1, …, x_i` are `ℓ_1, …, ℓ_i`. The overbars of p. 29 (lost in the text layer) are
  read from the page image: the universal condition asks for `ℓ_1, …, ℓ_{i−1}, ℓ̄_i`.
-/

/-- A fully quantified Boolean formula in prenex form with a DNF matrix (p. 27). -/
structure DNFQBF where
  /-- the number of variables -/
  n : ℕ
  /-- `univ i = true` iff `Q_i = ∀` -/
  univ : Fin n → Bool
  /-- the number of terms -/
  m : ℕ
  /-- the literals of each term (`(i, true)` is `x_i`, `(i, false)` is `x̄_i`) -/
  term : Fin m → Finset (Fin n × Bool)

namespace DNFQBF

variable (Φ : DNFQBF)

/-- `θ ⊨ t_k`: the assignment satisfies every literal of the term. -/
def Sat (θ : Fin Φ.n → Bool) (k : Fin Φ.m) : Prop := ∀ l ∈ Φ.term k, θ l.1 = l.2

/-- The truth value of `Q_{i+1} x_{i+1} ⋯ Q_n x_n φ` with the variables before position `i`
fixed by `θ`. -/
def evalFrom (i : ℕ) (θ : Fin Φ.n → Bool) : Prop :=
  if h : i < Φ.n then
    if Φ.univ ⟨i, h⟩ then ∀ b : Bool, evalFrom (i + 1) (Function.update θ ⟨i, h⟩ b)
    else ∃ b : Bool, evalFrom (i + 1) (Function.update θ ⟨i, h⟩ b)
  else ∃ k, Φ.Sat θ k
termination_by Φ.n - i

/-- `Φ` is true. -/
def IsTrue : Prop := Φ.evalFrom 0 (fun _ => false)

/-- The assignments `θ` and `θ'` agree on the variables before `x_i` (`ℓ_1, …, ℓ_{i−1}`). -/
def AgreeBelow (θ θ' : Fin Φ.n → Bool) (i : Fin Φ.n) : Prop := ∀ j : Fin Φ.n, j < i → θ j = θ' j

/-- An **explicit proof** of `Φ` (p. 29; non-empty as in Section 3, p. 12): a non-empty set `P`
of pairs `(θ, t)` such that every pair is valid (`θ ⊨ t`) and, for every universal `x_i`, if
`ℓ_1, …, ℓ_i` appears in `P` then `ℓ_1, …, ℓ_{i−1}, ℓ̄_i` appears in `P`. -/
structure IsExplicitProof (P : Finset ((Fin Φ.n → Bool) × Fin Φ.m)) : Prop where
  nonempty : P.Nonempty
  valid : ∀ p ∈ P, Φ.Sat p.1 p.2
  univ_closed : ∀ i : Fin Φ.n, Φ.univ i = true → ∀ p ∈ P,
    ∃ q ∈ P, Φ.AgreeBelow p.1 q.1 i ∧ q.1 i = !(p.1 i)

/-- An explicit proof is **minimal** (p. 29): for every existential `x_i`, if `ℓ_1, …, ℓ_i`
appears in `P` then `ℓ_1, …, ℓ_{i−1}, ℓ̄_i` does not. -/
def IsMinimal (P : Finset ((Fin Φ.n → Bool) × Fin Φ.m)) : Prop :=
  ∀ i : Fin Φ.n, Φ.univ i = false → ∀ p ∈ P, ∀ q ∈ P, Φ.AgreeBelow p.1 q.1 i → q.1 i = p.1 i

/-- The gadgets of `G_Φ` (p. 28–29), before the validity side conditions. -/
inductive Gadget (n : ℕ) where
  | compat (i : Fin n)
  | know (j i : Fin n)
  | doubt (j : Fin n)
  deriving DecidableEq, Fintype

/-- `_jK_i` exists for universal `x_j` and `i < j`; `D_j` for universal `x_j`. -/
def GadgetValid : Gadget Φ.n → Prop
  | Gadget.compat _ => True
  | Gadget.know j i => Φ.univ j = true ∧ i < j
  | Gadget.doubt j => Φ.univ j = true

instance instDecidableGadgetValid : DecidablePred Φ.GadgetValid := fun g => by
  cases g <;> unfold GadgetValid <;> infer_instance

/-- The gadgets of `G_Φ`. -/
abbrev Gad : Type := {g : Gadget Φ.n // Φ.GadgetValid g}

/-- The variable of a gadget (the information set `A_i` of `η` at its first node). -/
def gadVar : Gadget Φ.n → Fin Φ.n
  | Gadget.compat i => i
  | Gadget.know _ i => i
  | Gadget.doubt j => j

/-- The number of actions of the second player of a gadget. -/
def secActs : Gadget Φ.n → ℕ
  | Gadget.compat _ => Φ.m
  | Gadget.know _ _ => 2
  | Gadget.doubt _ => 3

/-- The number of universal variables. -/
noncomputable def numUniv : ℕ := (Finset.univ.filter (fun k => Φ.univ k = true)).card

/-- The rank of `x_j` among the universal variables. -/
noncomputable def univRank (j : Fin Φ.n) : ℕ :=
  (Finset.univ.filter (fun k => Φ.univ k = true ∧ k < j)).card

theorem univRank_lt (j : Fin Φ.n) (hj : Φ.univ j = true) : Φ.univRank j < Φ.numUniv := by
  unfold univRank numUniv
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨j, ?_, ?_⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact hk.1
  · simp [hj]
  · simp

/-- The players of `G_Φ`: `0 = η`, `1 = f`, `2 =` objective player, `3 + r = ∀` players. -/
abbrev Player : Type := Fin (Φ.numUniv + 3)

/-- Player `∀_j` of the universal variable `x_j`. -/
noncomputable def forallPlayer (j : Fin Φ.n) (hj : Φ.univ j = true) : Φ.Player :=
  ⟨3 + Φ.univRank j, by have := Φ.univRank_lt j hj; omega⟩

/-- The action of a literal value: `0` for `x̄_i` (`false`), `1` for `x_i` (`true`). -/
def litAct (b : Bool) : ℕ := if b then 1 else 0

/-- The nodes of `G_Φ`: the chance root; the first node (player `η`) of each gadget; the second
node of each gadget after `η` played the literal value `b`; the leaf reached by action `a`
there. -/
abbrev Node : Type :=
  Unit ⊕ (Φ.Gad ⊕ ((Φ.Gad × Bool) ⊕ (Σ g : Φ.Gad, Bool × Fin (Φ.secActs g.1))))

/-- The payoff vector of the leaf of gadget `g` after `η` played `b` and the second player
played `a` (p. 28–29): `0` (all `0`, objective `0`), `1` (all `0`, objective `1`),
`∀_j^±` (`∀_j` gets `±1`, objective `0`). Coordinate `2` is the objective player. -/
noncomputable def leafPay (g : Φ.Gad) (b : Bool) (a : ℕ) : Φ.Player → ℚ :=
  match g with
  | ⟨Gadget.compat i, _⟩ => fun p =>
      if p.val = 2 then
        (if h : a < Φ.m then (if (i, !b) ∈ Φ.term ⟨a, h⟩ then 0 else 1) else 0)
      else 0
  | ⟨Gadget.know _ _, _⟩ => fun p =>
      if p.val = 2 then (if a = litAct b then 1 else 0) else 0
  | ⟨Gadget.doubt j, hv⟩ => fun p =>
      if a = 2 then (if p.val = 2 then 1 else 0)
      else if p = Φ.forallPlayer j hv then (if a = litAct b then 1 else -1)
      else 0

/-- The owner and information set of the second node of a gadget: `f` at `C` (index `0`) in
`C_i`; `∀_j` at `_jK_i` (index `i`) in `_jK_i`; `∀_j` at `D_j` (index `j`) in `D_j`. -/
noncomputable def secKind (g : Φ.Gad) : NodeKind (Φ.numUniv + 3) :=
  match g with
  | ⟨Gadget.compat _, _⟩ => NodeKind.player 1 0
  | ⟨Gadget.know j i, hv⟩ => NodeKind.player (Φ.forallPlayer j hv.1) i.val
  | ⟨Gadget.doubt j, hv⟩ => NodeKind.player (Φ.forallPlayer j hv) j.val

/-- The action counts of the information sets of each player of `G_Φ`: `η` has `n` sets with 2
actions, `f` one set with `m` actions, the objective player none, `∀_j` has `j` Knowledge sets
with 2 actions and the Doubt set `D_j` with 3. -/
noncomputable def gameActs (p : Φ.Player) : List ℕ :=
  if p.val = 0 then List.replicate Φ.n 2
  else if p.val = 1 then [Φ.m]
  else if h : ∃ j : Fin Φ.n, ∃ hj : Φ.univ j = true, Φ.forallPlayer j hj = p then
    List.replicate (Classical.choose h).val 2 ++ [3]
  else []

/-- **The game `G_Φ`** (Appendix C.1, pp. 27–29), with the objective player of footnote 3. -/
noncomputable def game : EFG Φ.Node where
  n := Φ.numUniv + 3
  acts := Φ.gameActs
  kind := fun v =>
    match v with
    | Sum.inl _ => NodeKind.chance
    | Sum.inr (Sum.inl g) => NodeKind.player 0 (Φ.gadVar g.1).val
    | Sum.inr (Sum.inr (Sum.inl (g, _))) => Φ.secKind g
    | Sum.inr (Sum.inr (Sum.inr ⟨g, (b, a)⟩)) => NodeKind.leaf (Φ.leafPay g b a.val)
  inEdge := fun v =>
    match v with
    | Sum.inl _ => none
    | Sum.inr (Sum.inl _) =>
        some (Sum.inl (), Sum.inl (1 / (Fintype.card Φ.Gad : ℚ)))
    | Sum.inr (Sum.inr (Sum.inl (g, b))) => some (Sum.inr (Sum.inl g), Sum.inr (litAct b))
    | Sum.inr (Sum.inr (Sum.inr ⟨g, (b, a)⟩)) =>
        some (Sum.inr (Sum.inr (Sum.inl (g, b))), Sum.inr a.val)

/-- The objective of `G_Φ`: the payoff of the objective player (footnote 3, p. 10). -/
def objΦ : Fin (Φ.numUniv + 3) → ℚ := fun p => if p.val = 2 then 1 else 0

/-- A pair `(θ, t_k)` is **valid** if `θ ⊨ t_k` (p. 29). -/
def ValidPair (p : (Fin Φ.n → Bool) × Fin Φ.m) : Prop := Φ.Sat p.1 p.2

/-- `σ` is **the good strategy profile `σ^p`** of the pair `p = (θ, t_k)` (p. 29):
`σ^p(A_i) = ℓ_i` for player `η`, `σ^p(C) = t_k` for player `f`, and for every universal `x_j`,
`σ^p(_jK_i) = ℓ_i` for `i < j` and `σ^p(D_j) = ✓` for player `∀_j`. -/
def IsGoodProfile (p : (Fin Φ.n → Bool) × Fin Φ.m) (σ : Φ.game.Prof) : Prop :=
  (∀ i : Fin Φ.n, Φ.game.stratAct (σ (0 : Φ.Player)) i.val = some (litAct (p.1 i))) ∧
  Φ.game.stratAct (σ (1 : Φ.Player)) 0 = some p.2.val ∧
  ∀ (j : Fin Φ.n) (hj : Φ.univ j = true),
    (∀ i : Fin Φ.n, i < j →
      Φ.game.stratAct (σ (Φ.forallPlayer j hj)) i.val = some (litAct (p.1 i))) ∧
    Φ.game.stratAct (σ (Φ.forallPlayer j hj)) j.val = some 2

end DNFQBF

end OptCorrEqEFG


