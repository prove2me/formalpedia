-- Prove2me | Definitions.hex_a8.hex_ea.Def_OptCorrEqEFG_SATGame
-- name    : OptCorrEqEFG_SATGame
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:57.848619+00:00
-- url     : https://prove2.me/theorems/a8ea9d29-7cc6-54a8-8604-d9f8177df4c2
-- title:
--   CNF formulas and the two-player game G_φ
-- statement:
--   Let $\varphi=c_1\wedge\dots\wedge c_m$ be a CNF formula over $x_1,\dots,x_n$ (p. 49). The game $G_\varphi$ has two players, the spoiler $S$ and the $\varphi$-player, and no chance node:
--
--   1. at the root $R$ the spoiler plays $\mathrm{end}$ (payoff $(-1,2)$) or $c_k$, leading to his node $C_k$;
--   2. at $C_k$ he plays a literal $\ell\in c_k$, leading to the $\varphi$-player's node $N_{\ell,k}$;
--   3. all $N_{\ell,k}$ with $\ell\in\{x,\bar x\}$ form the information set $I_x$, with actions $\top,\bot$; the leaf pays $(-1,2)$ if the action satisfies $\ell$ and $(0,0)$ otherwise.
--
--   The objective is the social welfare $\omega(x)=x_1+x_2$; $\varphi$ is satisfiable if some assignment satisfies a literal of every clause.
--
--   **Formalization Note** Players $0=S$, $1=\varphi$-player. Clauses are finite sets of literals (3-SAT: at most three). The $\varphi$-player has an information set $I_x$ for every variable, as on p. 49.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Section 5, pp. 16–17; Appendix G, p. 49

import Mathlib
import Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game

set_option autoImplicit false

namespace OptCorrEqEFG

open Classical

/-!
# CNF formulas and the two-player game `G_φ` of Appendix G

Cheval, Horn, Paul and Shirmohammadi, *On the Complexity of the Optimal Correlated Equilibria in
Extensive-Form Games*, arXiv:2507.11509v2, Section 5 (pp. 16–17) and Appendix G (p. 49).

The game has two players, the spoiler `S` (player 1 of the paper) and the `φ`-player (player 2),
and no chance node. At the root `R` the spoiler plays `end` (payoff `(−1, 2)`) or a clause `c_k`,
leading to his node `C_k`, where he picks a literal `ℓ ∈ c_k`, leading to the node `N_{ℓ,k}` of
the `φ`-player. The nodes `N_{ℓ,k}` of all literals of the variable `x` form the information set
`I_x` of the `φ`-player, with actions `⊤`, `⊥`; the leaf after `N_{ℓ,k}` pays `(−1, 2)` if the
action satisfies `ℓ` and `(0, 0)` otherwise. The objective is the social welfare.

**Formalization Note.**
* The players are `0 = S` and `1 = φ`-player (the paper's players 1 and 2).
* Variables are `Fin n`; a literal is `(x, b)` with `(x, true) = x` and `(x, false) = x̄`; a clause
  is a finite set of literals, so `A(C_k) = {ℓ | ℓ ∈ c_k}` exactly (p. 49). The construction and
  Lemmas 17–18 and Corollary 19 are stated for every CNF formula; a 3-SAT formula
  (`c_k = ℓ_{k,1} ∨ ℓ_{k,2} ∨ ℓ_{k,3}`) is the case of clauses with at most three literals.
* Information sets: `S` has `R` = index `0` (actions `0 = end`, `k + 1 = c_k`) and `C_k` = index
  `k + 1` (action `e` = the `e`-th literal of `c_k` in the enumeration `Finset.equivFin`); the
  `φ`-player has `I_x` = index `x` (actions `0 = ⊥`, `1 = ⊤`), one for every variable as on p. 49
  ("`∀ x ∈ X, A(I_x) = {⊤, ⊥}`").
-/

/-- A CNF formula over the variables `Fin n` with clauses `c_0, …, c_{m−1}`. -/
structure CNF where
  /-- the number of variables -/
  n : ℕ
  /-- the number of clauses -/
  m : ℕ
  /-- the literals of each clause -/
  clause : Fin m → Finset (Fin n × Bool)

namespace CNF

variable (φ : CNF)

/-- `φ` is satisfiable: some assignment satisfies a literal of every clause. -/
def Satisfiable : Prop := ∃ θ : Fin φ.n → Bool, ∀ k, ∃ l ∈ φ.clause k, θ l.1 = l.2

/-- The nodes of `G_φ`: the root `R`; the leaf after `end`; the spoiler's nodes `C_k`; the
`φ`-player's nodes `N_{ℓ,k}`; the leaf after `N_{ℓ,k}` and the action `⊤` (`true`) or `⊥`. -/
abbrev Node : Type :=
  Unit ⊕ (Unit ⊕ (Fin φ.m ⊕ ((Σ k : Fin φ.m, {l // l ∈ φ.clause k}) ⊕
    (Σ k : Fin φ.m, {l // l ∈ φ.clause k} × Bool))))

/-- The payoff `(−1, 2)`: `−1` for the spoiler, `2` for the `φ`-player. -/
def winPay : Fin 2 → ℚ := ![-1, 2]

/-- The payoff `(0, 0)`. -/
def zeroPay : Fin 2 → ℚ := fun _ => 0

/-- The index of literal `l` among the actions of `C_k`. -/
noncomputable def litIndex (k : Fin φ.m) (l : {l // l ∈ φ.clause k}) : ℕ :=
  ((φ.clause k).equivFin l).val

/-- **The game `G_φ`** (Appendix G, p. 49). -/
noncomputable def game : EFG φ.Node where
  n := 2
  acts := fun p =>
    if p.val = 0 then (φ.m + 1) :: List.ofFn (fun k : Fin φ.m => (φ.clause k).card)
    else List.replicate φ.n 2
  kind := fun v =>
    match v with
    | Sum.inl _ => NodeKind.player 0 0
    | Sum.inr (Sum.inl _) => NodeKind.leaf winPay
    | Sum.inr (Sum.inr (Sum.inl k)) => NodeKind.player 0 (k.val + 1)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨_, l⟩))) => NodeKind.player 1 l.1.1.val
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨_, (l, b)⟩))) =>
        NodeKind.leaf (if b = l.1.2 then winPay else zeroPay)
  inEdge := fun v =>
    match v with
    | Sum.inl _ => none
    | Sum.inr (Sum.inl _) => some (Sum.inl (), Sum.inr 0)
    | Sum.inr (Sum.inr (Sum.inl k)) => some (Sum.inl (), Sum.inr (k.val + 1))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, l⟩))) =>
        some (Sum.inr (Sum.inr (Sum.inl k)), Sum.inr (φ.litIndex k l))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨k, (l, b)⟩))) =>
        some (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨k, l⟩))), Sum.inr (if b then 1 else 0))

/-- The social welfare objective `ω(x) = x_1 + x_2`. -/
def sw : Fin 2 → ℚ := fun _ => 1

end CNF

end OptCorrEqEFG


