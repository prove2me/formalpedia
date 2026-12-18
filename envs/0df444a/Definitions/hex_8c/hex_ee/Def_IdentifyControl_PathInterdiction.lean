-- Prove2me | Definitions.hex_8c.hex_ee.Def_IdentifyControl_PathInterdiction
-- name    : IdentifyControl_PathInterdiction
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T20:59:09.467166+00:00
-- url     : https://prove2.me/theorems/8cee7342-5bbd-5572-a337-8f332f3f7a01
-- title:
--   Forbidden Pairs Path Interdiction instance of Theorem C.1
-- statement:
--   The **Forbidden Pairs $s$-$t$ Path Interdiction instance** built from a formula in the proof of Theorem C.1, together with the preprocessing of the formula used to obtain the restricted form of the theorem.
--
--   Let $\psi = C_1 \vee \dots \vee C_\ell$ be a DNF formula over $x_1, \dots, x_n$ and $y_1, \dots, y_m$, each term $C_j$ being a set of literals. The digraph $D$ has
--
--   1. the nodes $s$, $t$, the junctions $u_1, \dots, u_n$, $v_1, \dots, v_m$, $w_1, \dots, w_\ell$ (with $u_{n+1} = v_1$, $v_{m+1} = w_1$, $w_{\ell+1} = t$), the nodes $u_{i,\mathrm{true}}, u'_{i,\mathrm{true}}, u_{i,\mathrm{false}}, u'_{i,\mathrm{false}}$ for $i \le n$, the nodes $v_{i,\mathrm{true}}, v_{i,\mathrm{false}}$ for $i \le m$, and a node $w_{j,z}$ for every literal $z \in C_j$;
--   2. the arc $(s, u_1)$; for each $i \le n$ the arcs
--   $$
--   (u_i,u_{i,b}),\ (u_{i,b},u'_{i,b}),\ (u'_{i,b},u_{i+1})\ \ (b \in \{\mathrm{true},\mathrm{false}\}),\quad (s,u_{i,\mathrm{true}}),\ (u'_{i,\mathrm{true}},u_{i,\mathrm{false}}),\ (u'_{i,\mathrm{false}},t);
--   $$
--   for each $i \le m$ the arcs $(v_i, v_{i,b})$ and $(v_{i,b}, v_{i+1})$; and for each literal $z \in C_j$ the arcs $(w_j, w_{j,z})$ and $(w_{j,z}, w_{j+1})$.
--
--   The forbidden pairs are $\{(s,u_1),(u'_{i,\mathrm{false}},t)\}$, $\{(s,u_{i,\mathrm{true}}),(u'_{i,\mathrm{true}},u_{i+1})\}$ and $\{(s,u_{i,\mathrm{true}}),(u'_{i,\mathrm{false}},u_{i+1})\}$ for every $i$. In addition, for every literal $z \in C_j$ the arc $(w_j, w_{j,z})$ is paired with $(u_i,u_{i,\mathrm{true}})$, $(u_i,u_{i,\mathrm{false}})$, $(v_i,v_{i,\mathrm{true}})$ or $(v_i,v_{i,\mathrm{false}})$, according as $z = x_i$, $\neg x_i$, $y_i$ or $\neg y_i$.
--
--   The **preprocessing** replaces a formula $\varphi$ by
--   $$
--   \psi = (\varphi \wedge \neg y_a \wedge \neg y_b) \vee (x_a \wedge y_a) \vee (x_b \wedge y_b),
--   $$
--   with two new $x$-variables $x_a, x_b$ and two new $y$-variables $y_a, y_b$. Then $\exists x \forall y\, \psi$ holds iff $\exists x \forall y\, \varphi$ holds. Moreover, every arc of the instance built from $\psi$ lies on a path avoiding all forbidden pairs, as the restricted form of Theorem C.1 requires; for a tautology $\varphi$ the instance built from $\varphi$ itself has arcs on no such path.
--
--   **Formalization Note** Nodes and arcs are the inductive types `N1` and `A1`, indexed by $n$, $m$, $\ell$ and the term lengths. Junction number $k$ is `jn k`, the $x$-gadget arcs are `xa i a` with `a : XA`, the $y$-gadget arcs are `ya i a` with `a : YA`, and the literal arcs are `wl j p b`. The pairs are the list `L1 ψ`, the digraph is `Dψ ψ`, and `pre φ` is the preprocessed formula.
-- source:
--   Klimm and Matuschke, When to Identify Is to Control, arXiv:2602.16311v1, Appendix C, proof of Theorem C.1, pp. 21-22 (PDF 22-23); the preprocessing is added to obtain the restriction 'for every e in E there is P in P_F with e in P'

import Mathlib
import Definitions.hex_8e.hex_ed.Def_IdentifyControl_Digraph
import Definitions.hex_9a.hex_38.Def_BudgetCoreExchange_QSAT2

set_option autoImplicit false

/-!
# The Forbidden Pairs Path Interdiction instance of Theorem C.1

Klimm and Matuschke, *When to Identify Is to Control*, arXiv:2602.16311v1, Appendix C, proof of
Theorem C.1, pp. 21–22 (PDF 22–23). From a DNF formula `ψ = C₁ ∨ ⋯ ∨ C_ℓ` over `x₁, …, xₙ`,
`y₁, …, y_m` the digraph `D` has the nodes `s, t`, the junctions `u₁, …, uₙ, v₁, …, v_m, w₁, …, w_ℓ`
(with `u_{n+1} = v₁`, `v_{m+1} = w₁`, `w_{ℓ+1} = t`), the nodes `u_{i,true}, u'_{i,true},
u_{i,false}, u'_{i,false}` of the `x`-gadgets, `v_{i,true}, v_{i,false}` of the `y`-gadgets and
`w_{j,z}` for every literal `z` of `C_j`. Junction number `k` is `u_{k+1}` for `k < n`,
`v_{k-n+1}` for `n ≤ k < n + m`, `w_{k-n-m+1}` for `n + m ≤ k < n + m + ℓ`, and `t` for
`k = n + m + ℓ`.
-/

namespace IdentifyControl

namespace PathInterdiction

open BudgetCoreExchange

/-- The nine arcs of the `x`-gadget of `xᵢ`: `(uᵢ, u_{i,T})`, `(u_{i,T}, u'_{i,T})`,
`(u'_{i,T}, u_{i+1})`, `(uᵢ, u_{i,F})`, `(u_{i,F}, u'_{i,F})`, `(u'_{i,F}, u_{i+1})`,
`(s, u_{i,T})`, `(u'_{i,T}, u_{i,F})`, `(u'_{i,F}, t)`. -/
inductive XA | inT | midT | outT | inF | midF | outF | sT | crossTF | outFt
  deriving DecidableEq

instance : Fintype XA :=
  ⟨{.inT, .midT, .outT, .inF, .midF, .outF, .sT, .crossTF, .outFt}, by intro x; cases x <;> simp⟩

/-- The four arcs of the `y`-gadget of `yᵢ`: `(vᵢ, v_{i,T})`, `(v_{i,T}, v_{i+1})`,
`(vᵢ, v_{i,F})`, `(v_{i,F}, v_{i+1})`. -/
inductive YA | inT | outT | inF | outF
  deriving DecidableEq

instance : Fintype YA := ⟨{.inT, .outT, .inF, .outF}, by intro x; cases x <;> simp⟩

/-- The nodes: `s`, `t`, the junctions `J k`, the `x`-gadget nodes `X i q` (`q = 0, 1, 2, 3` for
`u_{i,T}, u'_{i,T}, u_{i,F}, u'_{i,F}`), the `y`-gadget nodes `Y i b` (`v_{i,b}`) and the literal
nodes `W j p` (`w_{j,z}` for the `p`-th literal `z` of `C_j`). -/
inductive N1 (n m ℓ : ℕ) (len : Fin ℓ → ℕ)
  | s | t
  | J (k : Fin (n + m + ℓ))
  | X (i : Fin n) (q : Fin 4)
  | Y (i : Fin m) (b : Bool)
  | W (j : Fin ℓ) (p : Fin (len j))
  deriving DecidableEq, Fintype

/-- The arcs: `(s, u₁)`, the `x`-gadget arcs `xa i a`, the `y`-gadget arcs `ya i a`, and for the
`p`-th literal `z` of `C_j` the arcs `(w_j, w_{j,z})` (`wl j p false`) and `(w_{j,z}, w_{j+1})`
(`wl j p true`). -/
inductive A1 (n m ℓ : ℕ) (len : Fin ℓ → ℕ)
  | su1
  | xa (i : Fin n) (a : XA)
  | ya (i : Fin m) (a : YA)
  | wl (j : Fin ℓ) (p : Fin (len j)) (out : Bool)
  deriving DecidableEq, Fintype

variable {n m ℓ : ℕ} {len : Fin ℓ → ℕ}

/-- Junction number `k`; junction `n + m + ℓ` is `t`. -/
def jn (k : ℕ) : N1 n m ℓ len := if h : k < n + m + ℓ then .J ⟨k, h⟩ else .t

/-- Tail of an arc. -/
def tl1 : A1 n m ℓ len → N1 n m ℓ len
  | .su1 => .s
  | .xa i a => match a with
    | .inT => jn i | .midT => .X i 0 | .outT => .X i 1
    | .inF => jn i | .midF => .X i 2 | .outF => .X i 3
    | .sT => .s | .crossTF => .X i 1 | .outFt => .X i 3
  | .ya i a => match a with
    | .inT => jn (n + i) | .outT => .Y i true | .inF => jn (n + i) | .outF => .Y i false
  | .wl j p out => if out then .W j p else jn (n + m + j)

/-- Head of an arc. -/
def hd1 : A1 n m ℓ len → N1 n m ℓ len
  | .su1 => jn 0
  | .xa i a => match a with
    | .inT => .X i 0 | .midT => .X i 1 | .outT => jn (i + 1)
    | .inF => .X i 2 | .midF => .X i 3 | .outF => jn (i + 1)
    | .sT => .X i 0 | .crossTF => .X i 2 | .outFt => .t
  | .ya i a => match a with
    | .inT => .Y i true | .outT => jn (n + i + 1) | .inF => .Y i false | .outF => jn (n + i + 1)
  | .wl j p out => if out then jn (n + m + j + 1) else .W j p

/-- The digraph `D` of the reduction. -/
def D1 (n m ℓ : ℕ) (len : Fin ℓ → ℕ) : Digraph (N1 n m ℓ len) (A1 n m ℓ len) := ⟨tl1, hd1⟩

/-- The term lengths of a DNF formula. -/
def lens (ψ : DNF) : Fin ψ.terms.length → ℕ := fun j => (ψ.terms.get j).length

/-- Node type, arc type and digraph of the instance built from `ψ`. -/
abbrev NV (ψ : DNF) := N1 ψ.n ψ.m ψ.terms.length (lens ψ)
abbrev AE (ψ : DNF) := A1 ψ.n ψ.m ψ.terms.length (lens ψ)
abbrev Dψ (ψ : DNF) : Digraph (NV ψ) (AE ψ) := D1 ψ.n ψ.m ψ.terms.length (lens ψ)

/-- The literal `z` at position `p` of the term `C_j`. -/
def litAt (ψ : DNF) (j : Fin ψ.terms.length) (p : Fin (lens ψ j)) : Lit ψ.n ψ.m :=
  (ψ.terms.get j).get p

/-- The first arc of the forbidden pair attached to a literal: `(uᵢ, u_{i,T})` for `xᵢ`,
`(uᵢ, u_{i,F})` for `¬xᵢ`, `(vᵢ, v_{i,T})` for `yᵢ`, `(vᵢ, v_{i,F})` for `¬yᵢ`. -/
def litArc {n m ℓ : ℕ} {len : Fin ℓ → ℕ} (z : Lit n m) : A1 n m ℓ len :=
  match z.1 with
  | .inl i => .xa i (if z.2 then .inT else .inF)
  | .inr i => .ya i (if z.2 then .inT else .inF)

/-- The forbidden pairs, as a list: `{(s, u₁), (u'_{i,F}, t)}`, `{(s, u_{i,T}), (u'_{i,T}, u_{i+1})}`,
`{(s, u_{i,T}), (u'_{i,F}, u_{i+1})}` for every `i`, and `{litArc z, (w_j, w_{j,z})}` for every
literal `z` of every term `C_j`. -/
def L1 (ψ : DNF) : List (AE ψ × AE ψ) :=
  (List.finRange ψ.n).flatMap (fun i =>
      [(.su1, .xa i .outFt), (.xa i .sT, .xa i .outT), (.xa i .sT, .xa i .outF)]) ++
    (List.finRange ψ.terms.length).flatMap (fun j =>
      (List.finRange (lens ψ j)).map (fun p => (litArc (litAt ψ j p), .wl j p false)))

/-- The preprocessed formula `ψ = (φ ∧ ¬y_a ∧ ¬y_b) ∨ (x_a ∧ y_a) ∨ (x_b ∧ y_b)` with two new
`x`-variables `x_a = x_{n+1}, x_b = x_{n+2}` and two new `y`-variables `y_a = y_{m+1},
y_b = y_{m+2}`; `∃x∀y ψ` holds iff `∃x∀y φ` holds, and every literal and every variable value is
falsifiable by an assignment falsifying `ψ`. -/
abbrev pre (φ : DNF) : DNF where
  n := φ.n + 2
  m := φ.m + 2
  terms :=
    φ.terms.map (fun t => t.map (fun z => (match z.1 with
        | .inl i => .inl (Fin.castAdd 2 i)
        | .inr i => .inr (Fin.castAdd 2 i), z.2)) ++
        [(.inr (Fin.natAdd φ.m 0), false), (.inr (Fin.natAdd φ.m 1), false)]) ++
      [[(.inl (Fin.natAdd φ.n 0), true), (.inr (Fin.natAdd φ.m 0), true)],
       [(.inl (Fin.natAdd φ.n 1), true), (.inr (Fin.natAdd φ.m 1), true)]]

end PathInterdiction

end IdentifyControl


