-- Prove2me | Definitions.hex_64.hex_9b.Def_LinearSAT_Tseitin
-- name    : LinearSAT_Tseitin
-- status  : Definition
-- author  : @kaoru123XD
-- created : 2026-12-19T01:03:12.352287+00:00
-- url     : https://prove2.me/theorems/649b83fa-67ad-5d4b-a321-065f6f64a030
-- title:
--   Gate constraints for a Tseitin translation with explicit names
-- statement:
--   A literal $(i,b)$ asks that variable $i$ have value $b$. A clause is a finite set of literals, and a CNF is a finite set of clauses. An assignment satisfies a CNF if every clause contains a true literal. An empty conjunction is true and an empty clause is false.
--
--   For a tree $f$, let $s(f)$ count its nodes, including repeated subtrees. Give original variable $i$ name $2i$ and node $k$ in preorder the name $G(k)=2k+1$, starting at zero. A variable leaf enforces equality to its renamed variable by two implications. A constant fixes its gate by a unit clause. The gates for negation, conjunction and disjunction are constrained to equal their operations by two, three and three clauses respectively. In each binary subtree the right root follows all nodes of the left subtree.
--
--   $$
--   \mathrm{tseitin}(f)=\mathrm{constraints}(f,0)\cup\{\{(1,1)\}\}.
--   $$
--
--   The final unit clause forces the root to be true. Even and odd indices separate input variables from auxiliaries, including for very large input names. The construction measures clauses before any serialization.
-- source:
--   J. Avigad, M. J. H. Heule and W. Nawrocki, Logic and Mechanized Reasoning, CMU course notes, ch. 6. https://avigad.github.io/lamr/decision_procedures_for_propositional_logic.html#the-tseitin-transformation (§6.1). This version names every tree node and fixes a concrete clause bound.

import Definitions.hex_c3.hex_49.Def_LinearSAT_Core

namespace LinearSAT
open AtlasA.RAM

abbrev Literal := Nat × Bool
abbrev Clause := Finset Literal
abbrev CNF := Finset Clause

def Holds (v : Nat → Bool) (D : CNF) : Prop :=
  ∀ c ∈ D, ∃ l ∈ c, v l.1 = l.2

def nodes : BF → Nat
  | .var _ | .const _ => 1
  | .neg f => 1 + nodes f
  | .both f g | .either f g => 1 + nodes f + nodes g

def gate (k : Nat) : Nat := 2 * k + 1

def copyClauses (z a : Nat) : CNF :=
  {{(z, false), (a, true)}, {(z, true), (a, false)}}

def notClauses (z a : Nat) : CNF :=
  {{(z, false), (a, false)}, {(z, true), (a, true)}}

def andClauses (z a b : Nat) : CNF :=
  {{(z, false), (a, true)}, {(z, false), (b, true)},
   {(z, true), (a, false), (b, false)}}

def orClauses (z a b : Nat) : CNF :=
  {{(z, true), (a, false)}, {(z, true), (b, false)},
   {(z, false), (a, true), (b, true)}}

def constraints : BF → Nat → CNF
  | .var i, k => copyClauses (gate k) (2 * i)
  | .const b, k => {{(gate k, b)}}
  | .neg f, k => notClauses (gate k) (gate (k + 1)) ∪ constraints f (k + 1)
  | .both f g, k =>
    let r := k + 1 + nodes f
    andClauses (gate k) (gate (k + 1)) (gate r) ∪
      (constraints f (k + 1) ∪ constraints g r)
  | .either f g, k =>
    let r := k + 1 + nodes f
    orClauses (gate k) (gate (k + 1)) (gate r) ∪
      (constraints f (k + 1) ∪ constraints g r)

def tseitin (f : BF) : CNF :=
  insert {(gate 0, true)} (constraints f 0)

end LinearSAT


