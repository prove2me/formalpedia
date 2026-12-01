-- Prove2me | Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
-- name    : PNPMission_Instances
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-11-30T21:22:09.718385+00:00
-- url     : https://prove2.me/theorems/8c4c7931-d41a-5472-9b41-1bd7cf65d210
-- title:
--   CNF formulas and gadget instances $\Xi(\Phi)$ as bit strings
-- statement:
--   Variables are natural numbers and a literal is a pair $(v,s)$ whose value under an assignment $\sigma$ is $\sigma(v)\oplus s$. A **CNF formula** is a list of clauses, each a list of literals; it is satisfiable when some $\sigma$ makes at least one literal true in every clause. Formulas are written as bit strings by a prefix-free encoding: a natural number $n$ is written as the pairs $(1,d)$ for its binary digits $d$ (least significant first) followed by $0$; a literal is $1$, the number, and its sign; a clause is its literals followed by $0$; a formula is the concatenation of its clauses. `SatLang` is the set of bit strings that encode satisfiable CNF formulas.
--
--   For a MAX NAE-3SAT instance $\Phi$ with $m$ clauses and signs `sg` for the fresh literals, `xiList` is the list of the $4m$ clauses of $\Xi(\Phi)$ (the gadget construction of the paper), with the variable $v$ of $\Phi$ named $2v$ and the fresh variable $(i,j)$ named $2(3i+j)+1$, so that $\Xi(\Phi)$ is a list of three-literal clauses over $\mathbb N$. `instanceBits` writes such a list as a bit string, and `bitsToAssignment` reads the assignment of the variables $0,1,2,\dots$ from a bit string, with every variable beyond its length false.
-- source:
--   Encodings for the definitions and gadget sections of the paper — https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs

namespace PNPMission

open PNP.Gadget PNP.Semantics

/-- Self-delimiting binary encoding of a natural number `n`: each binary digit `d` of `n`
(least significant first) is written as `true, d`, followed by the terminator `false`. -/
def natBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).flatMap (fun d => [true, decide (d = 1)]) ++ [false]

/-- A literal `(v, s)` is written as `true`, the encoding of `v`, and the sign `s`. -/
def litBits (l : ℕ × Bool) : List Bool := [true] ++ natBits l.1 ++ [l.2]

/-- A clause (a list of literals) is written as its literals followed by `false`. -/
def clauseBits (c : List (ℕ × Bool)) : List Bool := c.flatMap litBits ++ [false]

/-- A formula (a list of clauses) is written as the concatenation of its clauses. -/
def formulaBits (φ : List (List (ℕ × Bool))) : List Bool := φ.flatMap clauseBits

/-- A list of three-literal clauses, written as a formula. -/
def instanceBits (xs : List (Clause ℕ)) : List Bool :=
  formulaBits (xs.map fun c => [c.1, c.2.1, c.2.2])

/-- A CNF formula, a list of clauses each a list of literals `(v, s)` whose value under `σ` is
`σ v ^^ s`, is satisfiable when some assignment makes a literal true in every clause. -/
def SatCNF (φ : List (List (ℕ × Bool))) : Prop :=
  ∃ σ : ℕ → Bool, ∀ c ∈ φ, ∃ l ∈ c, litVal σ l = true

/-- The language of bit strings that encode satisfiable CNF formulas. -/
def SatLang : Set (List Bool) := {x | ∃ φ, x = formulaBits φ ∧ SatCNF φ}

/-- Natural-number names for the variables of `Ξ(Φ)`: a variable `v` of `Φ` is named `2v`, the
fresh variable `(i, j)` is named `2(3i + j) + 1`. -/
def tgtVar {m : ℕ} : Target ℕ m → ℕ
  | Sum.inl v => 2 * v
  | Sum.inr p => 2 * (3 * p.1.val + p.2.val) + 1

/-- A clause of `Ξ(Φ)` with its variables renamed by `tgtVar`. -/
def renameClause {m : ℕ} (c : Clause (Target ℕ m)) : Clause ℕ :=
  ((tgtVar c.1.1, c.1.2), (tgtVar c.2.1.1, c.2.1.2), (tgtVar c.2.2.1, c.2.2.2))

/-- The list of the `4m` clauses of the instance `Ξ(Φ)` with fresh-literal signs `sg`, over
natural-number variables. -/
def xiList {m : ℕ} (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool) : List (Clause ℕ) :=
  ((List.finRange m).flatMap (xiBlock Φ sg)).map renameClause

/-- The assignment of the variables `0, 1, 2, …` read from a bit string; variables beyond its
length are `false`. -/
def bitsToAssignment (bs : List Bool) : ℕ → Bool := fun v => bs.getD v false

end PNPMission


