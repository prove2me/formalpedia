-- Prove2me | Definitions.hex_a2.hex_8f.Def_NS_Bool3CNF
-- name    : NS_Bool3CNF
-- status  : Definition
-- author  : @LG
-- created : 2026-12-10T13:44:35.566737+00:00
-- url     : https://prove2.me/theorems/a28f6963-e53b-5df1-8787-27d39ff3a925
-- title:
--   Nielsen–Semita: Bool3CNF
-- statement:
--   Concrete Boolean 3-CNF formulas and their binary encoding. A language is a set of finite Boolean lists; a polynomial bound has the form $c\,n^k+c$. Literals, 3-clauses and formulas are evaluated under assignments $\alpha:\mathbb{N}\to\mathrm{Bool}$; $\mathrm{IsSatisfiable}$ asserts a satisfying assignment. The prefix-free unary-delimited encoding maps formulas to $\{0,1\}^*$, and $\mathrm{SAT3Language}$ is the set of encodings of satisfiable 3-CNF formulas.
-- source:
--   https://github.com/startigerjln/P-vs-NP-where-P-NP---Nielsen-with-work-from-Semita/blob/33798d46bd75d122a22790d7064f261ae3044382/NielsenSemita_P_eq_NP.lean#L98-L161

import Mathlib

namespace NielsenSemitaLogic
abbrev Language := Set (List Bool)

def IsPolyBound (f : ℕ → ℕ) : Prop :=
  ∃ c k : ℕ, ∀ n : ℕ, f n ≤ c * n ^ k + c

structure Literal where
  var : ℕ
  pos : Bool
  deriving DecidableEq

structure Clause3 where
  l1 : Literal
  l2 : Literal
  l3 : Literal
  deriving DecidableEq

abbrev Formula3CNF := List Clause3

def evalLiteral (α : ℕ → Bool) (l : Literal) : Bool :=
  if l.pos then α l.var else !(α l.var)

def evalClause3 (α : ℕ → Bool) (c : Clause3) : Bool :=
  evalLiteral α c.l1 || evalLiteral α c.l2 || evalLiteral α c.l3

def evalFormula3CNF (α : ℕ → Bool) : Formula3CNF → Bool
  | [] => true
  | c :: cs => evalClause3 α c && evalFormula3CNF α cs

def IsSatisfiable (φ : Formula3CNF) : Prop :=
  ∃ α : ℕ → Bool, evalFormula3CNF α φ = true

def encodeNat (n : ℕ) : List Bool :=
  List.replicate n true ++ [false]

def encodeLiteral (l : Literal) : List Bool :=
  l.pos :: encodeNat l.var

def encodeClause3 (c : Clause3) : List Bool :=
  encodeLiteral c.l1 ++ encodeLiteral c.l2 ++ encodeLiteral c.l3

def encode3CNF : Formula3CNF → List Bool
  | [] => []
  | c :: cs => encodeClause3 c ++ encode3CNF cs

def SAT3Language : Language :=
  {w | ∃ φ : Formula3CNF, encode3CNF φ = w ∧ IsSatisfiable φ}

def trivialSatFormula : Formula3CNF :=
  [⟨⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩⟩]

end NielsenSemitaLogic


