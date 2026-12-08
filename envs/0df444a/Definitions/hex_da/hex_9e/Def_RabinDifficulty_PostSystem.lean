-- Prove2me | Definitions.hex_da.hex_9e.Def_RabinDifficulty_PostSystem
-- name    : RabinDifficulty_PostSystem
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:26.923913+00:00
-- url     : https://prove2.me/theorems/da9efc6b-dc00-5bb3-93ab-8cc1061aa366
-- title:
--   Post systems, production rules, proofs, theorems $\vdash_L$ and numerals $\bar n$
-- statement:
--   A **Post system** $L$ consists of a finite alphabet $a_1,\dots,a_n$, a finite set of words $A_1,\dots,A_m$ on it (the axioms) and a finite set of production rules: premises $\sigma_{i1}P_{i1}\sigma_{i2}\cdots P_{ik_i}\sigma_{i(k_i+1)}$ ($i=1,\dots,r$) produce $\tau_1P_1\tau_2\cdots\tau_sP_s\tau_{s+1}$, the $\sigma_{ij},\tau_i$ fixed words, the $P_{ij}$ variable words, $P_1,\dots,P_s$ among the $P_{ij}$ (Introduction, p. 3). A **proof** of $L$ is a nonempty finite sequence of words each of which is an axiom or is produced by a rule from words occurring earlier; it proves its last word, and $\vdash_L\sigma$ means $\sigma$ has a proof. Every system contains the stroke $|$ and the equality sign $=$; the **numeral** $\bar n$ is the word of $n+1$ strokes (pp. 6-7), and $\omega\bar n=\bar k$ is the word $\omega$, then $\bar n$, then $=$, then $\bar k$.
--
--   **Formalization Note** Symbols are natural numbers, $|=0$ and $= \,=1$; words are `List ℕ`. A pattern is its first fixed word and the list of (variable, following fixed word) pairs; variables are natural numbers. A `PostSystem` is a presentation: extra symbols, axioms, rules (all lists, hence `Primcodable`); its alphabet is $|$, $=$ and the extra symbols. A rule applies with one assignment of words on the alphabet (the empty word allowed) to all its variables; each instantiated premise must occur earlier in the proof. An axiom off the alphabet, and a rule with a fixed word off the alphabet or a conclusion variable occurring in no premise, are never used (such a presentation denotes the Post system without them). Repetitions in proofs are allowed. The printed last index $\sigma_{ik_i}$ of a premise is read $\sigma_{i(k_i+1)}$.
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Introduction p. 3 (PDF 6) and §1 pp. 6-7 (PDF 9-10)

import Mathlib

/-!
# Post systems, proofs, theorems, numerals (Introduction p. 3 and §1 pp. 6-7)

Rabin, *Degree of difficulty of computing a function and a partial ordering of recursive sets*,
Hebrew Univ. Tech. Rep. No. 2 (1960), Introduction, p. 3 (PDF 6), and the standing convention of
§1, pp. 6-7 (PDF 9-10):

"A Post system L consists of a finite set of symbols a_1,...,a_n, called the alphabet of L; a
finite set of words A_1,...,A_m on this alphabet, called the axioms of L; and a finite set of
production rules of the form σ_11 P_11 σ_12 P_12 ... P_1k_1 σ_1k_1, ..., σ_r1 P_r1 σ_r2 P_r2 ...
P_rk_r σ_rk_r produces τ_1 P_1 τ_2 P_2 ... τ_s P_s τ_s+1, where the σ_ij and τ_i are fixed words,
the P_ij are variable words and P_1,...,P_s are a subset of the words P_ij. The notions of a
proof of L and theorem of L are now defined in the usual way."

"we shall henceforth assume that all Post systems under consideration contain the stroke | and
equality sign = in their alphabet. The word ||...| consisting of n+1 strokes will be referred
to as the numeral n and denoted by n̄."

Conventions (encoding of the syntax).
* Symbols are natural numbers; the stroke `|` is `0` and the equality sign `=` is `1`. A word is
  a `List ℕ`.
* A pattern `σ_1 P_1 σ_2 … P_k σ_(k+1)` is its first fixed word `head = σ_1` and the list `tail`
  of pairs `(P_j, σ_(j+1))`; variables are named by natural numbers, so the same variable may
  occur several times (in one premise, in several premises and in the conclusion). The printed
  last index `σ_ik_i` is read `σ_i(k_i+1)`.
* A system lists its extra symbols, its axioms and its rules. Its alphabet is
  `| :: = :: symbols`, so every system contains `|` and `=` (the standing convention).
* A rule is applied with ONE assignment `a` of words on the alphabet to the variables (the same
  variable receives the same word everywhere); variables may take the empty word. The premises,
  instantiated by `a`, must all occur earlier in the proof (a word may serve several premises);
  the conclusion instantiated by `a` is produced.
* A presentation that is not a Post system in the sense of p. 3 — an axiom or a fixed word of a
  rule that is not on the alphabet, or a rule whose conclusion contains a variable that occurs in
  no premise — is read as the Post system obtained by deleting that axiom or rule: such an axiom
  is never used (`IsAxiom`) and such a rule never applies (`Rule.WellFormed`). Every Post system
  of p. 3 has a presentation, and every presentation denotes one.
* A proof is a nonempty finite sequence of words, each an axiom or produced by a rule from words
  occurring earlier; repetitions are allowed. It is a proof of its last word; `⊢_L σ` is
  `L.Provable σ`.
* `PostSystem`, `Rule`, `Pattern` carry the `Primcodable` instance of their underlying tuple of
  lists of natural numbers (Mathlib's list and product encodings); "m is primitive recursive"
  in Definition 1 refers to this encoding.
-/

namespace RabinDifficulty

/-- A word: a finite string of symbols, symbols being natural numbers. -/
abbrev Word := List ℕ

/-- The stroke `|`, symbol `0`. -/
def stroke : ℕ := 0

/-- The equality sign `=`, symbol `1`. -/
def eqSign : ℕ := 1

/-- A pattern `σ_1 P_1 σ_2 P_2 … P_k σ_(k+1)`: the fixed word `σ_1` and the pairs
`(P_j, σ_(j+1))` of a variable (a natural number) and the fixed word that follows it. -/
structure Pattern where
  head : Word
  tail : List (ℕ × Word)

namespace Pattern

/-- `Pattern` as a pair, for its `Primcodable` instance. -/
def equivProd : Pattern ≃ Word × List (ℕ × Word) where
  toFun p := (p.head, p.tail)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Pattern := Primcodable.ofEquiv _ equivProd

/-- The variables occurring in the pattern. -/
def vars (p : Pattern) : List ℕ := p.tail.map Prod.fst

/-- The fixed words `σ_1, …, σ_(k+1)` of the pattern. -/
def fixedWords (p : Pattern) : List Word := p.head :: p.tail.map Prod.snd

/-- The word obtained by substituting the word `a P` for every variable `P`. -/
def inst (p : Pattern) (a : ℕ → Word) : Word :=
  p.head ++ p.tail.flatMap fun x => a x.1 ++ x.2

end Pattern

/-- A production rule: premises `σ_i1 P_i1 … P_ik_i σ_i(k_i+1)` (`i = 1, …, r`, `r ≥ 0`) produce
the conclusion `τ_1 P_1 … τ_s P_s τ_(s+1)`. -/
structure Rule where
  premises : List Pattern
  conclusion : Pattern

namespace Rule

/-- `Rule` as a pair, for its `Primcodable` instance. -/
def equivProd : Rule ≃ List Pattern × Pattern where
  toFun r := (r.premises, r.conclusion)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Rule := Primcodable.ofEquiv _ equivProd

end Rule

/-- A presentation of a Post system: its symbols besides `|` and `=`, its axioms and its
production rules. -/
structure PostSystem where
  symbols : List ℕ
  axioms : List Word
  rules : List Rule

namespace PostSystem

/-- `PostSystem` as a triple, for its `Primcodable` instance. -/
def equivProd : PostSystem ≃ List ℕ × List Word × List Rule where
  toFun L := (L.symbols, L.axioms, L.rules)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable PostSystem := Primcodable.ofEquiv _ equivProd

/-- The alphabet of `L`: the stroke, the equality sign and the listed symbols. -/
def alphabet (L : PostSystem) : List ℕ := stroke :: eqSign :: L.symbols

/-- `w` is a word on the alphabet of `L`. -/
def OnAlphabet (L : PostSystem) (w : Word) : Prop := ∀ s ∈ w, s ∈ L.alphabet

/-- `w` is an axiom of `L` (an axiom word on the alphabet). -/
def IsAxiom (L : PostSystem) (w : Word) : Prop := w ∈ L.axioms ∧ L.OnAlphabet w

/-- A rule of the form of p. 3: every variable of the conclusion occurs in some premise, and all
fixed words are on the alphabet. -/
def RuleWellFormed (L : PostSystem) (r : Rule) : Prop :=
  (∀ v ∈ r.conclusion.vars, ∃ p ∈ r.premises, v ∈ p.vars) ∧
  (∀ p ∈ r.premises, ∀ w ∈ p.fixedWords, L.OnAlphabet w) ∧
  (∀ w ∈ r.conclusion.fixedWords, L.OnAlphabet w)

/-- `w` is produced by a rule of `L` from words of `prev`: for one assignment `a` of words on the
alphabet to the variables, every premise instantiated by `a` is in `prev` and the conclusion
instantiated by `a` is `w`. -/
def ImmediateConsequence (L : PostSystem) (prev : List Word) (w : Word) : Prop :=
  ∃ r ∈ L.rules, L.RuleWellFormed r ∧
    ∃ a : ℕ → Word, (∀ v, L.OnAlphabet (a v)) ∧
      (∀ p ∈ r.premises, p.inst a ∈ prev) ∧ r.conclusion.inst a = w

/-- `P` is a proof of `L`: a nonempty finite sequence of words, each of which is an axiom of `L`
or is produced by a rule of `L` from words occurring earlier in the sequence. -/
def IsProof (L : PostSystem) (P : List Word) : Prop :=
  P ≠ [] ∧ ∀ (i : ℕ) (hi : i < P.length),
    L.IsAxiom (P[i]'hi) ∨ L.ImmediateConsequence (P.take i) (P[i]'hi)

/-- `P` is a proof of the word `σ` in `L`: a proof whose last word is `σ`. -/
def ProofOf (L : PostSystem) (P : List Word) (σ : Word) : Prop :=
  L.IsProof P ∧ P.getLast? = some σ

/-- `⊢_L σ`: `σ` is a theorem of `L`. -/
def Provable (L : PostSystem) (σ : Word) : Prop := ∃ P, L.ProofOf P σ

end PostSystem

/-- The numeral `n̄`: the word of `n + 1` strokes. -/
def numeral (n : ℕ) : Word := List.replicate (n + 1) stroke

/-- The formula `ω n̄ = k̄`. -/
def formula (ω : Word) (n k : ℕ) : Word := ω ++ numeral n ++ [eqSign] ++ numeral k

end RabinDifficulty


