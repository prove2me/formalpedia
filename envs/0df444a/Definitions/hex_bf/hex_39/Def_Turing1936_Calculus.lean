-- Prove2me | Definitions.hex_bf.hex_39.Def_Turing1936_Calculus
-- name    : Turing1936_Calculus
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:51.145479+00:00
-- url     : https://prove2.me/theorems/bf399aab-2f2d-5dd6-a45a-11c4a237cf47
-- title:
--   The restricted functional calculus 𝔎: formulae, provability, a systematic notation and machines listing formulae
-- statement:
--   The restricted Hilbert functional calculus (Hilbert–Ackermann 1931, ch. 3; Turing §9 II fn. 7, §11): formulae built from atoms $p(x_1,\dots,x_n)$ (predicate variables of every arity, individual variables $x,x',x'',\dots$) with $-,\&,\vee,\to$ and the quantors $(x)$, $(\exists x)$; no equality, no function symbols.
--
--   **Provable** formulae: substitution instances of propositional tautologies, the axioms $(x)A\to A(y)$ and $A(y)\to(\exists x)A$ ($y$ free for $x$), closed under modus ponens and the rules: from $B\to A$ infer $B\to(x)A$, and from $A\to B$ infer $(\exists x)A\to B$ ($x$ not free in $B$).
--
--   A formula is written for a machine in Polish notation over the finite alphabet $x\ {}'\ P\ )\ -\ \&\ \vee\ \to\ \forall\ \exists$ (§9 II asks for a systematic notation with finitely many symbols). A machine **lists exactly** a class of formulae if the words it writes down (separated by `:`) are the notations of formulae of the class, and every formula of the class is eventually written.
--
--   **Formalization Note** The calculus proves the same formulae as Hilbert–Ackermann's (both are complete for first-order logic without equality); H–A's propositional axioms with the substitution rule are replaced by all tautology instances.
-- source:
--   Turing, Proc. London Math. Soc. (2) 42 (1937) 230–265 and (2) 43 (1937) 544–546; §9 II p. 252 fn. 7, §11 p. 259

import Mathlib
import Definitions.hex_96.hex_cd.Def_Turing1936_Machine

/-!
# The restricted functional calculus 𝔎 (Hilbert–Ackermann, *Grundzüge*, 1931, ch. 3)

Turing, Proc. London Math. Soc. (2) 42, §9 II (p. 252, footnote 7) and §11 (p. 259): "the
functional calculus" is the restricted Hilbert functional calculus 𝔎 (first order, no equality,
no function symbols), with individual variables `x, x′, x″, …`, predicate (functional) variables
of every arity, the connectives `−, &, ∨, →` and the quantors `(x)`, `(∃x)`.

* Individual variables are natural numbers. A predicate variable is a natural number `p`
  together with an arity; the atom `pred p [x₁, …, xₙ]` applies the `n`-ary predicate
  variable `p` to `x₁, …, xₙ` (so `(p, n)` and `(p, n')` with `n ≠ n'` are different variables).
* `Provable` is derivability in a Hilbert-style calculus with Hilbert–Ackermann's quantifier
  axioms (e), (f) and rules (γ) and modus ponens, whose propositional part is given by all
  substitution instances of tautologies, which replaces H–A's propositional axioms (a)–(d)
  together with the substitution rule (α) for formula variables: both calculi prove the same
  formulae.
* A formula is supplied to a machine in a fixed systematic notation with finitely many symbols
  (§9 II, p. 252): Polish notation over the letters `x ′ P ) - & ∨ → ∀ ∃`.
-/

namespace Turing1936

/-- Formulae of the restricted functional calculus. -/
inductive Formula
  | pred (p : ℕ) (args : List ℕ)
  | neg (A : Formula)
  | conj (A B : Formula)
  | disj (A B : Formula)
  | imp (A B : Formula)
  | all (x : ℕ) (A : Formula)
  | ex (x : ℕ) (A : Formula)
  deriving DecidableEq, Repr

namespace Formula

/-- `A ↔ B`, an abbreviation for `(A → B) & (B → A)`. -/
def iff (A B : Formula) : Formula := conj (imp A B) (imp B A)

/-- The individual variable `x` occurs free in `A`. -/
def FreeIn (x : ℕ) : Formula → Prop
  | pred _ args => x ∈ args
  | neg A => FreeIn x A
  | conj A B => FreeIn x A ∨ FreeIn x B
  | disj A B => FreeIn x A ∨ FreeIn x B
  | imp A B => FreeIn x A ∨ FreeIn x B
  | all y A => y ≠ x ∧ FreeIn x A
  | ex y A => y ≠ x ∧ FreeIn x A

/-- Replace the free occurrences of the individual variable `x` by `y`. -/
def substVar (x y : ℕ) : Formula → Formula
  | pred p args => pred p (args.map (fun z => if z = x then y else z))
  | neg A => neg (substVar x y A)
  | conj A B => conj (substVar x y A) (substVar x y B)
  | disj A B => disj (substVar x y A) (substVar x y B)
  | imp A B => imp (substVar x y A) (substVar x y B)
  | all z A => if z = x then all z A else all z (substVar x y A)
  | ex z A => if z = x then ex z A else ex z (substVar x y A)

/-- `y` is free for `x` in `A`: no free occurrence of `x` in `A` lies in the scope of a quantor
binding `y`. -/
def FreeFor (y x : ℕ) : Formula → Prop
  | pred _ _ => True
  | neg A => FreeFor y x A
  | conj A B => FreeFor y x A ∧ FreeFor y x B
  | disj A B => FreeFor y x A ∧ FreeFor y x B
  | imp A B => FreeFor y x A ∧ FreeFor y x B
  | all z A => ¬ FreeIn x (all z A) ∨ (z ≠ y ∧ FreeFor y x A)
  | ex z A => ¬ FreeIn x (ex z A) ∨ (z ≠ y ∧ FreeFor y x A)

/-- Truth value of `A` when its prime subformulae (atoms and quantified formulae) get the truth
values `v`. -/
def propEval (v : Formula → Bool) : Formula → Bool
  | neg A => !(propEval v A)
  | conj A B => propEval v A && propEval v B
  | disj A B => propEval v A || propEval v B
  | imp A B => !(propEval v A) || propEval v B
  | A => v A

/-- `A` is a substitution instance of a tautology of the propositional calculus. -/
def IsTautology (A : Formula) : Prop := ∀ v : Formula → Bool, propEval v A = true

/-- `A` contains no quantors. -/
def QuantifierFree : Formula → Prop
  | pred _ _ => True
  | neg A => QuantifierFree A
  | conj A B => QuantifierFree A ∧ QuantifierFree B
  | disj A B => QuantifierFree A ∧ QuantifierFree B
  | imp A B => QuantifierFree A ∧ QuantifierFree B
  | all _ _ => False
  | ex _ _ => False

end Formula

open Formula

/-- Provability in the restricted functional calculus 𝔎. -/
inductive Provable : Formula → Prop
  /-- propositional axioms: all instances of tautologies -/
  | taut {A : Formula} : IsTautology A → Provable A
  /-- H–A axiom (e): `(x)A → A(y)` -/
  | allElim {A : Formula} {x y : ℕ} : FreeFor y x A → Provable (imp (all x A) (substVar x y A))
  /-- H–A axiom (f): `A(y) → (∃x)A` -/
  | exIntro {A : Formula} {x y : ℕ} : FreeFor y x A → Provable (imp (substVar x y A) (ex x A))
  /-- rule (β): modus ponens -/
  | mp {A B : Formula} : Provable A → Provable (imp A B) → Provable B
  /-- rule (γ): from `B → A` infer `B → (x)A`, `x` not free in `B` -/
  | allIntro {A B : Formula} {x : ℕ} : ¬ FreeIn x B → Provable (imp B A) →
      Provable (imp B (all x A))
  /-- rule (γ): from `A → B` infer `(∃x)A → B`, `x` not free in `B` -/
  | exElim {A B : Formula} {x : ℕ} : ¬ FreeIn x B → Provable (imp A B) →
      Provable (imp (ex x A) B)

/-! ### Systematic notation with finitely many symbols (§9 II, p. 252) -/

/-- The individual variable `x` followed by `n` primes. -/
def varCode (n : ℕ) : List Letter := Letter.fx :: List.replicate n Letter.fprime

/-- The notation of a formula: Polish notation; an atom `p(x₁,…,xₙ)` is written
`P′…′ x′…′ … x′…′ )` (`p` primes after `P`). -/
def Formula.code : Formula → List Letter
  | pred p args => (Letter.fP :: List.replicate p Letter.fprime) ++ args.flatMap varCode ++
      [Letter.fclose]
  | neg A => Letter.fneg :: A.code
  | conj A B => Letter.fand :: (A.code ++ B.code)
  | disj A B => Letter.for_ :: (A.code ++ B.code)
  | imp A B => Letter.fimp :: (A.code ++ B.code)
  | all x A => Letter.fall :: (varCode x ++ A.code)
  | ex x A => Letter.fex :: (varCode x ++ A.code)

/-- The letters a listing machine writes as its output: the formula letters and the separator
`:` (the "symbols of the first kind" of a machine that writes down formulae). -/
def IsOutputLetter (σ : ℕ) : Prop :=
  σ ∈ [Letter.fx, Letter.fprime, Letter.fP, Letter.fclose, Letter.fneg, Letter.fand,
    Letter.for_, Letter.fimp, Letter.fall, Letter.fex, Letter.fsep].map Letter.code

/-- The words written down by `K` (from a blank tape) in its first `t` moves: the output letters
printed, in order, cut at the separators; only words already closed by a separator count. -/
noncomputable def writtenWords (K : Machine) (t : ℕ) : List (List ℕ) :=
  haveI := Classical.propDecidable
  ((K.printedUpTo (Config.start blankTape) t).filter (fun σ => decide (IsOutputLetter σ))
    |>.splitOn Letter.fsep.code).dropLast

/-- The machine `K` writes down (from a blank tape) a list of formulae consisting exactly of the
formulae satisfying `S`: every word it writes is the notation of a formula satisfying `S`, and
the notation of every such formula is eventually written. -/
def ListsExactly (K : Machine) (S : Formula → Prop) : Prop :=
  (∀ t w, w ∈ writtenWords K t → ∃ A, S A ∧ w = A.code.map Letter.code) ∧
    (∀ A, S A → ∃ t, A.code.map Letter.code ∈ writtenWords K t)

end Turing1936


