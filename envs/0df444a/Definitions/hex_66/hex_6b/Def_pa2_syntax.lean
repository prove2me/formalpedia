-- Prove2me | Definitions.hex_66.hex_6b.Def_pa2_syntax
-- name    : pa2_syntax
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:09:01.379905+00:00
-- url     : https://prove2.me/theorems/666be2ad-ece1-5b12-88ee-0057e17b08fd
-- title:
--   Syntax of second-order arithmetic ($\mathrm{PA}^2$)
-- source:
--   L. Bresolin, M. Mamino, Reflections on Trusting Lean, arXiv:2610.30433, https://arxiv.org/abs/2610.30433; companion code github.com/lrzbrsln/LeanPA (Definition 1 / §2 / Definition 4 as applicable)

import Mathlib.Tactic

/-!
# The language of second-order arithmetic

`Definition 1` of Bresolin--Mamino, *Reflections on Trusting Lean*
(arXiv:2610.30433). Second-order arithmetic `PA^2` is two-sorted first-order
logic with number sort and subset sort, in the language
`L = {0, S, +, ×, ε}`. Following the paper, the connectives are restricted to
`{→, ⊥}`; `∧, ∨, ¬, ∀, ∀²` are then definable, and `Any`/`Any2` are the
number/subset existential quantifiers.
-/

namespace TrustingLean

/-- First-sort (number) terms: `0`, variables, successor, addition, multiplication. -/
inductive AriTerm : Type where
| O : AriTerm
| Var : ℕ → AriTerm
| Succ : AriTerm → AriTerm
| Plus : AriTerm → AriTerm → AriTerm
| Mult : AriTerm → AriTerm → AriTerm

/-- Second-sort terms are just subset variables `P_j`. -/
inductive AriTerm2 : Type where
| Var2 : ℕ → AriTerm2

/-- Second-order arithmetic formulas. `Any`/`Any2` bind a number/subset variable
(index in ℕ); `Fun P t` is the membership atom `ε(P, t)`. -/
inductive AriFormula2 : Type where
| Eq : AriTerm → AriTerm → AriFormula2
| Fun : AriTerm2 → AriTerm → AriFormula2
| F : AriFormula2
| Then : AriFormula2 → AriFormula2 → AriFormula2
| Any : ℕ → AriFormula2 → AriFormula2
| Any2 : ℕ → AriFormula2 → AriFormula2

/-- Valuation of a number term under `f` (values of the number variables). -/
def term_to_nat (f : ℕ → ℕ) (t : AriTerm) : ℕ :=
  match t with
  | .O => 0
  | .Var n => f n
  | .Succ t => Nat.succ (term_to_nat f t)
  | .Plus t s => (term_to_nat f t) + (term_to_nat f s)
  | .Mult t s => (term_to_nat f t) * (term_to_nat f s)

/-- Valuation of a second-sort term under `f` (values of the subset variables). -/
def term2_to_real (f : ℕ → Set ℕ) (t : AriTerm2) : Set ℕ :=
  match t with
  | .Var2 n => f n

/-- Free number variables of a term. -/
def is_free_t (t : AriTerm) (v : ℕ) : Prop :=
  match t with
  | .O => False
  | .Var w => v = w
  | .Succ t => is_free_t t v
  | .Plus t s | .Mult t s => (is_free_t t v) ∨ (is_free_t s v)

/-- Free number variables of a second-sort term. -/
def is_free_t2 (t : AriTerm2) (v : ℕ) : Prop :=
  match t with
  | .Var2 w => v = w

/-- `v` occurs free as a number variable in `φ`. -/
def is_free (φ : AriFormula2) (v : ℕ) : Prop :=
  match φ with
  | .F => False
  | .Eq t s => (is_free_t t v) ∨ (is_free_t s v)
  | .Fun _ s => is_free_t s v
  | .Then φ ψ => (is_free φ v) ∨ (is_free ψ v)
  | .Any w ψ => if (v = w : Prop) then False else is_free ψ v
  | .Any2 _ ψ => is_free ψ v

/-- `v` occurs free as a subset variable in `φ`. -/
def is_free2 (φ : AriFormula2) (v : ℕ) : Prop :=
  match φ with
  | .F | .Eq _ _ => False
  | .Fun f _ => is_free_t2 f v
  | .Then φ ψ => (is_free2 φ v) ∨ (is_free2 ψ v)
  | .Any _ ψ => is_free2 ψ v
  | .Any2 f ψ => if (v = f : Prop) then False else is_free2 ψ v

/-- An arithmetic sentence: no free number variables and no free subset variables. -/
def is_sentence (φ : AriFormula2) : Prop := (¬∃v, is_free φ v) ∧ (¬∃v, is_free2 φ v)

/-- Patch a valuation at one variable; used to interpret the quantifiers. -/
def patch {X : Type*} (f : ℕ → X) (z : ℕ) (x : X) : ℕ → X :=
  fun t => if t = z then x else f t

end TrustingLean


