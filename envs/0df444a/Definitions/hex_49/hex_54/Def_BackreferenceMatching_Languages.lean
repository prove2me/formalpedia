-- Prove2me | Definitions.hex_49.hex_54.Def_BackreferenceMatching_Languages
-- name    : BackreferenceMatching_Languages
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:13:05.271963+00:00
-- url     : https://prove2.me/theorems/495419ab-0125-5e8a-b625-b42955ccf5bd
-- title:
--   Words, captures, reads, and repeated substrings
-- statement:
--   An expression can write the word matched by a subexpression into a named variable and read its current value later. All variables start with the empty word. A successful derivation records the letters it produces, the final variable values, and the total number of reads. An expression is $r$-use if that total is at most $r$ on every complete derivation.
--
--   Ordinary regular languages use Mathlib's interpretation of regular expressions. The ABCBD condition requires a factorization $a\,b\,c\,b\,d$ with the same word $b$ at both positions. A normal form is a finite union of such languages and one ordinary regular language. The consecutive-repeat condition likewise requires $\alpha$ copies of the same middle word.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, §2 and Appendix B. https://arxiv.org/abs/2605.07289

import Mathlib.Computability.RegularExpressions

namespace BackreferenceMatching

abbrev Word (q : ℕ) := List (Fin q)
abbrev Reg (q : ℕ) := RegularExpression (Fin q)
abbrev Valuation (q : ℕ) := ℕ → Word q

inductive Expr (q : ℕ) where
  | zero | eps
  | letter (a : Fin q)
  | alt (left right : Expr q)
  | seq (left right : Expr q)
  | star (body : Expr q)
  | capture (x : ℕ) (body : Expr q)
  | read (x : ℕ)

variable {q : ℕ}

def Expr.size : Expr q → ℕ
  | .zero | .eps | .letter _ | .read _ => 1
  | .star e | .capture _ e => e.size + 1
  | .alt e f | .seq e f => e.size + f.size + 1

def regSize : Reg q → ℕ
  | .zero | .epsilon | .char _ => 1
  | .star e => regSize e + 1
  | .plus e f | .comp e f => regSize e + regSize f + 1

def Expr.variables : Expr q → List ℕ
  | .zero | .eps | .letter _ => []
  | .read x => [x]
  | .star e => e.variables
  | .capture x e => x :: e.variables
  | .alt e f | .seq e f => e.variables ++ f.variables

def Expr.variableCount (e : Expr q) : ℕ := e.variables.eraseDups.length

/-- The final index counts reads in this complete derivation. -/
inductive Run : Expr q → Valuation q → Word q → Valuation q → ℕ → Prop where
  | eps (ρ : Valuation q) : Run .eps ρ [] ρ 0
  | letter (ρ : Valuation q) (a : Fin q) : Run (.letter a) ρ [a] ρ 0
  | left {e f : Expr q} {ρ σ : Valuation q} {u : Word q} {i : ℕ}
      (h : Run e ρ u σ i) : Run (.alt e f) ρ u σ i
  | right {e f : Expr q} {ρ σ : Valuation q} {u : Word q} {i : ℕ}
      (h : Run f ρ u σ i) : Run (.alt e f) ρ u σ i
  | seq {e f : Expr q} {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
      (h₁ : Run e ρ u σ i) (h₂ : Run f σ v τ j) :
      Run (.seq e f) ρ (u ++ v) τ (i + j)
  | starZero (e : Expr q) (ρ : Valuation q) : Run (.star e) ρ [] ρ 0
  | starStep {e : Expr q} {ρ σ τ : Valuation q} {u v : Word q} {i j : ℕ}
      (h₁ : Run e ρ u σ i) (h₂ : Run (.star e) σ v τ j) :
      Run (.star e) ρ (u ++ v) τ (i + j)
  | capture {e : Expr q} {ρ σ : Valuation q} {u : Word q} {i : ℕ}
      (x : ℕ) (h : Run e ρ u σ i) :
      Run (.capture x e) ρ u (Function.update σ x u) i
  | read (x : ℕ) (ρ : Valuation q) : Run (.read x) ρ (ρ x) ρ 1

def initial (q : ℕ) : Valuation q := fun _ => []

def Matches (e : Expr q) (w : Word q) : Prop :=
  ∃ σ i, Run e (initial q) w σ i

def BoundedUse (r : ℕ) (e : Expr q) : Prop :=
  ∀ w σ i, Run e (initial q) w σ i → i ≤ r

def UnboundedUse (e : Expr q) : Prop := ∀ r, ¬ BoundedUse r e

structure Branch (q : ℕ) where
  first : Reg q
  copy : Reg q
  middle : Reg q
  last : Reg q

def Branch.size (p : Branch q) : ℕ :=
  regSize p.first + regSize p.copy + regSize p.middle + regSize p.last

def ABCBD (p : Branch q) (w : Word q) : Prop :=
  ∃ a b c d, a ∈ p.first.matches' ∧ b ∈ p.copy.matches' ∧
    c ∈ p.middle.matches' ∧ d ∈ p.last.matches' ∧ w = a ++ b ++ c ++ b ++ d

structure NormalForm (q : ℕ) where
  regular : Reg q
  branches : List (Branch q)

def NormalForm.accepts (u : NormalForm q) (w : Word q) : Prop :=
  w ∈ u.regular.matches' ∨ ∃ p ∈ u.branches, ABCBD p w

def RepeatedBlock (x y z : Reg q) (α : ℕ) (w : Word q) : Prop :=
  ∃ a b c, a ∈ x.matches' ∧ b ∈ y.matches' ∧ c ∈ z.matches' ∧
    w = a ++ (List.replicate α b).flatten ++ c

end BackreferenceMatching


