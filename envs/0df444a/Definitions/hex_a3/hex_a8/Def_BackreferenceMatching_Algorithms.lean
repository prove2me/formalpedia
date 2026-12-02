-- Prove2me | Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms
-- name    : BackreferenceMatching_Algorithms
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:13:22.327765+00:00
-- url     : https://prove2.me/theorems/a3a8ed9a-578c-5d7f-aa92-9b33750877e6
-- title:
--   Encodings and instruction counts for uniform matching
-- statement:
--   Patterns are encoded as prefix syntax trees, and input words are lists of alphabet symbols. Variable names are numbered by first occurrence. A decision program reads the actual input and must halt with exactly one output bit indicating whether the word matches.
--
--   The machine has logarithmic-width words and a finite instruction set. The normalizer must write the complete list of ordinary expressions it produces, preserve the language on every word, and satisfy independent size bounds for the branches and their components.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, §1.1 and Appendices B–C. https://arxiv.org/abs/2605.07289

import Definitions.hex_49.hex_54.Def_BackreferenceMatching_Languages
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM

namespace BackreferenceMatching

abbrev Program := Lax808846.Ram.Program
variable {q : ℕ}

def wordCode (w : Word q) : List ℕ := w.map Fin.val

def regCode : Reg q → List ℕ
  | .zero => [0]
  | .epsilon => [1]
  | .char a => [2, a.val]
  | .plus e f => 3 :: (regCode e ++ regCode f)
  | .comp e f => 4 :: (regCode e ++ regCode f)
  | .star e => 5 :: regCode e

def exprCodeWith (xs : List ℕ) : Expr q → List ℕ
  | .zero => [0]
  | .eps => [1]
  | .letter a => [2, a.val]
  | .alt e f => 3 :: (exprCodeWith xs e ++ exprCodeWith xs f)
  | .seq e f => 4 :: (exprCodeWith xs e ++ exprCodeWith xs f)
  | .star e => 5 :: exprCodeWith xs e
  | .capture x e => 6 :: xs.idxOf x :: exprCodeWith xs e
  | .read x => [7, xs.idxOf x]

def exprCode (e : Expr q) : List ℕ := exprCodeWith e.variables.eraseDups e

def Branch.code (p : Branch q) : List ℕ :=
  regCode p.first ++ regCode p.copy ++ regCode p.middle ++ regCode p.last

def NormalForm.code (u : NormalForm q) : List ℕ :=
  regCode u.regular ++ (u.branches.length :: u.branches.flatMap Branch.code)

def regexInput (e : Expr q) (w : Word q) : List ℕ := exprCode e ++ wordCode w

def repetitionInput (x y z : Reg q) (α : ℕ) (w : Word q) : List ℕ :=
  List.replicate α 1 ++ [0] ++ regCode x ++ regCode y ++ regCode z ++ wordCode w

def logFactor (n : ℕ) : ℕ := 1 + Nat.log2 (n + 2)

def wordBits (a scale : ℕ) : ℕ := (a + 1) * logFactor scale

def CorrectBit (claim : Prop) (out : List ℕ) : Prop :=
  (out = [1] ∧ claim) ∨ (out = [0] ∧ ¬ claim)

def DecidesWithin (p : Program) (a q : ℕ) (input : List ℕ) (claim : Prop)
    (budget : ℕ) : Prop :=
  ∃ t out, Lax808846.Ram.RunsTo (wordBits a (input.length + q + 8)) p input out t ∧
    t ≤ budget ∧ CorrectBit claim out

def NormalSize (c s : ℕ) (u : NormalForm q) : Prop :=
  u.branches.length ≤ c * s^2 ∧ regSize u.regular ≤ c * s^2 ∧
  ∀ p ∈ u.branches, regSize p.first ≤ c * s^2 ∧ regSize p.copy ≤ c * s ∧
    regSize p.middle ≤ c * s^2 ∧ regSize p.last ≤ c * s

def NormalizesWithin (p : Program) (a c : ℕ) (e : Expr q) : Prop :=
  ∃ (u : NormalForm q) (t : ℕ),
    Lax808846.Ram.RunsTo (wordBits a ((exprCode e).length + q + 8)) p
      (exprCode e) u.code t ∧ t ≤ c * e.size^4 ∧ NormalSize c e.size u ∧
      ∀ w, Matches e w ↔ u.accepts w

end BackreferenceMatching


