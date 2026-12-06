-- Prove2me | Definitions.hex_71.hex_98.Def_PvsNP_PaddedGroupFormulaInterface
-- name    : PvsNP_PaddedGroupFormulaInterface
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-05T20:15:18.992102+00:00
-- url     : https://prove2.me/theorems/71985492-28da-575f-b530-4fd958097fe8
-- title:
--   Balanced Boolean formulas and padded group words
-- statement:
--   A depth-indexed Boolean formula and the two padded group words that encode its two truth polarities.
-- source:
--   Barrington, bounded-width polynomial-size branching programs, doi:10.1016/0022-0000(89)90037-8, page 153 and the commutator construction.

import Mathlib

namespace PvsNP.PaddedGroupFormula

inductive Tree : ℕ → Type
  | leaf (answer : Bool) : Tree 0
  | and {depth : ℕ} (left right : Tree depth) : Tree (depth + 1)
  | or {depth : ℕ} (left right : Tree depth) : Tree (depth + 1)

def truth : {depth : ℕ} → Tree depth → Bool
  | _, .leaf answer => answer
  | _, .and left right => truth left && truth right
  | _, .or left right => truth left || truth right

variable {G : Type*} [Group G]

def inverseWord (word : List G) : List G := word.reverse.map Inv.inv

def commutator (a b : G) : G := a * b * a⁻¹ * b⁻¹

def commutatorWord (left right : List G) : List G :=
  left ++ right ++ inverseWord left ++ inverseWord right

def block (len : ℕ) (value : G) : List G :=
  value :: List.replicate (len - 1) 1

/-- Both truth polarities use five slots of equal length per gate. -/
def compile (split : G → G × G) : {depth : ℕ} → Tree depth → G → List G × List G
  | _, .leaf answer, goal => ([if answer then goal else 1], [if answer then 1 else goal])
  | depth + 1, .and left right, goal =>
    let word := commutatorWord (compile split left (split goal).1).1
      (compile split right (split goal).2).1
    (word ++ block (5 ^ depth) 1, inverseWord word ++ block (5 ^ depth) goal)
  | depth + 1, .or left right, goal =>
    let word := commutatorWord (compile split left (split goal).1).2
      (compile split right (split goal).2).2
    (inverseWord word ++ block (5 ^ depth) goal, word ++ block (5 ^ depth) 1)

end PvsNP.PaddedGroupFormula


