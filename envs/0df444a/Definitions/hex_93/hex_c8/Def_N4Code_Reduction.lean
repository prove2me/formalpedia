-- Prove2me | Definitions.hex_93.hex_c8.Def_N4Code_Reduction
-- name    : N4Code_Reduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T13:56:36.429806+00:00
-- url     : https://prove2.me/theorems/93c87506-e418-56c4-88d5-26c3b7191264
-- title:
--   Reduction
-- statement:
--   Definitions and structural lemmas for Reduction, from Shenghao Yang, Yanyan Dong (shhyang/n4code_lean; see pinned Apache-2.0 LICENSE)'s pinned N4Code: optimal finite-length block codes of size four for binary symmetric channels development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Reduction.lean

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
set_option autoImplicit true
namespace N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
def tableY3 (a1 a2 a3 a4 a5 a6 a7 : ℕ) (i : ℕ) : ℕ :=
  if i = 1 then a1 else if i = 2 then a2 else if i = 3 then a3
  else if i = 4 then a4 else if i = 5 then a5 else if i = 6 then a6
  else if i = 7 then a7 else 0
def swap01 : Equiv (Fin 4) (Fin 4) := Equiv.swap (0 : Fin 4) (1 : Fin 4)
def swapVal01 (i : ℕ) : ℕ :=
  if i = 4 then 7 else if i = 5 then 6 else if i = 6 then 5 else if i = 7 then 4 else i
def swapFlip01 {n : ℕ} (C : Code n) (u : Fin n) : Bool :=
  if 7 < colVal (rowPermute swap01 (C u)) then true else false
def swapRows01Code {n : ℕ} (C : Code n) : Code n :=
  fun u => rowPermute swap01 (if swapFlip01 C u then flipCol (C u) else C u)
def wordFlip01 {n : ℕ} (C : Code n) : Word n → Word n :=
  wordTransform (Equiv.refl (Fin n)) (swapFlip01 C)
def rowPermutedCode {n : ℕ} (ρ : Equiv (Fin 4) (Fin 4)) (C : Code n) : Code n :=
  fun t => rowPermute ρ (C t)
def rho15 : Equiv (Fin 4) (Fin 4) := Equiv.swap (1 : Fin 4) (2 : Fin 4)
def rho26 : Equiv (Fin 4) (Fin 4) :=
  Equiv.trans (Equiv.swap (1 : Fin 4) (3 : Fin 4)) (Equiv.swap (1 : Fin 4) (2 : Fin 4))
def rho13 : Equiv (Fin 4) (Fin 4) := Equiv.swap (1 : Fin 4) (3 : Fin 4)
def swap02 : Equiv (Fin 4) (Fin 4) := Equiv.swap (0 : Fin 4) (2 : Fin 4)
def swapVal02 (i : ℕ) : ℕ :=
  if i = 2 then 7 else if i = 7 then 2 else if i = 3 then 6 else if i = 6 then 3 else i
def swapFlip02 {n : ℕ} (C : Code n) (u : Fin n) : Bool :=
  if 7 < colVal (rowPermute swap02 (C u)) then true else false
def swapRows02Code {n : ℕ} (C : Code n) : Code n :=
  fun u => rowPermute swap02 (if swapFlip02 C u then flipCol (C u) else C u)
def swap23 : Equiv (Fin 4) (Fin 4) := Equiv.swap (2 : Fin 4) (3 : Fin 4)
def swap13 : Equiv (Fin 4) (Fin 4) := Equiv.swap (1 : Fin 4) (3 : Fin 4)
def swap03 : Equiv (Fin 4) (Fin 4) := Equiv.swap (0 : Fin 4) (3 : Fin 4)
def flip357 {n : ℕ} (C : Code n) (t : Fin n) : Bool :=
  decide (colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 7)
def convert7to1Code {n : ℕ} (C : Code n) : Code n :=
  fun t => rowPermute swap03 (if flip357 C t then flipCol (C t) else C t)
def flipHighColumns {n : ℕ} (C : Code n) : Code n :=
  fun t => if decide (7 < colVal (C t)) then flipCol (C t) else C t
def rho02 : Equiv (Fin 4) (Fin 4) := Equiv.swap (0 : Fin 4) (2 : Fin 4)
def flip236 {n : ℕ} (C : Code n) : Code n :=
  fun t => if colVal (C t) = 2 ∨ colVal (C t) = 3 ∨ colVal (C t) = 6 then flipCol (C t) else C t
def rho23 : Equiv (Fin 4) (Fin 4) := Equiv.swap (2 : Fin 4) (3 : Fin 4)
def rho03 : Equiv (Fin 4) (Fin 4) := Equiv.swap (0 : Fin 4) (3 : Fin 4)
end N4Code


