-- Prove2me | Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
-- name    : MinDegST_RAMStmt
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T10:57:07.068424+00:00
-- url     : https://prove2.me/theorems/571c8340-87bd-5d1e-a196-235c94b54eed
-- title:
--   A structured language on an integer register machine, with input relocation and output programs
-- statement:
--   The registers form the memory: a state is a map from natural numbers to integers. The statements `Stmt` are: skip, load a constant, copy, add, subtract, multiply, integer divide, remainder, indirect load $R[d] := R[R[a]]$, indirect store $R[R[a]] := R[s]$, sequencing, a branch on $R[x] \le R[y]$ and a loop while $R[x] < R[y]$. A negative address is read as $0$.
--
--   `Exec V s σ k σ'` is the big-step semantics: `s` run from `σ` ends in `σ'` after `k` machine steps. A constant or the result of an arithmetic operation must have absolute value at most `V`. A taken-then branch costs one step in addition to its body and the other branch two; a loop iteration costs two steps in addition to its body and the final test one. `Runs V s σ Q` says that some such execution exists with `Q k σ'`. `Bounded V σ` says every register has absolute value at most `V`.
--
--   Two programs are defined: `relocate`, which copies the input to a block of higher addresses so that low registers become free, and `writeOut`, which copies an output buffer to the registers $0, 1, 2, \dots$.
-- source:
--   Helper for the formalization of Faster Algorithms for Minimum Degree Spanning Tree, STOC 2027 submission 959, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/959.pdf (no DOI); machine language used to build programs, not part of the paper

import Mathlib.Data.Nat.Notation
import Mathlib.Data.Int.Notation
import Mathlib.Logic.Function.Basic

/-! A small structured language on an integer register machine with unit-cost operations (the registers are
also the memory, with indirect load and store), its big-step semantics counting steps and bounding the
computed values, and two library programs: relocating the input and writing the output. -/

set_option autoImplicit false

namespace MinDegST.RAM

open Function

/-- Register file. -/
abbrev Regs := ℕ → ℤ

/-- Every register holds a value of absolute value at most `V`. -/
def Bounded (V : ℕ) (σ : Regs) : Prop := ∀ j, (σ j).natAbs ≤ V

/-- The structured language. -/
inductive Stmt : Type
  | skip
  | const (d : ℕ) (c : ℤ)
  | copy (d : ℕ) (s : ℕ)
  | add (d : ℕ) (a : ℕ) (b : ℕ)
  | sub (d : ℕ) (a : ℕ) (b : ℕ)
  | mul (d : ℕ) (a : ℕ) (b : ℕ)
  | div (d : ℕ) (a : ℕ) (b : ℕ)
  | mod (d : ℕ) (a : ℕ) (b : ℕ)
  /-- `R[d] := R[R[a]]` -/
  | load (d : ℕ) (a : ℕ)
  /-- `R[R[a]] := R[s]` -/
  | store (a : ℕ) (s : ℕ)
  | seq (s : Stmt) (t : Stmt)
  /-- if `R[x] ≤ R[y]` then `s` else `t` -/
  | ifle (x : ℕ) (y : ℕ) (s : Stmt) (t : Stmt)
  /-- while `R[x] < R[y]` do `body` -/
  | whilelt (x : ℕ) (y : ℕ) (body : Stmt)

/-- Big-step semantics with exact step count and a bound `V` on computed values. -/
inductive Exec (V : ℕ) : Stmt → Regs → ℕ → Regs → Prop
  | skip (σ : Regs) : Exec V .skip σ 0 σ
  | const (d : ℕ) (c : ℤ) (σ : Regs) (h : c.natAbs ≤ V) :
      Exec V (.const d c) σ 1 (Function.update σ d c)
  | copy (d s : ℕ) (σ : Regs) : Exec V (.copy d s) σ 1 (Function.update σ d (σ s))
  | add (d a b : ℕ) (σ : Regs) (h : (σ a + σ b).natAbs ≤ V) :
      Exec V (.add d a b) σ 1 (Function.update σ d (σ a + σ b))
  | sub (d a b : ℕ) (σ : Regs) (h : (σ a - σ b).natAbs ≤ V) :
      Exec V (.sub d a b) σ 1 (Function.update σ d (σ a - σ b))
  | mul (d a b : ℕ) (σ : Regs) (h : (σ a * σ b).natAbs ≤ V) :
      Exec V (.mul d a b) σ 1 (Function.update σ d (σ a * σ b))
  | div (d a b : ℕ) (σ : Regs) (h : (σ a / σ b).natAbs ≤ V) :
      Exec V (.div d a b) σ 1 (Function.update σ d (σ a / σ b))
  | mod (d a b : ℕ) (σ : Regs) (h : (σ a % σ b).natAbs ≤ V) :
      Exec V (.mod d a b) σ 1 (Function.update σ d (σ a % σ b))
  | load (d a : ℕ) (σ : Regs) :
      Exec V (.load d a) σ 1 (Function.update σ d (σ (σ a).toNat))
  | store (a s : ℕ) (σ : Regs) :
      Exec V (.store a s) σ 1 (Function.update σ (σ a).toNat (σ s))
  | seq (s t : Stmt) (σ σ₁ σ₂ : Regs) (k₁ k₂ : ℕ) (hs : Exec V s σ k₁ σ₁)
      (ht : Exec V t σ₁ k₂ σ₂) : Exec V (.seq s t) σ (k₁ + k₂) σ₂
  | ifle_t (x y : ℕ) (s t : Stmt) (σ σ' : Regs) (k : ℕ) (h : σ x ≤ σ y)
      (hs : Exec V s σ k σ') : Exec V (.ifle x y s t) σ (k + 1) σ'
  | ifle_f (x y : ℕ) (s t : Stmt) (σ σ' : Regs) (k : ℕ) (h : ¬ σ x ≤ σ y)
      (ht : Exec V t σ k σ') : Exec V (.ifle x y s t) σ (k + 2) σ'
  | while_done (x y : ℕ) (body : Stmt) (σ : Regs) (h : ¬ σ x < σ y) :
      Exec V (.whilelt x y body) σ 1 σ
  | while_step (x y : ℕ) (body : Stmt) (σ σ₁ σ₂ : Regs) (k₁ k₂ : ℕ) (h : σ x < σ y)
      (hb : Exec V body σ k₁ σ₁) (hr : Exec V (.whilelt x y body) σ₁ k₂ σ₂) :
      Exec V (.whilelt x y body) σ (k₁ + k₂ + 2) σ₂

/-- `s` run from `σ` terminates after `k` steps in registers `σ'` with `Q k σ'`. -/
def Runs (V : ℕ) (s : Stmt) (σ : Regs) (Q : ℕ → Regs → Prop) : Prop :=
  ∃ k σ', Exec V s σ k σ' ∧ Q k σ'

/-- Save the registers `R[3], …, R[t+2]` above the input. -/
def saveRegs : ℕ → Stmt
  | 0 => .skip
  | t + 1 => .seq (saveRegs t) (.seq (.add 2 2 0) (.store 2 (t + 3)))

def copySaved : ℕ → Stmt
  | 0 => .skip
  | t + 1 => .seq (copySaved t)
      (.seq (.const 3 t) (.seq (.add 4 2 3) (.seq (.load 5 4)
        (.seq (.add 4 1 3) (.store 4 5)))))

def doubles : ℕ → Stmt
  | 0 => .skip
  | t + 1 => .seq (doubles t) (.add 2 2 2)

def relocate : Stmt :=
  .seq (.add 2 2 0) <| .seq (.add 2 2 0) <| .seq (doubles 5) <| .seq (.store 2 0) <|
  .seq (.const 0 1) <| .seq (.add 2 2 0) <| .seq (.store 2 1) <| .seq (.add 2 2 0) <|
  .seq (saveRegs 29) <|
  .seq (.const 3 31) <| .seq (.sub 2 2 3) <| .seq (.load 4 2) <| .seq (.const 3 32) <|
  .seq (.div 5 2 3) <| .seq (.sub 5 5 4) <| .seq (.sub 5 5 4) <| .seq (.const 3 2) <|
  .seq (.add 3 2 3) <| .seq (.store 3 5) <|
  .seq (.const 3 32) <| .seq (.add 1 2 3) <|
  .seq (copySaved 32) <|
  .seq (.load 6 2) <| .seq (.const 7 1) <| .seq (.add 6 6 7) <| .seq (.const 3 32) <|
  .seq (.whilelt 3 6 (.seq (.load 5 3) (.seq (.add 4 1 3) (.seq (.store 4 5) (.add 3 3 7))))) <|
  .load 0 2

/-- Copy the cells `O+1, …, O+t` into the registers `R[1], …, R[t]`. -/
def restore : ℕ → Stmt
  | 0 => .skip
  | t + 1 => .seq (restore t) (.seq (.const (t + 1) (t + 1 : ℕ))
      (.seq (.add (t + 1) (t + 1) 0) (.load (t + 1) (t + 1))))

def writeOut : Stmt :=
  .seq (.const 2 32) <| .seq (.load 3 1) <| .seq (.const 4 1) <| .seq (.add 3 3 4) <|
  .seq (.whilelt 2 3 (.seq (.add 5 1 2) (.seq (.load 6 5) (.seq (.store 2 6) (.add 2 2 4))))) <|
  .seq (.copy 0 1) <| .seq (restore 31) <| .load 0 0

end MinDegST.RAM


