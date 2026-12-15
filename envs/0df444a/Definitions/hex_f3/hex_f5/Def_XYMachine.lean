-- Prove2me | Definitions.hex_f3.hex_f5.Def_XYMachine
-- name    : XYMachine
-- status  : Definition
-- author  : @orz
-- created : 2026-12-15T19:38:39.600478+00:00
-- url     : https://prove2.me/theorems/f3f573a2-963a-5533-a479-5286aedc3c83
-- title:
--   Randomized word RAM with bounded sum comparisons
-- statement:
--   Finite programs, machine states and the unit-cost transition on one random word. Real inputs are available only through comparisons.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log

namespace XYSort

inductive Op where
  | add | sub | mul | div | rem | shl | shr | band | bor | bxor

def Op.eval (B x y : ℕ) : Op → ℕ
  | .add => x + y
  | .sub => x + B - y
  | .mul => x * y
  | .div => x / y
  | .rem => x % y
  | .shl => x <<< y
  | .shr => x >>> y
  | .band => x &&& y
  | .bor => x ||| y
  | .bxor => x ^^^ y

inductive Instr where
  | const (dst value : ℕ)
  | bin (dst : ℕ) (op : Op) (x y : ℕ)
  | load (dst addr : ℕ)
  | store (addr src : ℕ)
  | random (dst : ℕ)
  | branchLE (x y label : ℕ)
  | query (dst : ℕ) (lhs rhs : List (Bool × ℕ))
  | halt

structure Program where
  factor : ℕ
  code : List Instr

def radix (P : Program) (n : ℕ) : ℕ :=
  2 ^ ((P.factor + 1) * (Nat.log 2 (n+1) + 1))

structure State where
  pc : ℕ
  reg : ℕ → ℕ
  mem : ℕ → ℕ

def start (n : ℕ) : State :=
  ⟨0, fun i => if i = 0 then n else 0, fun _ => 0⟩

def readSum {n : ℕ} (X Y : Fin n → ℝ) (s : State) (args : List (Bool × ℕ)) : ℝ :=
  (args.map fun (side, r) =>
    if h : s.reg r < n then (if side then Y else X) ⟨s.reg r,h⟩ else 0).sum

def instruction (P : Program) (s : State) : Instr :=
  P.code[s.pc]?.getD .halt

def halted (P : Program) (s : State) : Bool :=
  match instruction P s with
  | .halt => true
  | _ => false

noncomputable def step {n : ℕ} (P : Program) (X Y : Fin n → ℝ) (s : State)
    (coin : Fin (radix P n)) : State :=
  let B := radix P n
  let write := fun (d v : ℕ) =>
    State.mk (s.pc+1) (fun i => if i = d then v % B else s.reg i) s.mem
  match instruction P s with
  | .const d v => write d v
  | .bin d op x y => write d (op.eval B (s.reg x) (s.reg y))
  | .load d a => write d (s.mem (s.reg a))
  | .store a x => ⟨s.pc+1, s.reg, fun i => if i = s.reg a then s.reg x else s.mem i⟩
  | .random d => write d coin.val
  | .branchLE x y l => {s with pc := if s.reg x ≤ s.reg y then l else s.pc+1}
  | .query d l r =>
    let a := readSum X Y s l
    let b := readSum X Y s r
    write d (if a < b then 0 else if a = b then 1 else 2)
  | .halt => s

end XYSort


