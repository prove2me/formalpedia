-- Prove2me | Definitions.hex_19.hex_46.Def_DynApproxIdx_Main_RangeTreeLiveCalls
-- name    : DynApproxIdx_Main_RangeTreeLiveCalls
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T00:31:59.226769+00:00
-- url     : https://prove2.me/theorems/19462f1a-f75f-5560-8bf3-0430a3a913fa
-- title:
--   Callable native deletion-only range tree and rectangle witness
-- statement:
--   The contracts for native initialization, deletion, all-point reporting, and first-witness search in the range-tree heap of Fact 8.3. They specify host fragment placement, exact stream behavior, word widths, the live-set invariant, and native time and prefix-space bounds.
-- source:
--   Charalampopoulos, Ellert and Radoszewski, Dynamic Approximate Text Indexing, §8.1, Fact 8.3, p. 44 (PDF p. 46). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram

namespace DynApproxIdx.Main.RangeTree.LiveCalls

open DynBrooks RAM
open RAM.Expr (reg)

/-- `seekSlot true` returns the first live secondary slot at or beyond the
lower bound. If that slot exceeds the upper coordinate, the catalog has no hit. -/
def firstNode : Cmd :=
  let slot := fun i => table 3 (reg 12) (reg 13) i
  cmds [.set 14 (.bin .min (reg 8) (reg 4 - reg 13*reg 8)),
    lowerBound (reg 14) (reg 53) (fun i => table 1 0 0 (slot i)),
    .set 26 (reg 28), seekSlot true,
    .ifLt (reg 27) (reg 14) (cmds [
      .set 46 (slot (reg 27)),
      .ifLt (reg 54) (table 1 0 0 (reg 46)) .skip
        (cmds [.write (reg 46), .set 57 1])]) .skip]

/-- Same rectangle input and primary cover as `reportCmd`. Register 57
records a found witness, and the cover terminates after the first hit. -/
def firstCmd : Cmd :=
  let keyX := fun i => table 0 0 0 (table 3 0 i 0)
  cmds [.read 51, .read 52, .read 53, .read 54,
    lowerBound (reg 4) (reg 51) keyX, .set 55 (reg 28),
    lowerBound (reg 4) (reg 52+1) keyX, .set 56 (reg 28),
    .set 12 0, .set 8 1, .set 57 0,
    .whileLt (reg 55) (reg 56) (cmds [
      .ifLt 0 (reg 55%2) (cmds [.set 13 (reg 55), firstNode]) .skip,
      .ifLt (reg 57) 1
        (.ifLt 0 (reg 56%2) (cmds [.set 13 (reg 56-1), firstNode]) .skip) .skip,
      .ifLt (reg 57) 1
        (cmds [.set 55 ((reg 55+1)/2), .set 56 (reg 56/2), incr 12, .set 8 (2*reg 8)])
        (.set 55 (reg 56))])]

def CallWidth (pts : Points) (args : List ℕ) (σ w width : ℕ) : Prop :=
  BoundedWords (pointWords pts) σ ∧ BoundedWords args σ ∧
    width * Nat.clog 2 (σ+3) ≤ w

/-- The host may contain other instructions at both sides of the fragment.
Every proper prefix stays inside the fragment and cannot complete early. -/
def LocalTrace {w : ℕ} (cmd : Cmd) (P : Program) (η : ℕ → BitVec w)
    (pc : ℕ) (c : Config w) (ticks : ℕ) : Prop :=
  (run P η c ticks).pc = pc + cmd.emit.size ∧
  (∀ j < ticks, pc ≤ (run P η c j).pc ∧ (run P η c j).pc < pc + cmd.emit.size ∧
    ¬ IsCompleted P (run P η c j)) ∧
  ∀ j ≤ ticks, (run P η c j).coinPos = c.coinPos

def AllAnswer (pts : Points) (live : Set ℕ) (a b c d : ℕ) (out : List ℕ) : Prop :=
  out.Nodup ∧ ∀ id, id ∈ out ↔ id ∈ inRect pts live a b c d

def FirstAnswer (pts : Points) (live : Set ℕ) (a b c d : ℕ) (out : List ℕ) : Prop :=
  (out = [] ∧ ∀ id, id ∉ inRect pts live a b c d) ∨
    ∃ id ∈ inRect pts live a b c d, out = [id]

/-- The deletion can repair only predecessor links and occupancy in the
catalog at each level on the deleted point's x-rank path. -/
def DeletionCells (pts : Points) (i : ℕ) (address : ℕ) : Prop :=
  ∃ l ≤ height pts.length,
    let b := (xOrder pts).idxOf i / 2^l
    let n := (catalog pts l b).length
    (∃ slot < n, address = addr 5 l b slot) ∨
    ∃ k ≤ l, ∃ r, r*2^k < n ∧ address = addr 6 l b (Nat.pair k r)

def BuildSpec : Prop :=
  ∃ (width C : ℕ), 0 < width ∧ 0 < C ∧
    ∀ (pts : Points) (σ w pc : ℕ) (P : Program) (η : ℕ → BitVec w) (c : Config w) (tail : List ℕ),
      CallWidth pts (pointWords pts) σ w width →
      c.pc = pc → At P pc (buildCmd.emit.code pc) → c.input = pointWords pts ++ tail →
      (∀ a, 128 ≤ a → c.mem a = 0) →
      ∃ ticks, ticks ≤ C*(pts.length+1)*H pts.length ∧ LocalTrace buildCmd P η pc c ticks ∧
        let done := run P η c ticks
        done.input = tail ∧ done.output = c.output ∧ Represents done pts {i | i < pts.length} ∧
        ∀ j ≤ ticks, usedCells (run P η c j) ≤ (C*(pts.length+1)*H pts.length : ℕ)

def EraseSpec : Prop :=
  ∃ (width C : ℕ), 0 < width ∧ 0 < C ∧
    ∀ (pts : Points) (live : Set ℕ) (i σ w pc : ℕ) (P : Program) (η : ℕ → BitVec w)
      (c : Config w) (tail : List ℕ),
      live ⊆ {j | j < pts.length} → i ∈ live → Represents c pts live → CallWidth pts [i] σ w width →
      c.pc = pc → At P pc (eraseCmd.emit.code pc) → c.input = i :: tail →
      ∃ ticks, ticks ≤ C*H pts.length^2 ∧ LocalTrace eraseCmd P η pc c ticks ∧
        let done := run P η c ticks
        done.input = tail ∧ done.output = c.output ∧ Represents done pts ((RROp.del i).apply live) ∧
        (∀ j ≤ ticks, ∀ a, 128 ≤ a → ¬ DeletionCells pts i a → (run P η c j).mem a = c.mem a) ∧
        (∀ j ≤ ticks, ∀ a, 128 ≤ a → c.mem a = 0 → (run P η c j).mem a = 0) ∧
        ∀ j ≤ ticks, usedCells (run P η c j) ≤ usedCells c + 128

def ReportSpec : Prop :=
  ∃ (width C : ℕ), 0 < width ∧ 0 < C ∧
    ∀ (pts : Points) (live : Set ℕ) (a b c d σ w pc : ℕ) (P : Program) (η : ℕ → BitVec w)
      (start : Config w) (tail : List ℕ),
      live ⊆ {i | i < pts.length} → Represents start pts live → CallWidth pts [a,b,c,d] σ w width →
      start.pc = pc → At P pc (reportCmd.emit.code pc) → start.input = [a,b,c,d] ++ tail →
      ∃ ticks out, ticks ≤ C*(H pts.length^2+out.length) ∧ LocalTrace reportCmd P η pc start ticks ∧
        let done := run P η start ticks
        done.input = tail ∧ done.output = start.output ++ out ∧ AllAnswer pts live a b c d out ∧
        Represents done pts live ∧
        (∀ j ≤ ticks, ∀ address, 128 ≤ address → (run P η start j).mem address = start.mem address) ∧
        ∀ j ≤ ticks, usedCells (run P η start j) ≤ usedCells start + 128

def FirstSpec : Prop :=
  ∃ (width C : ℕ), 0 < width ∧ 0 < C ∧
    ∀ (pts : Points) (live : Set ℕ) (a b c d σ w pc : ℕ) (P : Program) (η : ℕ → BitVec w)
      (start : Config w) (tail : List ℕ),
      live ⊆ {i | i < pts.length} → Represents start pts live → CallWidth pts [a,b,c,d] σ w width →
      start.pc = pc → At P pc (firstCmd.emit.code pc) → start.input = [a,b,c,d] ++ tail →
      ∃ ticks out, ticks ≤ C*H pts.length^2 ∧ LocalTrace firstCmd P η pc start ticks ∧
        let done := run P η start ticks
        done.input = tail ∧ done.output = start.output ++ out ∧ FirstAnswer pts live a b c d out ∧
        Represents done pts live ∧
        (∀ j ≤ ticks, ∀ address, 128 ≤ address → (run P η start j).mem address = start.mem address) ∧
        ∀ j ≤ ticks, usedCells (run P η start j) ≤ usedCells start + 128

end DynApproxIdx.Main.RangeTree.LiveCalls


