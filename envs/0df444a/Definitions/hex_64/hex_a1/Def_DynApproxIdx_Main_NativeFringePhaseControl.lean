-- Prove2me | Definitions.hex_64.hex_a1.Def_DynApproxIdx_Main_NativeFringePhaseControl
-- name    : DynApproxIdx_Main_NativeFringePhaseControl
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:10:03.872542+00:00
-- url     : https://prove2.me/theorems/64a1751a-b68c-55f7-9c8c-4a57cc914274
-- title:
--   Native mixed directory cursor controls
-- statement:
--   The linked guard reads the directory limit and branches to the next pass or exit. The back edge advances exactly twelve words and returns to the guard without reading coins or writing other data.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_8c.hex_ff.Def_DynApproxIdx_Main_NativeBranchBoundedUnsigned
import Definitions.hex_4b.hex_ba.Def_DynApproxIdx_Main_TemporarySideJournal
import Definitions.hex_07.hex_93.Def_DynApproxIdx_Main_SignatureArena

namespace DynApproxIdx.Main.NativeFringePhaseControl
open DynBrooks RangeTree.RAM TemporarySideJournal
open SignatureArena (cell pointer)
open RangeTree.RAM.Expr (reg)

def loadEnd := Cmd.set 58 (cell 63 11)
def guard (pc yes no : ℕ) : Program := loadEnd.emit.code pc ++ NativeBranchBoundedUnsigned.code 54 23 58 yes no
def advanceCursor := Cmd.set 23 (reg 23+12)
def advance (pc root : ℕ) : Program := advanceCursor.emit.code pc ++ [.jmp root]
def guardCost := loadEnd.emit.size+5
def advanceCost := advanceCursor.emit.size+3

def GuardSpec := ∀ (σ w pc yes no x stop header : ℕ) (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  128 ≤ header → header+12 < cap σ → stop < cap σ → 2*x < 2^w → 2*stop < 2^w →
  (s.mem 23).toNat=x → (s.mem 63).toNat=header → (s.mem (header+11)).toNat=stop →
  8*(loadEnd.degree+1)*Nat.clog 2 (σ+3) ≤ w → At P pc (guard pc yes no) → s.pc=pc →
  ∃ k,k ≤ guardCost ∧ let d:=run P ω s k
    d.pc=(if x < stop then yes else no) ∧
    (∀i,Outside 64 i → i≠54 → i≠58 → d.mem i=s.mem i) ∧ d.input=s.input ∧ d.output=s.output ∧
    (∀i < k,¬IsCompleted P (run P ω s i)) ∧ ∀i ≤ k,(run P ω s i).coinPos=s.coinPos ∧ usedCells (run P ω s i) ≤ usedCells s+↑k

def AdvanceSpec := ∀ (σ w pc root x : ℕ) (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  x+12 < cap σ → (s.mem 23).toNat=x →
  8*(advanceCursor.degree+1)*Nat.clog 2 (σ+3) ≤ w → At P pc (advance pc root) → s.pc=pc →
  ∃ k,k ≤ advanceCost ∧ let d:=run P ω s k
    d.pc=root ∧ (d.mem 23).toNat=x+12 ∧ (∀i,Outside 64 i → i≠23 → d.mem i=s.mem i) ∧ d.input=s.input ∧ d.output=s.output ∧
    (∀i < k,¬IsCompleted P (run P ω s i)) ∧ ∀i ≤ k,(run P ω s i).coinPos=s.coinPos ∧ usedCells (run P ω s i) ≤ usedCells s+↑k

def Spec := GuardSpec ∧ AdvanceSpec
end DynApproxIdx.Main.NativeFringePhaseControl


