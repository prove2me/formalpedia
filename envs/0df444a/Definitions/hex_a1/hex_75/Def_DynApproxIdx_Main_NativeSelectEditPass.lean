-- Prove2me | Definitions.hex_a1.hex_75.Def_DynApproxIdx_Main_NativeSelectEditPass
-- name    : DynApproxIdx_Main_NativeSelectEditPass
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:33:03.081898+00:00
-- url     : https://prove2.me/theorems/a175a34a-4471-5c36-9727-f0ec64585675
-- title:
--   Native guard for the fixed-scale edit directory
-- statement:
--   The controller compares the stored pass ordinal to the limit. On a live row it reads the actual mode tag and branches. The code preserves the high memory and coin cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer
import Definitions.hex_8c.hex_ff.Def_DynApproxIdx_Main_NativeBranchBoundedUnsigned

namespace DynApproxIdx.Main.NativeSelectEditPass
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair

def loadCursor := Cmd.seq (.set 23 (loadWord passCell)) (.set 58 (loadWord (header+5)))
def tagExpr := Expr.load (slotExpr+2)
def loadMode := Cmd.seq (.set 55 tagExpr) (.set 56 (.lit 0))
def guardAt (pc : ℕ) := pc+loadCursor.emit.size
def modeAt (pc : ℕ) := guardAt pc+3
def chooseAt (pc : ℕ) := modeAt pc+loadMode.emit.size
def endAt (pc : ℕ) := chooseAt pc+3

def code (pc half runs exit : ℕ) : Program := loadCursor.emit.code pc ++
  (NativeBranchBoundedUnsigned.code 54 23 58 (modeAt pc) exit ++
    (loadMode.emit.code (modeAt pc) ++ NativeBranchBoundedUnsigned.code 54 56 55 half runs))

def budget := (loadCursor.emit.size+2)*2+(loadMode.emit.size+2)*2+6

def destination (j H half runs exit : ℕ) (r : PassRow) :=
  if j<H then if r.half then half else runs else exit

def Spec := ∀ (σ w pc half runs exit D j H : ℕ) (r : PassRow) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  2 < w → 160 ≤ D → D+5*H < cap σ → 2*j < 2^w → 2*H < 2^w → j < cap σ → H < cap σ →
  (c.mem (header+4)).toNat=D → (c.mem (header+5)).toNat=H → (c.mem passCell).toNat=j →
  (j<H → rowAt (TemporarySideJournal.observe c).mem D j r) →
  8*(loadCursor.degree+1)*Nat.clog 2 (σ+3) ≤ w → 8*(loadMode.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  At P pc (code pc half runs exit) → c.pc=pc →
  ∃ k,k ≤ budget ∧ let d:=run P ω c k
    d.pc=destination j H half runs exit r ∧ (∀i,128 ≤ i → d.mem i=c.mem i) ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i < k,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ k,(run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑k
end DynApproxIdx.Main.NativeSelectEditPass


