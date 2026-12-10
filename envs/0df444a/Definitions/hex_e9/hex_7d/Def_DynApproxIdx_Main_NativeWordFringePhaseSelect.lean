-- Prove2me | Definitions.hex_e9.hex_7d.Def_DynApproxIdx_Main_NativeWordFringePhaseSelect
-- name    : DynApproxIdx_Main_NativeWordFringePhaseSelect
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:14:22.997177+00:00
-- url     : https://prove2.me/theorems/e97d92fe-4a38-50ff-9dfc-e7550190a576
-- title:
--   Physical directory row reader and pass selector
-- statement:
--   Read the extended directory entry without consuming a coin, prepare both fringe pointers and the cache addresses, and branch to the mode encoded in the row.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_b1.hex_fd.Def_DynApproxIdx_Main_NativeFringePhaseRow
import Definitions.hex_8c.hex_ff.Def_DynApproxIdx_Main_NativeBranchBoundedUnsigned

namespace DynApproxIdx.Main.NativeWordFringePhaseSelect
open DynBrooks RangeTree.RAM TemporarySideJournal NativeFringeLayerController

open SignatureArena (cell pointer)

def loadTag := Cmd.seq (.set 55 (cell 23 0)) (.set 56 (.lit 0))
def setupCmd := Cmd.seq NativeFringePhaseRow.prepare loadTag
def branchAt (pc : ℕ) := pc+setupCmd.emit.size
def code (pc half run : ℕ) : Program := setupCmd.emit.code pc ++ NativeBranchBoundedUnsigned.code 54 56 55 half run

def destination (mode : NativeNumericFormation.Pass) (half run : ℕ) :=
  match mode with | .runs => run | .pairs => half

def budget := (setupCmd.emit.size+2)*23+3

def Frame (C : NativeFringeDirectoryWalk.Context) (s d : NatState) := ∀i,Outside 64 i → i≠54 → i≠55 → i≠56 →
  i∉NativeFringeDirectory.changed → i≠C.header+1 → i≠C.header+5 → i≠C.header+6 →
  (i < C.header+13 ∨ C.header+17 ≤ i) → d.mem i=s.mem i

def Spec := ∀ (σ w pc half run p : ℕ) (C : NativeFringeDirectoryWalk.Context) (a : NativeFringePhaseRow.Row)
    (j : Layer) (P : Program) (ω : ℕ→BitVec w) (s : Config w),
  2 < w → NativeFringePhaseRow.Ready (cap σ) C p a j (observe s) →
  8*(setupCmd.degree+1)*Nat.clog 2 (σ+3) ≤ w → At P pc (code pc half run) → s.pc=pc →
  ∃ k,k ≤ budget ∧ let d:=DynBrooks.run P ω s k
    d.pc=destination a.directory.mode half run ∧
    NativeFringePhaseRow.Prepared C p a j (observe d) ∧ Frame C (observe s) (observe d) ∧
    d.input=s.input ∧ d.output=s.output ∧ (∀i < k,¬IsCompleted P (DynBrooks.run P ω s i)) ∧ ∀i ≤ k,
      (DynBrooks.run P ω s i).coinPos=s.coinPos ∧ usedCells (DynBrooks.run P ω s i) ≤ usedCells s+↑k
end DynApproxIdx.Main.NativeWordFringePhaseSelect


