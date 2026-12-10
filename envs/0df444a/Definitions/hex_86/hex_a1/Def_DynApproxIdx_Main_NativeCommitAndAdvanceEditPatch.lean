-- Prove2me | Definitions.hex_86.hex_a1.Def_DynApproxIdx_Main_NativeCommitAndAdvanceEditPatch
-- name    : DynApproxIdx_Main_NativeCommitAndAdvanceEditPatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:27:32.211645+00:00
-- url     : https://prove2.me/theorems/86a1b949-4c74-5325-9ec0-e3dfd9e60546
-- title:
--   Commit the current parse row and publish the next change
-- statement:
--   The native program commits the current edited row and advances the pass cursor. It then publishes the saved parent rank, the exact old and new counts and the new patch slab. The published rows remain intact.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_ca.hex_4e.Def_DynApproxIdx_Main_NativeAdvanceEditPatchHeader

namespace DynApproxIdx.Main.NativeCommitAndAdvanceEditPatch
open DynBrooks RangeTree.RAM FixedScaleController DirectoryParseRepair NativePatchWindowLoad NativeNumericFormation
open NativeMeasuredSplice NativeReplacementTree OrderedNameTable MeasuredSequence

def program (mode : Pass) := Cmd.seq (DirectoryParseRepair.program mode) NativeAdvanceEditPatchHeader.advance

def Spec := ∀ (mode : Pass) (a : Arena) (j H D top U q : ℕ) (row : PassRow) (x : Table) (i n : ℕ)
    (width : ℕ→ℕ) (side : ℕ→Bool) (rs : List NativeReplacementTree.Row) (old : Finset ℕ) (s : NatState)
    (rank removed start added : ℕ),
  let x':=splice orderOps x i n (build width side rs)
  let L:=3*H+4
  DirectoryParseRepair.Input mode a j H D top U q row x i n width side rs old s → rs.length ≤ 2*H+1 →
  159 < a.R → rank < a.R → removed < a.R → start < a.R → added < a.R →
  s.mem savedOrigin=rank → s.mem (startField .old+1)=removed → s.mem (startField .new)=start → s.mem (startField .new+1)=added →
  (program mode).room ∧
  ∃ (cost words : ℕ) (u d : NatState) (done : Finset ℕ),BEval a.R (program mode) s cost d ∧ cost ≤ 190000*L^4+4 ∧ words ≤ 2220*L^3 ∧
    DirectoryParseRepair.Output mode a j H D top words row x' old done s u ∧
    d.mem passCell=j+1 ∧ d.mem (header+8)=top+words ∧ d.mem (header+4)=D ∧ d.mem (header+5)=H ∧
    d.mem cutCell=rank ∧ d.mem removeCell=removed ∧ d.mem arrayCell=start ∧ d.mem lengthCell=added ∧
    (∀l r,l<H → rowAt u.mem D l r → rowAt d.mem D l r) ∧
    d.input=s.input ∧ d.output=s.output ∧ (∀i,i≠cutCell → i≠removeCell → i≠arrayCell → i≠lengthCell → d.mem i=u.mem i)
end DynApproxIdx.Main.NativeCommitAndAdvanceEditPatch


