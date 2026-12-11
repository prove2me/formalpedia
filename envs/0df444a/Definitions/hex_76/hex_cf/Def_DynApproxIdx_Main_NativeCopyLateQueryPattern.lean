-- Prove2me | Definitions.hex_76.hex_cf.Def_DynApproxIdx_Main_NativeCopyLateQueryPattern
-- name    : DynApproxIdx_Main_NativeCopyLateQueryPattern
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T02:14:02.323098+00:00
-- url     : https://prove2.me/theorems/76cfc286-6242-5cef-9b69-b916361576e1
-- title:
--   Copy the raw pattern on late rejection while retaining the terminal row
-- statement:
--   The native RAM copies the pattern from its high ingress buffer only if the actual top row still has more than one token.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_23.hex_1f.Def_DynApproxIdx_Main_NativeRetainIngressPattern
import Definitions.hex_93.hex_ef.Def_DynApproxIdx_Main_NativeSealQueryParse

namespace DynApproxIdx.Main.NativeCopyLateQueryPattern
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeRetainIngressPattern (stored)
open FixedScaleQueryArena (frame)

def copy := Cmd.seq (NativeErrataCallFrame.save 31 [62]) (.seq NativeRetainIngressPattern.program (NativeErrataCallFrame.restore 31 [62]))
def program := Cmd.seq NativeSealQueryParse.count (Cmd.ifLt 1 (reg 38) copy .skip)
def modified : List ℕ := [8,9,38,60]
def Spec : Prop :=
  (∀ (R U H row pop : ℕ) (pat : List ℕ) (s : NatState),
    NativeRetainIngressPattern.Input R U H pat s →
    128 ≤ row → row+1 < R → pop < R → s.mem 62=row → s.mem (row+1)=pop →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 2+(if 1 < pop then 3*pat.length+7 else 0) ∧ BEval R program s cost d ∧
      (1 < pop → wordsAt d.mem (stored U H) pat) ∧ d.mem 62=row ∧ d.mem 63=frame U H ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j≠38 → pop≤ 1 → d.mem j=s.mem j) ∧
      ∀ j,j∉modified → j≠frame U H+31 → (j < stored U H ∨ stored U H+pat.length ≤ j) → d.mem j=s.mem j) ∧
  program.room
end DynApproxIdx.Main.NativeCopyLateQueryPattern


