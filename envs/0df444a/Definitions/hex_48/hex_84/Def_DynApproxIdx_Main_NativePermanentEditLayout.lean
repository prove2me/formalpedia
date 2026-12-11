-- Prove2me | Definitions.hex_48.hex_84.Def_DynApproxIdx_Main_NativePermanentEditLayout
-- name    : DynApproxIdx_Main_NativePermanentEditLayout
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:02:39.267432+00:00
-- url     : https://prove2.me/theorems/4884a699-5728-578e-8c40-10034f5c7d60
-- title:
--   Bind the permanent update’s physical planes and scratch buffers
-- statement:
--   The native command reads the real arena and pass count, computes the source width, inverse and patch regions, and selects the correct insertion or deletion buffer. The explicit intervals reserve both patch windows and bank storage.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f8.hex_7d.Def_DynApproxIdx_Main_NativeRunLetterEdit
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativePermanentEditLayout
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open FixedScaleController (header setAll)

def start (U H : ℕ) := (96+2*H)*U
def oldMid (U H : ℕ) := start U H+3
def newMid (U H : ℕ) := start U H+U+3
def retained (U H : ℕ) := start U H+2*U
def patches (U H : ℕ) := start U H+3*U
def inverse (U H : ℕ) := start U H+8*U

def measurements := [(40,Expr.load (.lit (header+7))),(41,Expr.load (.lit (header+5))),(42,(96+2*reg 41)*reg 40)]
def pointers := [(47,68*reg 40),(48,reg 42+8*reg 40),(59,reg 42+2*reg 40)]
def putHeader := cmds [
  .store (.lit DualPatchFringes.oldMiddle) (reg 42+3),
  .store (.lit DualPatchFringes.newMiddle) (reg 42+reg 40+3),
  .store (.lit NativeAdvanceEditPatchHeader.patchBase) (reg 42+3*reg 40)]
def select := Cmd.ifLt (reg 4) 1 (.set 58 (reg 42+reg 40+3)) (.set 58 (reg 42+3))
def program := Cmd.seq (setAll measurements) (.seq (setAll pointers) (.seq putHeader select))
def registers : List ℕ := [40,41,42,47,48,58,59]
def headerWrites : List ℕ := [DualPatchFringes.oldMiddle,DualPatchFringes.newMiddle,NativeAdvanceEditPatchHeader.patchBase]

def Image (U H : ℕ) (e : NativeLetterIngress.Edit) (d : NatState) : Prop :=
  d.mem 47=DualPatchFringes.widths U ∧ d.mem 48=inverse U H ∧ d.mem 59=retained U H ∧
  d.mem 58=NativeStartEditDirectory.middle e (oldMid U H) (newMid U H) ∧
  d.mem DualPatchFringes.oldMiddle=oldMid U H ∧ d.mem DualPatchFringes.newMiddle=newMid U H ∧
  d.mem NativeAdvanceEditPatchHeader.patchBase=patches U H

def Spec : Prop :=
  (∀ (R U H : ℕ) (e : NativeLetterIngress.Edit) (s : NatState),
    256 ≤ U → inverse U H+4*U+32 < R → s.mem (header+7)=U → s.mem (header+5)=H → s.mem 4=e.tag →
    ∃ d,BEval R program s 11 d ∧ Image U H e d ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,j∉registers → j∉headerWrites → d.mem j=s.mem j) ∧
  program.room ∧
  ∀ (U H : ℕ),256 ≤ U →
    DualPatchFringes.widths U+U ≤ DualPatchFringes.scratch U ∧
    DualPatchFringes.scratch U+67 ≤ oldMid U H-3 ∧ (70+2*H)*U ≤ oldMid U H-3 ∧
    oldMid U H-3+U ≤ newMid U H-3 ∧ newMid U H-3+U ≤ retained U H ∧ retained U H+6 ≤ patches U H ∧
    patches U H+4*U ≤ inverse U H
end DynApproxIdx.Main.NativePermanentEditLayout


