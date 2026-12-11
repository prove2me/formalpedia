-- Prove2me | Definitions.hex_15.hex_09.Def_DynApproxIdx_Main_NativeReadFrozenOrdinal
-- name    : DynApproxIdx_Main_NativeReadFrozenOrdinal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:32:21.61237+00:00
-- url     : https://prove2.me/theorems/1509a65f-0ab6-5d44-a856-d2cf13d8d28c
-- title:
--   Read an exact frozen anchor by immutable ordinal
-- statement:
--   The native measured traversal returns the current coordinate and liveness of a specified slot while preserving the original frozen image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_54.hex_cc.Def_DynApproxIdx_Main_NativePersistentIntern
import Definitions.hex_5d.hex_8b.Def_DynApproxIdx_Main_NativeFrozenDirectoryEdit
import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main.NativeReadFrozenOrdinal
open DynBrooks RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open MeasuredAnchorRAMLookup (stored encode gapPayload height)
open FrozenAnchorCoordinates (Node operations readTree)

def readFields := Cmd.seq (.set 53 (Expr.load (reg 50+4)))
  (.seq (.set 54 (Expr.load (reg 50+5))) (.set 53 (reg 52+reg 53)))
def locator := MeasuredAnchorRAMLookup.program .rows .letters
def program := Cmd.seq locator readFields
def tailAt (pc : ℕ) := pc+locator.emit.size
def endAt (pc : ℕ) := tailAt pc+readFields.emit.size

def Spec : Prop :=
  ∀ (σ w h root rank pc : ℕ) (node : Node) (P : Program) (η : ℕ→BitVec w) (c : Config w),
    MeasuredSequence.Good operations h node →
    stored (cap σ) (SignatureArena.observe c).mem root (encode gapPayload node) →
    (c.mem 50).toNat=root → (c.mem 51).toNat=rank → rank<cap σ →
    8*(locator.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    8*(readFields.degree+1)*Nat.clog 2 (σ+3) ≤ w →
    c.pc=pc → At P pc (program.emit.code pc) →
    ∃ (cost : ℕ),cost ≤ (locator.emit.size+2)*(10*h+2)+(readFields.emit.size+2)*3 ∧ let d:=run P η c cost
      d.pc=endAt pc ∧ (d.mem 53).toNat=(readTree 0 rank node).1.1 ∧
      (d.mem 54).toNat=(if (readTree 0 rank node).1.2 then 1 else 0) ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀i,Outside 64 i → i∉([50,51,52,53,54] : List ℕ) → d.mem i=c.mem i) ∧
      (∀j<cost,¬IsCompleted P (run P η c j)) ∧ ∀j≤cost,(run P η c j).coinPos=c.coinPos
end DynApproxIdx.Main.NativeReadFrozenOrdinal


