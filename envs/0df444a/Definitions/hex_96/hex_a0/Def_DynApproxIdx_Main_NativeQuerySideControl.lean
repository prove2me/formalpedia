-- Prove2me | Definitions.hex_96.hex_a0.Def_DynApproxIdx_Main_NativeQuerySideControl
-- name    : DynApproxIdx_Main_NativeQuerySideControl
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:03:35.370761+00:00
-- url     : https://prove2.me/theorems/96a0193a-a4d0-502f-b076-3a4f7997523c
-- title:
--   Preserve the live parse controls around query-side sampling
-- statement:
--   The native commands save the newly interned descriptor bounds and dictionary state, load the actual side packet arguments, and restore the parse state with the advanced journal cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_b7.hex_8e.Def_DynApproxIdx_Main_NativeEmittedQuerySides
import Definitions.hex_f6.hex_c8.Def_DynApproxIdx_Main_NativeErrataCallFrame

namespace DynApproxIdx.Main.NativeQuerySideControl
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)

def saved : List ℕ := [61,59,6,50]
def request : List ℕ := [40,41,42,43,35,59,60]
def prepare := Cmd.seq (NativeErrataCallFrame.save 6 saved)
  (.seq (.set 30 (reg 61)) (.seq (.set 29 (reg 59))
    (.seq (NativeErrataCallFrame.restore 10 request) (.set 57 (reg 35)))))
def finish := Cmd.seq (NativeErrataCallFrame.save 16 [60]) (NativeErrataCallFrame.restore 6 saved)

def Spec : Prop :=
  (∀ (R frame : ℕ) (controls values : List ℕ) (s : NatState),
    128 ≤ frame → frame+17<R → s.mem 63=frame → saved.map s.mem=controls →
    values.length=7 → (∀v∈controls++values,v<R) → wordsAt s.mem (frame+10) values →
    ∃ d,BEval R prepare s 14 d ∧ d.mem 63=frame ∧ wordsAt d.mem (frame+6) controls ∧
      request.map d.mem=values ∧ d.mem 30=controls[0]! ∧ d.mem 29=controls[1]! ∧ d.mem 57=values[4]! ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,128 ≤ j → (j < frame+6 ∨ frame+10≤j) → d.mem j=s.mem j)) ∧
  (∀ (R frame journal : ℕ) (controls : List ℕ) (s : NatState),
    128 ≤ frame → frame+17<R → s.mem 63=frame → s.mem 60=journal → journal<R →
    controls.length=4 → (∀v∈controls,v<R) → wordsAt s.mem (frame+6) controls →
    ∃ d,BEval R finish s 5 d ∧ d.mem 63=frame ∧ d.mem (frame+16)=journal ∧ saved.map d.mem=controls ∧
      d.input=s.input ∧ d.output=s.output ∧ (∀j,128 ≤ j → j≠frame+16 → d.mem j=s.mem j)) ∧
  prepare.room ∧ finish.room
end DynApproxIdx.Main.NativeQuerySideControl


