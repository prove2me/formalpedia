-- Prove2me | Definitions.hex_5e.hex_cf.Def_DynApproxIdx_Main_NativePatchWindowCommit
-- name    : DynApproxIdx_Main_NativePatchWindowCommit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:20:13.007408+00:00
-- url     : https://prove2.me/theorems/5ecf2117-dbdb-5a99-927e-b7f9a5246366
-- title:
--   Publish a physical patch emission result
-- statement:
--   The physical publication stores the output slab address, its exact descriptor count and the updated persistent dictionary control state. The other words are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_cc.hex_95.Def_DynApproxIdx_Main_NativePatchWindowLoad

namespace DynApproxIdx.Main.NativePatchWindowCommit
open DynBrooks RangeTree.RAM FixedScaleController NativePatchWindowLoad
open RangeTree.RAM.Expr (reg)

def countOut : Expr := (reg 59-reg 61)/6
def topField := header+8
def rootField := header+9
def program (which : Window) := Cmd.seq (.store (.lit topField) (reg 6))
  (.seq (.store (.lit rootField) (reg 50))
    (.seq (.store (.lit (startField which)) (reg 61)) (.store (.lit (startField which+1)) countOut)))

def Spec := (∀ (R top root start last n : ℕ) (which : Window) (s : NatState),
  157 < R → top < R → root < R → last < R → start+6*n=last →
  s.mem 6=top → s.mem 50=root → s.mem 61=start → s.mem 59=last →
  ∃ d,BEval R (program which) s 4 d ∧ d.mem topField=top ∧ d.mem rootField=root ∧ d.mem (startField which)=start ∧
    d.mem (startField which+1)=n ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀i,i≠topField → i≠rootField → i≠startField which → i≠startField which+1 → d.mem i=s.mem i) ∧ ∀which,(program which).room
end DynApproxIdx.Main.NativePatchWindowCommit


