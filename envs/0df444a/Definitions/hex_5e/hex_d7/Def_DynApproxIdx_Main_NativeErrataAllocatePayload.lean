-- Prove2me | Definitions.hex_5e.hex_d7.Def_DynApproxIdx_Main_NativeErrataAllocatePayload
-- name    : DynApproxIdx_Main_NativeErrataAllocatePayload
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:37:43.085392+00:00
-- url     : https://prove2.me/theorems/5ed7a106-0095-545c-ae2d-0bf71a0e7f67
-- title:
--   Allocate the packed task payload slabs from the actual arena cursor
-- statement:
--   Computes disjoint row, reference and slice vector regions with capacity for three outputs per input row and updates the physical high-water cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_e5.hex_79.Def_DynApproxIdx_Main_NativeErrataPayloadInvoke
import Definitions.hex_bd.hex_b6.Def_DynApproxIdx_Main_NativeErrataReserveWords

namespace DynApproxIdx.Main.NativeErrataAllocatePayload
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)
open NativeErrataPayloadInvoke (Header)
open NativeErrataCallFrame (address)

def take (offset : ℕ) := Expr.load (NativeErrataCallFrame.address offset)
def put (offset : ℕ) (e : Expr) := Cmd.store (NativeErrataCallFrame.address offset) e

def rows (start : ℕ) := start
def links (start n : ℕ) := start+12*n
def vectors (start n : ℕ) := start+15*n
def limit (start n stride : ℕ) := vectors start n+3*n*stride

def program := cmds [.set 60 (take 52),.set 54 (take 19),.set 55 (3*reg 9),
  .set 53 (reg 60+4*reg 55),.set 56 (reg 53+reg 55),put 16 (reg 60),put 17 (reg 53),put 18 (reg 56),
  put 20 0,put 52 (reg 56+reg 55*reg 54)]

def scratch := ([53,54,55,56,60] : List ℕ).toFinset

def Allocated (h : Header) (start n : ℕ) : Header :=
  { h with rows:=rows start,links:=links start n,vectors:=vectors start n,written:=0 }

def Spec : Prop :=
  (∀ (R frame start n : ℕ) (h : Header) (s : NatState),
    128 ≤ frame → frame+53 < R → frame+53 ≤ start → limit start n h.stride < R → h.stride < R →
    s.mem 63=frame → s.mem 9=n → s.mem (frame+52)=start → wordsAt s.mem (frame+12) h.words →
    ∃ d,BEval R program s 10 d ∧ wordsAt d.mem (frame+12) (Allocated h start n).words ∧
      d.mem (frame+52)=limit start n h.stride ∧ d.mem 63=frame ∧ d.mem 9=n ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j∉scratch → j≠frame+16 → j≠frame+17 → j≠frame+18 → j≠frame+20 → j≠frame+52 → d.mem j=s.mem j) ∧
  program.room
end DynApproxIdx.Main.NativeErrataAllocatePayload


