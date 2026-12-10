-- Prove2me | Definitions.hex_d2.hex_e9.Def_DynApproxIdx_Main_NativeErrataPayloadRowInput
-- name    : DynApproxIdx_Main_NativeErrataPayloadRowInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:18:59.975269+00:00
-- url     : https://prove2.me/theorems/d2e9b467-b38f-5842-b477-fd402e5e6264
-- title:
--   Read the next physical payload row and advance its packed output cursors
-- statement:
--   The RAM reads the ordered source identifier and key descriptor, sets the physical output addresses, and advances both cursors by the actual number emitted.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_1a.hex_49.Def_DynApproxIdx_Main_NativeErrataDivergenceEntries

namespace DynApproxIdx.Main.NativeErrataPayloadRowInput
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativePublishTerminalCatalog (Entry)
open NativeErrataDivergenceEntries (rowAt vectorAt)

def source := Expr.load (reg 40+Expr.load (reg 38+reg 49))
def prepare := cmds [.set 33 source,.set 41 (reg 51+4*reg 50),.set 42 (reg 52+reg 50),
  .set 43 (reg 53+reg 54*reg 50),.set 44 (reg 54)]
def advance := cmds [.set 50 (reg 50+reg 36),incr 49]
def scratch := ([33,41,42,43,44] : List ℕ).toFinset

structure Input (R ordered table cursor id produced rows links vectors stride : ℕ) (x : Entry) (s : NatState) : Prop where
  low : 128 ≤ ordered ∧ 128 ≤ table
  addresses : ordered+cursor < R ∧ table+id < R
  descriptor : x.key.descriptor < R
  capacity : rowAt rows produced < R ∧ links+produced < R ∧ vectorAt vectors stride produced < R ∧ stride < R
  readRank : s.mem (ordered+cursor)=id
  readEntry : s.mem (table+id)=x.key.descriptor
  regs : s.mem 38=ordered ∧ s.mem 40=table ∧ s.mem 49=cursor ∧ s.mem 50=produced ∧ s.mem 51=rows ∧
    s.mem 52=links ∧ s.mem 53=vectors ∧ s.mem 54=stride

def Spec : Prop :=
  (∀ (R ordered table cursor id produced rows links vectors stride : ℕ) (x : Entry) (s : NatState),
    Input R ordered table cursor id produced rows links vectors stride x s →
    ∃ d,BEval R prepare s 5 d ∧ d.mem 33=x.key.descriptor ∧ d.mem 41=rowAt rows produced ∧
      d.mem 42=links+produced ∧ d.mem 43=vectorAt vectors stride produced ∧ d.mem 44=stride ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉scratch → d.mem j=s.mem j) ∧
  (∀ (R cursor produced added : ℕ) (s : NatState),1 < R → cursor+1 < R → produced+added < R →
    s.mem 49=cursor → s.mem 50=produced → s.mem 36=added →
    ∃ d,BEval R advance s 2 d ∧ d.mem 49=cursor+1 ∧ d.mem 50=produced+added ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠49 → j≠50 → d.mem j=s.mem j) ∧ prepare.room ∧ advance.room
end DynApproxIdx.Main.NativeErrataPayloadRowInput


