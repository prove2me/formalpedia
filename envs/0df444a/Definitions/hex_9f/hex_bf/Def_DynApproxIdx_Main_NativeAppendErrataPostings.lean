-- Prove2me | Definitions.hex_9f.hex_bf.Def_DynApproxIdx_Main_NativeAppendErrataPostings
-- name    : DynApproxIdx_Main_NativeAppendErrataPostings
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T20:32:44.769203+00:00
-- url     : https://prove2.me/theorems/9fbfb4be-6fb5-53f8-b04b-bf0875432166
-- title:
--   Append owner postings at their global prepared catalog coordinates
-- statement:
--   Read the actual owner array at local ranks while posting absolute coordinates after the already materialized prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_72.hex_a4.Def_DynApproxIdx_Main_AnchorTerminalPostings

namespace DynApproxIdx.Main.NativeAppendErrataPostings
open RangeTree.RAM RangeTableArenas AnchorCartesianRows AnchorTerminalPostings IndexedErrata
open RangeTree.RAM.Expr (reg)
open ErrataBuckets (Entry)

def owner := physical (reg 38) (128+(reg 42-reg 45))
def row := cmds [.set 41 (.load owner),incr 42,push]
def program := Cmd.whileLt (reg 42) (reg 39) row

def Spec : Prop :=
  (∀ (R base origin side domain input offset : ℕ) (entries : List Entry) (p : ℕ→List ℕ) (s : NatState),
    prefixLists base origin side domain s p → catalog s base input (entries.map Prod.fst) →
    (∀e∈entries,e.1 < domain) → (∀i < domain,(p i).length ≤ offset) →
    s.mem 59=base → s.mem 49=origin → s.mem 40=side → s.mem 38=input →
    s.mem 39=offset+entries.length → s.mem 42=offset → s.mem 45=offset →
    offset+entries.length < R → base < R → origin < R → side < R → domain ≤ R → input < R → 128 < R →
    (∀i < domain,handle origin i side < R) → (∀i < domain,input≠handle origin i side) →
    ∃ d,BEval R program s (7*entries.length+1) d ∧
      prefixLists base origin side domain d (fun i=>p i++positions i offset entries) ∧
      d.mem 42=offset+entries.length ∧ d.mem 45=offset ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀ j,j≠41 → j≠42 → j≠43 → j≠44 → outside base origin side domain j → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeAppendErrataPostings


