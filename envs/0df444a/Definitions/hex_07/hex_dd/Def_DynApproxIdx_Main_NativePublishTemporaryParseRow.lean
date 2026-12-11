-- Prove2me | Definitions.hex_07.hex_dd.Def_DynApproxIdx_Main_NativePublishTemporaryParseRow
-- name    : DynApproxIdx_Main_NativePublishTemporaryParseRow
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:58:45.269807+00:00
-- url     : https://prove2.me/theorems/07dd7fc2-aac1-5c89-8f4a-7221a0ad97b7
-- title:
--   Publish an actual measured temporary parse-directory row
-- statement:
--   The native routine reads the physical root population, including the empty-root case, and writes the source, count, mode, side and companion words at the selected directory slot.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_f3.hex_eb.Def_DynApproxIdx_Main_NativeRawBasePublish

namespace DynApproxIdx.Main.NativePublishTemporaryParseRow
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open FixedScaleController (PassRow rowAddress rowAt)
open SignatureArena (emitFields)

def modeWord (half : Bool) : Expr := .lit (if half then 1 else 0)
def rowFields (half : Bool) : List Expr := [reg 54,reg 5,modeWord half,reg 46,reg 48]
def program (half : Bool) := Cmd.seq NativeRawBasePublish.measure (emitFields 62 0 (rowFields half))

structure Input (R D j : ℕ) (r : PassRow) (s : NatState) : Prop where
  addr : 128 ≤ rowAddress D j ∧ rowAddress D j+5<R ∧ 160<R
  fields : ∀v∈r.words,v<R
  ready : s.mem 62=rowAddress D j ∧ s.mem 54=r.source ∧ s.mem 46=r.side ∧ s.mem 48=r.companion
  population : (r.source=0 ∧ r.population=0) ∨ (128 ≤ r.source ∧ s.mem (r.source+12)=r.population)

def Spec : Prop :=
  (∀ (R D j : ℕ) (r : PassRow) (s : NatState),Input R D j r s →
    ∃ d,BEval R (program r.half) s 7 d ∧ rowAt d.mem D j r ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀l,l≠5 → (l < rowAddress D j ∨ rowAddress D j+5≤l) → d.mem l=s.mem l) ∧ ∀half,(program half).room
end DynApproxIdx.Main.NativePublishTemporaryParseRow


