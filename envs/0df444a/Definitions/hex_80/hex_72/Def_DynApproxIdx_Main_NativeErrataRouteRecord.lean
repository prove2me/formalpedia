-- Prove2me | Definitions.hex_80.hex_72.Def_DynApproxIdx_Main_NativeErrataRouteRecord
-- name    : DynApproxIdx_Main_NativeErrataRouteRecord
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T01:20:18.283252+00:00
-- url     : https://prove2.me/theorems/807232e8-c458-5968-b68e-e5431a7e980a
-- title:
--   Read the native catalog record for a routing answer
-- statement:
--   The word RAM retrieves the retained lower, equal, and upper route data using the actual terminal node address.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_37.hex_2e.Def_DynApproxIdx_Main_NativeErrataCatalogLink
import Definitions.hex_8b.hex_31.Def_DynApproxIdx_Main_NativeErrataRouting

namespace DynApproxIdx.Main.NativeErrataRouteRecord
open DynBrooks RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open GroupRouting (Route)
open NativeNumericFormation (wordsAt)

structure Record where
  lowerBase : ℕ
  lowerCount : ℕ
  matchBase : ℕ
  upperBase : ℕ
  upperCount : ℕ

def Record.words (a : Record) := [a.lowerBase,a.lowerCount,a.matchBase,a.upperBase,a.upperCount]
def row (dir i : ℕ) := dir+5*i
def address := reg 15+5*((reg 8-reg 14)/4)
def slots := [16,17,18,19,20]
def bind := Cmd.seq (.set 32 (reg 63)) (.set 63 address)
def program := Cmd.seq bind (.seq (NativeErrataCallFrame.restore 0 slots) (.set 63 (reg 32)))
def regs := slots++[32]

def Spec : Prop :=
  (∀ (R base dir nodeCount rank : ℕ) (s : NatState) (data : Record),
    128 ≤ dir → base+4*nodeCount<R → dir+5*nodeCount<R → rank<nodeCount →
    s.mem 8=base+4*rank → s.mem 14=base → s.mem 15=dir → s.mem 63<R →
    wordsAt s.mem (row dir rank) data.words → (∀v∈data.words,v<R) →
    ∃ d,BEval R program s 8 d ∧ slots.map d.mem=data.words ∧ d.mem 63=s.mem 63 ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀i,i∉regs → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeErrataRouteRecord


