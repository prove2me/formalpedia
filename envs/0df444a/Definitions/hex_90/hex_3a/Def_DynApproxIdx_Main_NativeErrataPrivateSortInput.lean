-- Prove2me | Definitions.hex_90.hex_3a.Def_DynApproxIdx_Main_NativeErrataPrivateSortInput
-- name    : DynApproxIdx_Main_NativeErrataPrivateSortInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:49:45.442022+00:00
-- url     : https://prove2.me/theorems/903acec1-2dab-5317-ae0b-b510708e0bf0
-- title:
--   Copy a terminal catalog into its private sorting bank
-- statement:
--   A terminal sorting task receives a private copy of its actual reference span while all shared source pointers remain intact.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_a1.hex_97.Def_DynApproxIdx_Main_NativeErrataLayerRootHeader
import Definitions.hex_fa.hex_75.Def_DynApproxIdx_Main_NativeCopyCatalogReferences

namespace DynApproxIdx.Main.NativeErrataPrivateSortInput
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeNumericFormation (wordsAt)
open NativeErrataTaskStackIO (layout)

def bind := cmds [.set 51 (reg 60),.set 52 (reg 9)]
def program := Cmd.seq NativeErrataLayerRootHeader.program
  (.seq NativeCopyCatalogReferences.program (.seq bind (NativeErrataCallFrame.restore 30 [59,61])))

structure Input (R frame g src dst table base top : ℕ) (refs : List ℕ) (s : NatState) : Prop where
  limits : 128 ≤ frame ∧ frame+99<R ∧ frame+99≤g ∧ g+32<R
  values : ∀j∈[src,dst,table,refs.length,base,top],j<R
  config : wordsAt s.mem (frame+96) [g,src,dst]
  stack : layout base top frame s
  args : s.mem 51=table ∧ s.mem 52=refs.length
  stored : wordsAt s.mem table refs
  words : ∀j∈refs,j<R
  inputs : 128 ≤ table ∧ 128 ≤ src ∧ table+refs.length<R ∧ src+refs.length<R
  disjoint : table+refs.length ≤ src ∨ src+refs.length≤table
  held : ∀j,table≤j → j<table+refs.length → NativeErrataLayerRootHeader.Apart frame g j
  stackAway : frame+35 ≤ src

def Spec : Prop :=
  (∀ (R frame g src dst table base top : ℕ) (refs : List ℕ) (s : NatState),Input R frame g src dst table base top refs s →
    ∃ d,BEval R program s (3*refs.length+26) d ∧ layout base top frame d ∧
      d.mem 51=src ∧ d.mem 52=refs.length ∧ wordsAt d.mem src refs ∧ wordsAt d.mem table refs ∧
      wordsAt d.mem (frame+32) [g,dst] ∧ d.input=s.input ∧ d.output=s.output ∧
      ∀j,128 ≤ j → NativeErrataLayerRootHeader.Apart frame g j → (j < src ∨ src+refs.length≤j) → d.mem j=s.mem j) ∧ program.room
end DynApproxIdx.Main.NativeErrataPrivateSortInput


