-- Prove2me | Definitions.hex_18.hex_af.Def_DynApproxIdx_Main_NativeEmittedSidePackets
-- name    : DynApproxIdx_Main_NativeEmittedSidePackets
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:23:19.31046+00:00
-- url     : https://prove2.me/theorems/18afe9da-b6c7-5a3c-917b-7e515a8fb260
-- title:
--   Copy measured patch identifiers into the side sampler
-- statement:
--   The physical loop reads the ID from each six-word descriptor and writes it to the first word of the corresponding sampler packet. The output respects the original descriptor order, preserves the source and consumes no coin.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativeEmittedSidePackets
open DynBrooks RangeTree.RAM SignatureArena NativeSubstringPassInput
open RangeTree.RAM.Expr (reg)

def step := Cmd.seq (.set 54 (cell 30 5)) (.seq (.store (reg 35) (reg 54))
  (.seq (.set 30 (reg 30+6)) (.set 35 (reg 35+3))))
def program := Cmd.whileLt (reg 30) (reg 29) step
def changed : Finset ℕ := {30,35,54}

def AtIds (m : ℕ→ℕ) (cursor : ℕ) (ids : List ℕ) := ∀i,i < ids.length → m (cursor+3*i)=ids[i]!

def Spec := (∀ (R src dst : ℕ) (ids : List ℕ) (s : NatState),
  128 ≤ src → 128 ≤ dst → src+6*ids.length < R → dst+3*ids.length < R →
  (src+6*ids.length ≤ dst ∨ dst+3*ids.length ≤ src) → (∀i∈ids,i < R) →
  s.mem 30=src → s.mem 29=src+6*ids.length → s.mem 35=dst → Handles s.mem src ids →
  ∃ d,BEval R program s (5*ids.length+1) d ∧ d.mem 30=src+6*ids.length ∧ d.mem 35=dst+3*ids.length ∧ AtIds d.mem dst ids ∧
    d.input=s.input ∧ d.output=s.output ∧ ∀i,i∉changed → (i < dst ∨ dst+3*ids.length ≤ i) → d.mem i=s.mem i) ∧ program.room
end DynApproxIdx.Main.NativeEmittedSidePackets


