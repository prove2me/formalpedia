-- Prove2me | Definitions.hex_12.hex_92.Def_DynApproxIdx_Main_NativeRawSnapshot
-- name    : DynApproxIdx_Main_NativeRawSnapshot
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:32:52.098813+00:00
-- url     : https://prove2.me/theorems/12921f56-c4ce-55ed-a65d-28f360b85dcd
-- title:
--   Materialize text letters from the live tree into a contiguous RAM array
-- statement:
--   The RAM reads the original letter at each ordinal, preserving the text tree and inverse vocabulary while it fills the raw fallback buffer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_3d.hex_24.Def_DynApproxIdx_Main_NativeLetterIngress

namespace DynApproxIdx.Main.NativeRawSnapshot
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLetterIngress SignatureArena NumericParsePass NativeNumericFormation

def prepare := Cmd.seq (.set 38 (reg 40)) (.set 39 (reg 3))
def store := Cmd.store (reg 17+reg 3) (reg 46)
def step := Cmd.seq (.seq prepare rawOrdinal) (.seq store (incr 3))
def loop := Cmd.whileLt (reg 3) (reg 2) step
def program := Cmd.seq (.set 3 0) loop
def work (x : Option Bin) (n : ℕ) := (4*treeDepth x+8)*n+2

structure Source (R B top root inv dst : ℕ) (x : Option Bin) (names : List ParseSymbol) (T : List ℕ)
    (s : NatState) : Prop where
  ceiling : top ≤ dst
  inverseLow : 128 ≤ inv
  inverseHigh : inv+names.length ≤ dst
  imageLow : 128 ≤ dst
  imageHigh : dst+T.length < R
  tree : rootAt B R top s root x
  spellsText : spells names ((entries x).map Prod.snd) (T.map ParseSymbol.letter)
  inverse : inverseAt inv s.mem names
  letters : ∀j∈T,j < R
  ptr : s.mem 40=root
  invReg : s.mem 48=inv
  image : s.mem 17=dst
  len : s.mem 2=T.length

def scratch := ([3,38,39,46,56] : List ℕ).toFinset

def Natural : Prop :=
  (∀ (R B top root inv dst : ℕ) (x : Option Bin) (names : List ParseSymbol) (T : List ℕ) (s : NatState),
    Source R B top root inv dst x names T s →
    ∃ (i : ℕ) (d : NatState), i ≤ work x T.length ∧ BEval R program s i d ∧ wordsAt d.mem dst T ∧
      d.input=s.input ∧ d.output=s.output ∧
      (∀j,j ∉ scratch → (j < dst ∨ dst+T.length ≤ j) → d.mem j=s.mem j) ∧ Source R B top root inv dst x names T d) ∧
  program.room
end DynApproxIdx.Main.NativeRawSnapshot


