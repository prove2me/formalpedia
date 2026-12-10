-- Prove2me | Definitions.hex_a8.hex_6f.Def_DynApproxIdx_Main_NativeSubstringPassInput
-- name    : DynApproxIdx_Main_NativeSubstringPassInput
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T15:19:49.13868+00:00
-- url     : https://prove2.me/theorems/a86fb6df-cdb1-504d-bee4-cb50080867e8
-- title:
--   Pass-specific compact fringe-buffer assembly
-- statement:
--   The RAM reads the canonical name at the end of each stored six-word record, inserts the two optional boundary symbols in their proper order, and builds the exact input expected by the next run or half pass. A run pass receives full endpoint multiplicities. A half pass receives partition bits from the name table. The construction takes at most six steps per compact item plus four, including empty fringes and absent endpoints.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-fringe substring views and shared run and half passes.

import Definitions.hex_c0.hex_ae.Def_DynApproxIdx_Main_NativeWeightedSubstringPass

namespace DynApproxIdx.Main.NativeSubstringPassInput
open NumericParsePass NativeNumericFormation NativeNumericBatch NativeWeightedRunFormation NativeInternedParsePass SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

abbrev Packet := ℕ × ℕ
abbrev EndRow := Option Packet
def units (xs : List ℕ) := xs.map fun i => (i,1)
def blocks (a b : List ℕ) (l r : EndRow) := units a ++ l.toList ++ r.toList ++ units b
def flag (side : ℕ→Bool) (x : ℕ) : ℕ := if side x then 1 else 0
def payload (mode : Pass) (w : ℕ→ℕ) (side : ℕ→Bool) (b : Packet) :=
  [b.1,w b.1,match mode with | .runs => b.2 | .pairs => flag side b.1]
def data (mode : Pass) (w : ℕ→ℕ) (side : ℕ→Bool) (bs : List Packet) := bs.flatMap (payload mode w side)
def slot (r : ℕ) (id : Expr) := Expr.load (reg r+id)
def emitOne (mode : Pass) (id n : Expr) :=
  let field := match mode with | .runs => n | .pairs => slot 46 id
  Cmd.seq (emitFields 35 0 [id,slot 47 id,field]) (.set 35 (reg 35+3))
def copyPart (mode : Pass) (rd lim : ℕ) := Cmd.whileLt (reg rd) (reg lim)
  (.seq (emitOne mode (cell rd 5) 1) (.set rd (reg rd+6)))
def copyEnd (mode : Pass) (id n : ℕ) := Cmd.ifLt 0 (reg n) (emitOne mode (reg id-1) (reg n)) .skip
def program (mode : Pass) := Cmd.seq (copyPart mode 30 29) (.seq (copyEnd mode 52 51) (.seq (copyEnd mode 56 55) (copyPart mode 33 32)))

def Handles (mem : ℕ→ℕ) (p : ℕ) : List ℕ→Prop
  | [] => True
  | x::xs => mem (p+5)=x ∧ Handles mem (p+6) xs
def EndRegs (s : NatState) (id n : ℕ) : EndRow → Prop
  | none => s.mem n=0
  | some (x,m) => s.mem id=x+1 ∧ s.mem n=m ∧ 0 < m
structure Plan where
  radix : ℕ
  widthBase : ℕ
  sideBase : ℕ
  leftBase : ℕ
  rightBase : ℕ
  dst : ℕ
  leftIds : List ℕ
  rightIds : List ℕ
  leftEnd : EndRow
  rightEnd : EndRow

def Plan.items (p : Plan) := blocks p.leftIds p.rightIds p.leftEnd p.rightEnd
def Plan.good (p : Plan) (R : ℕ) (w : ℕ→ℕ) :=
  128 ≤ p.widthBase ∧ p.widthBase+p.radix≤p.dst ∧ 128 ≤ p.sideBase ∧ p.sideBase+p.radix≤p.dst ∧
  128 ≤ p.leftBase ∧ p.leftBase+6*p.leftIds.length≤p.dst ∧ 128 ≤ p.rightBase ∧ p.rightBase+6*p.rightIds.length≤p.dst ∧
  p.dst+3*p.items.length<R ∧ ∀b∈p.items,b.1<p.radix ∧ w b.1<R ∧ b.2<R

def Plan.ready (p : Plan) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState) :=
  s.mem 47=p.widthBase ∧ s.mem 46=p.sideBase ∧ s.mem 30=p.leftBase ∧ s.mem 29=p.leftBase+6*p.leftIds.length ∧
  s.mem 33=p.rightBase ∧ s.mem 32=p.rightBase+6*p.rightIds.length ∧ s.mem 35=p.dst ∧
  Handles s.mem p.leftBase p.leftIds ∧ Handles s.mem p.rightBase p.rightIds ∧ EndRegs s 52 51 p.leftEnd ∧ EndRegs s 56 55 p.rightEnd ∧
  ∀b∈p.items,s.mem (p.widthBase+b.1)=w b.1 ∧ s.mem (p.sideBase+b.1)=flag side b.1

def Result (mode : Pass) (R : ℕ) (p : Plan) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState) :=
  ∃ (cost : ℕ) (d : NatState),cost≤6*p.items.length+4 ∧ BEval R (program mode) s cost d ∧
    d.mem 35=p.dst+3*p.items.length ∧ wordsAt d.mem p.dst (data mode w side p.items) ∧ d.input=s.input ∧ d.output=s.output ∧
    ∀j,j∉({30,33,35} : Finset ℕ) → (j<p.dst ∨ p.dst+3*p.items.length≤j) → d.mem j=s.mem j

def InputSpec :=
  (∀ (mode : Pass) (R : ℕ) (p : Plan) (w : ℕ→ℕ) (side : ℕ→Bool) (s : NatState),
    p.good R w → p.ready w side s → Result mode R p w side s) ∧ (∀ mode,(program mode).room) ∧
  (∀ w side bs,data .runs w side bs=blockWords w bs ∧ data .pairs w side bs=source w side (bs.map Prod.fst)) ∧
  ∀ w t rs mem pos,wordsAt mem pos (named w t rs) → Handles mem pos (pack t rs).1
end DynApproxIdx.Main.NativeSubstringPassInput


