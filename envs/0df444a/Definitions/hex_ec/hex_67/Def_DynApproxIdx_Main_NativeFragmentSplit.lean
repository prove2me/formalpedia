-- Prove2me | Definitions.hex_ec.hex_67.Def_DynApproxIdx_Main_NativeFragmentSplit
-- name    : DynApproxIdx_Main_NativeFragmentSplit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:24:14.567096+00:00
-- url     : https://prove2.me/theorems/ec673529-6298-50db-bd4c-bfd91b29454f
-- title:
--   Read both intrinsic boundaries of a compressed literal slice
-- statement:
--   Consider a slice [l,r) of a persistent compressed parse row under its next run or half-compression pass. The native program returns the two canonical boundary symbols and their arities, even when both endpoint reads touch the same run, and an in-bounds parent-row interval equal to the compressed interior. It uses at most 192(h+1)+51 abstract instructions for a source tree of height h, leaving input, output, and unrelated storage intact.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 4–5 and 9: identifying canonical fragment arms and comparing indexed literal slices along a parse.

import Definitions.hex_92.hex_26.Def_DynApproxIdx_Main_NativeFragmentEndpoint

namespace DynApproxIdx.Main.NativeFragmentSplit
open NativeFragmentEndpoint NativeParseInfo NativeContextRead NativeNumericFormation SignatureArena RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def assigns : List (ℕ×Expr) → Cmd
  | [] => .skip
  | (r,e)::cs => .seq (.set r e) (assigns cs)

def emin (a b:Expr) := Expr.bin .min a b
def trimName (r:ℕ) := emin 1 (reg r)*reg 47

def saveLeft := assigns [(51,emin (reg 50-reg 45) (reg 48)),(52,trimName 51),(53,reg 49),
  (54,reg 45),(45,reg 50)]
def saveRight := assigns [(55,emin (reg 50-reg 54-reg 51) (reg 48)),(56,trimName 55),
  (57,emin (reg 53) (reg 49)),(58,reg 49)]

/-- The input cuts are registers 45 and 50. Both paths use the same persistent
row root (44) and scratch summary record (37). The result carries the normalized
pair (arity, ID) for each side in 51,52 and 55,56 and the next interval in
57,58. A spent interior is assigned an empty in-bounds interval. -/
def program (mode:Pass) := Cmd.seq (withEmpty mode false) (.seq saveLeft (.seq (withEmpty mode true) saveRight))
def scratch := NativeFragmentEndpoint.scratch ∪ ([45,51,52,53,54,55,56,57,58]:List ℕ).toFinset

def Specification : Prop :=
  (∀ (op:FragmentPass) (R C q p l r:ℕ) (decode:ℕ→ParseSymbol) (name:ParseSymbol→ℕ)
      (t:Option Bin) (s:NatState),
    let xs:=words decode t;let raw:=layerSlice xs l r;let split:=fragmentCut op raw
    let x:=lookupLeftCut op xs l;let y:=lookupRightCut op xs r
    128 ≤ q → q+19<R → l≤r → r≤xs.length → s.mem 36=C → s.mem 37=q → s.mem 44=p →
    s.mem 45=l → s.mem 50=r → s.mem 46=xs.length → Frontier R C q op decode name s.mem p t →
    ∃ (cost:ℕ) (d:NatState), cost ≤ 192*(depth t+1)+51 ∧ BEval R (program (kind op)) s cost d ∧
      (d.mem 52,d.mem 51)=nameWord name split.left ∧ (d.mem 56,d.mem 55)=nameWord name split.right ∧
      d.mem 57=min x y ∧ d.mem 58=y ∧ d.mem 57≤d.mem 58 ∧ d.mem 58≤(op.apply xs).length ∧
      layerSlice (op.apply xs) (d.mem 57) (d.mem 58)=retainedFragment op raw ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀j,j∉scratch → (j<q+10 ∨ q+19≤j) → d.mem j=s.mem j) ∧ ∀ mode,(program mode).room

end DynApproxIdx.Main.NativeFragmentSplit


