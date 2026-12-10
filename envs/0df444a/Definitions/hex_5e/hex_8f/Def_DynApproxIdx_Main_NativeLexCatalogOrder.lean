-- Prove2me | Definitions.hex_5e.hex_8f.Def_DynApproxIdx_Main_NativeLexCatalogOrder
-- name    : DynApproxIdx_Main_NativeLexCatalogOrder
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:30:58.802837+00:00
-- url     : https://prove2.me/theorems/5e8f1dbc-ec17-5ff5-b358-c0d22010aeef
-- title:
--   Compare two physical catalog references in lexicographic order
-- statement:
--   The RAM reads the descriptor pointers at the current cursors and uses the persistent slice comparator. It returns the lexicographic order and longest common prefix without expanding the keys to raw words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact terminal errata catalog construction.

import Definitions.hex_a1.hex_02.Def_DynApproxIdx_Main_CatalogComparisonTrace

namespace DynApproxIdx.Main.NativeLexCatalogOrder
open RangeTree.RAM NativeCatalogSlice NativeRopePrefix NativeNumericFormation
open RangeTree.RAM.Expr (reg)

structure Key where
  descriptor : ℕ
  vector : ℕ
  slices : List Slice

def Key.text (back : Bool) (x : Key) := word back x.slices
def Key.words (back : Bool) (x : Key) := [x.vector,x.slices.length,(x.text back).length]
def copyKey (r j : ℕ) : Expr := .load (.load (reg r)+.lit j)
def setup := cmds [put 0 (copyKey 60 0),put 1 (copyKey 60 1),put 2 (copyKey 61 0),put 3 (copyKey 61 1),put 11 (copyKey 60 2)]
def program (back : Bool) := Cmd.seq setup (NativeRopePrefix.run back false)

def writes (g : ℕ) : Finset ℕ := {g,g+1,g+2,g+3,g+11}
def Safe (R g l r : ℕ) (x y : Key) := 128 ≤ g ∧ g+12<R ∧ 128 ≤ l ∧ l<R ∧ 128 ≤ r ∧ r<R ∧
  128 ≤ x.descriptor ∧ x.descriptor+3<R ∧ 128 ≤ y.descriptor ∧ y.descriptor+3<R ∧
  l∉writes g ∧ r∉writes g ∧ (∀i < 3,x.descriptor+i∉writes g ∧ y.descriptor+i∉writes g)

def Input (back : Bool) (R g l r : ℕ) (x y : Key) (s : NatState) : Prop :=
  Safe R g l r x y ∧ s.mem 6=g ∧ s.mem 60=l ∧ s.mem 61=r ∧ s.mem l=x.descriptor ∧ s.mem r=y.descriptor ∧
  wordsAt s.mem x.descriptor (x.words back) ∧ wordsAt s.mem y.descriptor (y.words back) ∧
  (∀v∈x.words back,v<R) ∧ (∀v∈y.words back,v<R)

def Prepared (back : Bool) (g : ℕ) (x y : Key) (s d : NatState) : Prop :=
  d.mem (g+0)=x.vector ∧ d.mem (g+1)=x.slices.length ∧ d.mem (g+2)=y.vector ∧ d.mem (g+3)=y.slices.length ∧
  d.mem (g+11)=(x.text back).length ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,j∉writes g → d.mem j=s.mem j

open CatalogComparisonTrace NativeLiteralSliceEqual

structure WorkLayout (back : Bool) (σ g h q bound depth : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x y : Key) (s : NatState) : Prop where
  low : 128 ≤ q
  view : q+19 ≤ g
  header : q+19 ≤ h
  headerFit : h+5 < cap σ
  disjoint : g+12 ≤ h ∨ h+6 ≤ g
  headerReg : s.mem 31=h
  depthReg : s.mem 18=depth
  scratchReg : s.mem 37=q
  depthFit : depth < cap σ
  left : Catalog back (cap σ) q x.vector x.slices s.mem
  right : Catalog back (cap σ) q y.vector y.slices s.mem
  directory : ∀ a∈x.slices,∀b∈y.slices,∃ rs : List Round,rs.length=depth ∧
    Directory (cap σ) q a.tag b.tag name inv s.mem a.directory b.directory (a.doc.word.map ParseSymbol.letter) (b.doc.word.map ParseSymbol.letter) rs ∧
    ∀u ≤ a.size,∀v ≤ b.size,NativeCatalogProbes.work a b u v rs+12 ≤ bound

def Spec := (∀ (back : Bool) (R g l r : ℕ) (x y : Key) (s : NatState),Input back R g l r x y s →
  ∃ d,BEval R setup s 5 d ∧ Prepared back g x y s d) ∧ setup.room ∧
  (∀ (u v : List ℕ), NativeAnchorKeyCompare.testKey false u v=true ↔ u ≤ v) ∧
  (∀ (back : Bool) (σ g h q l r bound depth : ℕ) (name : ParseSymbol→ℕ) (inv : ℕ→ParseSymbol) (x y : Key) (s : NatState),
    Input back (cap σ) g l r x y s → WorkLayout back σ g h q bound depth name inv x y s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 21+(bound+4)*(x.slices.length+y.slices.length) ∧ BEval (cap σ) (program back) s cost d ∧
      d.mem 22=(if x.text back ≤ y.text back then 1 else 0) ∧ d.mem 23=ErrataDivergence.lcp (x.text back) (y.text back) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,saved g h q j → j∉writes g → d.mem j=s.mem j) ∧ ∀back,(program back).room
end DynApproxIdx.Main.NativeLexCatalogOrder


