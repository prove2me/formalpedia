-- Prove2me | Definitions.hex_9f.hex_ae.Def_DynApproxIdx_Main_NativeMergeCatalog
-- name    : DynApproxIdx_Main_NativeMergeCatalog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:36:13.694903+00:00
-- url     : https://prove2.me/theorems/9fae3310-fe12-588c-82a1-1606ccaad911
-- title:
--   Merge two compact catalog-reference runs in native memory
-- statement:
--   The RAM merge copies a reference from one of two bounded source arrays at each step. The output is the stable lexicographic merge, with linear comparison count and a frame on all protected cells outside the destination.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact terminal errata catalog construction.

import Definitions.hex_5e.hex_8f.Def_DynApproxIdx_Main_NativeLexCatalogOrder

namespace DynApproxIdx.Main.NativeMergeCatalog
open RangeTree.RAM NativeNumericFormation
open RangeTree.RAM.Expr (reg)

def dest := NativeRopePrefix.value 12
def takeOne (r : ℕ) := cmds [.store dest (.load (reg r)),incr r,NativeRopePrefix.put 12 (dest+1)]
def pick (cmp : Cmd) := Cmd.ifLt (reg 60) (reg 62)
  (.ifLt (reg 61) (reg 63) (.seq cmp (.ifLt 0 (reg 22) (takeOne 60) (takeOne 61))) (takeOne 60)) (takeOne 61)
def program (cmp : Cmd) := Cmd.whileLt (reg 60+reg 61) (reg 62+reg 63) (pick cmp)

def outside (p n j : ℕ) := j < p ∨ p+n ≤ j

structure Model where
  R : ℕ
  g : ℕ
  compare : Cmd
  budget : ℕ
  key : ℕ→List ℕ
  valid : NatState→Prop
  held : ℕ→Prop
  writable : ℕ→Prop

def Model.merge (m : Model) (xs ys : List ℕ) := List.merge xs ys (fun a b=>decide (m.key a ≤ m.key b))
def Model.kept (m : Model) (j : ℕ) := m.held j ∨ j=6 ∨ j=m.g+12 ∨ (60 ≤ j ∧ j ≤ 63)
def Frame (m : Model) (q n : ℕ) (s d : NatState) := ∀j,m.held j → 128 ≤ j → j≠m.g+12 → outside q n j → d.mem j=s.mem j

def Stable (m : Model) := ∀ (s : NatState) (p x : ℕ),m.valid s →
  (p=60 ∨ p=61 ∨ p=m.g+12 ∨ m.writable p) → m.valid (s.put p x)

def Oracle (m : Model) := ∀ (s : NatState) (l r x y : ℕ),m.valid s → s.mem 6=m.g → s.mem 60=l → s.mem 61=r →
  128 ≤ l → l < m.R → 128 ≤ r → r < m.R → s.mem l=x → s.mem r=y → x < m.R → y < m.R →
  ∃ (cost : ℕ) (d : NatState),cost ≤ m.budget ∧ BEval m.R m.compare s cost d ∧ m.valid d ∧
    d.mem 22=(if m.key x ≤ m.key y then 1 else 0) ∧ d.input=s.input ∧ d.output=s.output ∧ ∀j,m.kept j → d.mem j=s.mem j

def count (xs ys : List ℕ) := xs.length+ys.length

def Layout (m : Model) (l r q : ℕ) (xs ys : List ℕ) :=
  128 ≤ m.g ∧ m.g+13 < m.R ∧ 128 ≤ l ∧ 128 ≤ r ∧ 128 ≤ q ∧
  l+xs.length < m.R ∧ r+ys.length < m.R ∧ q+count xs ys < m.R ∧
  ((∀x∈xs,x < m.R) ∧ (∀y∈ys,y < m.R)) ∧
  (∀j,l ≤ j → j < l+xs.length → m.held j ∧ j≠m.g+12 ∧ outside q (count xs ys) j) ∧
  (∀j,r ≤ j → j < r+ys.length → m.held j ∧ j≠m.g+12 ∧ outside q (count xs ys) j) ∧
  ∀j,q ≤ j → j < q+count xs ys → m.held j ∧ j≠m.g+12 ∧ m.writable j

def Ready (m : Model) (l r q : ℕ) (xs ys : List ℕ) (s : NatState) :=
  m.valid s ∧ s.mem 6=m.g ∧ s.mem 60=l ∧ s.mem 61=r ∧ s.mem 62=l+xs.length ∧ s.mem 63=r+ys.length ∧
  s.mem (m.g+12)=q ∧ wordsAt s.mem l xs ∧ wordsAt s.mem r ys

def Spec := (∀ (m : Model) (l r q : ℕ) (xs ys : List ℕ) (s : NatState),Stable m → Oracle m →
    Layout m l r q xs ys → Ready m l r q xs ys s →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 1+(m.budget+7)*count xs ys ∧ BEval m.R (program m.compare) s cost d ∧
      Ready m (l+xs.length) (r+ys.length) (q+count xs ys) [] [] d ∧ wordsAt d.mem q (m.merge xs ys) ∧
      d.input=s.input ∧ d.output=s.output ∧ Frame m q (count xs ys) s d) ∧
  ∀cmp,cmp.room → (program cmp).room
end DynApproxIdx.Main.NativeMergeCatalog


