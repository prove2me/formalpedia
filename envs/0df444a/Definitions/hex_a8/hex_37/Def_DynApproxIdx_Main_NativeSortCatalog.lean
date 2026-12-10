-- Prove2me | Definitions.hex_a8.hex_37.Def_DynApproxIdx_Main_NativeSortCatalog
-- name    : DynApproxIdx_Main_NativeSortCatalog
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:38:44.184922+00:00
-- url     : https://prove2.me/theorems/a8377087-3994-5053-888d-934ad406c83c
-- title:
--   Sort compact catalog references in alternating physical buffers
-- statement:
--   The RAM repeatedly doubles the sorted width, using the checked merge pass and swapping the source and destination pointers. It returns the bank holding an ordered permutation of the original references, with linearithmic comparison work.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Compact terminal errata catalog construction.

import Definitions.hex_e6.hex_3f.Def_DynApproxIdx_Main_NativeCatalogSortPass

namespace DynApproxIdx.Main.NativeSortCatalog
open RangeTree.RAM NativeNumericFormation NativeMergeCatalog NativeCatalogSortPass
open RangeTree.RAM.Expr (reg)

def ordered (m : Model) (xs : List ℕ) := xs.Pairwise (fun a b=>m.key a ≤ m.key b)

inductive Runs (m : Model) (w : ℕ) : List ℕ→Prop where
  | nil : Runs m w []
  | last (a : List ℕ) : a.length ≤ w → ordered m a → Runs m w a
  | more (a tail : List ℕ) : a.length=w → ordered m a → Runs m w tail → Runs m w (a++tail)

def swap := cmds [.set 60 NativeCatalogSortPass.source,NativeRopePrefix.put 13 NativeCatalogSortPass.target,
  NativeRopePrefix.put 14 (reg 60),NativeRopePrefix.put 16 (2*widthInput)]
def step (cmp : Cmd) := Cmd.seq (NativeCatalogSortPass.pass cmp) swap
def loop (cmp : Cmd) := Cmd.whileLt widthInput lengthInput (step cmp)
def initial := NativeRopePrefix.put 16 1
def program (cmp : Cmd) := Cmd.seq initial (loop cmp)

def Ready (m : Model) (src dst n : ℕ) (s : NatState) : Prop :=
  m.valid s ∧ s.mem 6=m.g ∧ s.mem (m.g+13)=src ∧ s.mem (m.g+14)=dst ∧ s.mem (m.g+15)=n

def frame (m : Model) (src dst n : ℕ) (s d : NatState) := ∀j,m.held j → 128 ≤ j → ¬control m j →
  outside src n j → outside dst n j → d.mem j=s.mem j

def Rate (m : Model) (n : ℕ) := 7+(m.budget+15)*n

def Spec := (∀ (m : Model) (src dst : ℕ) (xs : List ℕ) (s : NatState),Stable m → Oracle m →
    Fit m src dst xs.length → 2*(xs.length+1) < m.R → Ready m src dst xs.length s →
    wordsAt s.mem src xs → (∀i∈xs,i < m.R) →
    ∃ (cost base : ℕ) (d : NatState) (out : List ℕ),cost ≤ 2+Rate m xs.length*Nat.clog 2 (max 1 xs.length) ∧
      BEval m.R (program m.compare) s cost d ∧ (base=src ∨ base=dst) ∧ d.mem (m.g+13)=base ∧
      d.mem 6=m.g ∧ m.valid d ∧ out.Perm xs ∧ ordered m out ∧ wordsAt d.mem base out ∧ d.input=s.input ∧ d.output=s.output ∧ frame m src dst xs.length s d) ∧
  (∀cmp,cmp.room → (program cmp).room) ∧ (∀ (m : Model) (w : ℕ) (xs : List ℕ),0 < w → Runs m w xs → Runs m (2*w) (paired m w xs))
end DynApproxIdx.Main.NativeSortCatalog


