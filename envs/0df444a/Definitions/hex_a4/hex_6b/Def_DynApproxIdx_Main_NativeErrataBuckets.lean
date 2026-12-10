-- Prove2me | Definitions.hex_a4.hex_6b.Def_DynApproxIdx_Main_NativeErrataBuckets
-- name    : DynApproxIdx_Main_NativeErrataBuckets
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:10:07.434938+00:00
-- url     : https://prove2.me/theorems/a46bc08b-55a5-5a50-b198-87841a314a9d
-- title:
--   Serialize sorted errata keys into contiguous weighted buckets
-- statement:
--   A linear RAM scan produces a triple of key, starting address, and population for each maximal run of equal keys. Its output agrees with the abstract ordered errata bucket sequence.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Static errata terminal catalogs and weighted group routing.

import Definitions.hex_12.hex_2e.Def_DynApproxIdx_Main_StaticErrataBuckets
import Definitions.hex_df.hex_ec.Def_DynApproxIdx_Main_NativeNumericFormation

namespace DynApproxIdx.Main.NativeErrataBuckets
open RangeTree.RAM NativeNumericFormation ErrataBuckets WeightedGroups
open RangeTree.RAM.Expr (reg)

def tags (bs : List Item) := bs.flatMap fun b=>List.replicate b.2 b.1

def records : ℕ → List Item → List ℕ
  | _, [] => []
  | start, (key,count)::bs => [key,start,count] ++ records (start+count) bs

def Good (bs : List Item) := (∀b∈bs,0<b.2) ∧ bs.Pairwise (fun a b=>a.1<b.1)

def advance := Cmd.ifLt (reg 5) (.load (reg 0)) (.set 6 (reg 0)) (incr 0)
def scan := Cmd.whileLt (reg 0) (reg 6) advance
def setup := cmds [.set 4 (reg 0),.set 5 (.load (reg 0)),.set 6 (reg 1)]
def save := cmds [.store (reg 3) (reg 5),.store (reg 3+1) (reg 4),.store (reg 3+2) (reg 0-reg 4),.set 3 (reg 3+3)]
def step := Cmd.seq setup (.seq scan save)
def program := Cmd.whileLt (reg 0) (reg 1) step

def Fits (R a lim q : ℕ) (bs : List Item) :=
  128≤a ∧ 128≤q ∧ a+(tags bs).length=lim ∧ lim<R ∧ q+3*bs.length<R ∧
  (lim≤q ∨ q+3*bs.length≤a) ∧ (∀b∈bs,b.1<R)

def Spec := (∀ (R a lim q : ℕ) (bs : List Item) (s : NatState),
    Fits R a lim q bs → Good bs → s.mem 0=a → s.mem 1=lim → s.mem 3=q → wordsAt s.mem a (tags bs) →
    ∃ (cost : ℕ) (d : NatState),cost ≤ 3*(tags bs).length+12*bs.length+1 ∧ BEval R program s cost d ∧
      d.mem 0=lim ∧ d.mem 1=lim ∧ d.mem 3=q+3*bs.length ∧ wordsAt d.mem q (records a bs) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128≤j → (j < q ∨ q+3*bs.length≤j) → d.mem j=s.mem j) ∧ program.room ∧
    ∀ (tag : Entry→ℕ) (xs : List Entry), xs.Pairwise (fun a b=>tag a≤tag b) →
      tags (weights (gather tag xs))=xs.map tag ∧ Good (weights (gather tag xs))
end DynApproxIdx.Main.NativeErrataBuckets


