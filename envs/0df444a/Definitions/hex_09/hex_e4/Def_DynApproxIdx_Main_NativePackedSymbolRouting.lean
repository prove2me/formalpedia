-- Prove2me | Definitions.hex_09.hex_e4.Def_DynApproxIdx_Main_NativePackedSymbolRouting
-- name    : DynApproxIdx_Main_NativePackedSymbolRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:56:06.767367+00:00
-- url     : https://prove2.me/theorems/09e45d4b-e529-5e02-b617-3a65c81580ee
-- title:
--   Build the physical symbol routing for an ordered depth group
-- statement:
--   The RAM reads the real symbol tags, generates dense ranks, sorts and groups them, and builds the weighted routing image in a packed arena.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_3b.hex_71.Def_DynApproxIdx_Main_NativeErrataSymbolTags
import Definitions.hex_c8.hex_2f.Def_DynApproxIdx_Main_NativeDenseRanks
import Definitions.hex_98.hex_65.Def_DynApproxIdx_Main_NativeOrderedNumericRoute

namespace DynApproxIdx.Main.NativePackedSymbolRouting
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeLexCatalogOrder (Key)
open NativeMergeCatalog (Model outside)
open NativeNumericFormation (wordsAt)
open NativeGroupAndRouteNumericTags (queueWords nodeWords)
open NativeRopePrefix (value)

def tags (g : ℕ) := g+36
def ranks (g n : ℕ) := tags g+n
def other (g n : ℕ) := ranks g n+n
def projection (g n : ℕ) := other g n+n
def buckets (g n : ℕ) := projection g n+n
def queue (g n : ℕ) := buckets g n+3*n
def nodes (g n : ℕ) := queue g n+queueWords n
def arenaEnd (g n : ℕ) := nodes g n+nodeWords n

def prepare := cmds [.set 6 (reg 47),.set 17 (value 13),.set 1 (reg 9)]
def program (back : Bool) :=
  Cmd.seq (NativeErrataSymbolTags.program back) (.seq prepare (.seq NativeDenseRanks.program NativeBuildDepthRouting.program))

def layout (g n : ℕ) (s : NatState) : Prop :=
  s.mem (g+13)=ranks g n ∧ s.mem (g+14)=other g n ∧ s.mem (g+15)=n ∧
  s.mem (g+25)=n ∧ s.mem (g+30)=tags g ∧ s.mem (g+31)=projection g n ∧ s.mem (g+32)=n ∧
  s.mem (g+33)=buckets g n ∧ s.mem (g+34)=queue g n ∧ s.mem (g+35)=nodes g n

def model (R g : ℕ) (ts : List ℕ) : Model :=
  { R:=R,g:=g,compare:=NativeNumericTagOrder.program,budget:=2,key:=fun j=>[ts[j%ts.length]!],
    valid:=fun s=>s.mem (g+25)=ts.length ∧ s.mem (g+30)=tags g ∧ wordsAt s.mem (tags g) ts,
    held:=fun j=>128 ≤ j,
    writable:=fun j=>j≠g+25 ∧ j≠g+30 ∧ outside (tags g) ts.length j }

structure Input (back : Bool) (σ g q ordered table tmp depth height parts : ℕ) (ks : List Key) (s : NatState) : Prop where
  group : NativeErrataSymbolTags.Input back (cap σ) q ordered table tmp (tags g) depth height parts ks s
  gLow : 128 ≤ g
  gBelow : q ≤ g
  nonempty : 0 < ks.length
  fits : arenaEnd g ks.length < cap σ
  separate : tmp+6*parts ≤ g ∨ arenaEnd g ks.length ≤ tmp
  header : layout g ks.length s
  register : s.mem 47=g

def Spec : Prop :=
  (∀ (back : Bool) (σ g q ordered table tmp depth height parts : ℕ) (ks : List Key) (s : NatState),
    Input back σ g q ordered table tmp depth height parts ks s →
    let n:=ks.length
    let ts:=NativeErrataSymbolTags.values back depth ks
    let m:=model (cap σ) g ts
    ∃ (cost base : ℕ) (d : NatState) (order : List ℕ),
      let keys:=NativeTagProjection.values ts order
      let bs:=NativeGroupNumericTags.buckets keys
      cost ≤ (15*parts+4*height+30)*n+20+NativeSortCatalog.Rate m n*Nat.clog 2 (max 1 n)+
        NativeGroupAndRouteNumericTags.work n ∧ BEval (cap σ) (program back) s cost d ∧
      (base=ranks g n ∨ base=other g n) ∧ d.mem (g+13)=base ∧ order.Perm (List.range n) ∧
      wordsAt d.mem base order ∧ NativeErrataBuckets.Good bs ∧ NativeErrataBuckets.tags bs=keys ∧
      wordsAt d.mem (buckets g n) (NativeErrataBuckets.records (projection g n) bs) ∧
      wordsAt d.mem (nodes g n) (NativeErrataRouting.image (nodes g n) (NativeErrataRoutingBuild.target bs)) ∧
      d.input=s.input ∧ d.output=s.output ∧
      ∀ j,128 ≤ j → (j < g ∨ arenaEnd g n ≤ j) → (j < tmp ∨ tmp+6*parts ≤ j) → d.mem j=s.mem j) ∧
  ∀back,(program back).room
end DynApproxIdx.Main.NativePackedSymbolRouting


