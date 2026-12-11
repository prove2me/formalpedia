-- Prove2me | Definitions.hex_69.hex_71.Def_DynApproxIdx_Main_NativeWholeParseLayer
-- name    : DynApproxIdx_Main_NativeWholeParseLayer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:01:09.370711+00:00
-- url     : https://prove2.me/theorems/6971b7fa-af0d-5449-89be-5453b2d7c6c8
-- title:
--   Construct a complete measured parse layer from its actual triples
-- statement:
--   The word-RAM forms and interns the next symbols, binds the freshly named descriptor slab, and constructs the entire measured tree and companion. It preserves the temporary dictionary in a protected frame and gives actual instruction and space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_0e.hex_e5.Def_DynApproxIdx_Main_NativeBindWholeParseTree
import Definitions.hex_c6.hex_c9.Def_DynApproxIdx_Main_NativeInternedParsePass

namespace DynApproxIdx.Main.NativeWholeParseLayer
open DynBrooks RangeTree.RAM
open OrderedNameTable (Table count orderOps)
open NumericParsePass (models spells pack)
open MeasuredSequence (splice)
open NativeNumericFormation (Pass items wordsAt)
open NativeNumericBatch (wordCharge)
open NativeInternedParsePass (Before After symbols spans)
open NativeReplacementTree (namedRows build)
open NativeMeasuredSplice (Arena Result)
open NativeCompiledParseEdit (allocated duration)
open SignatureArena (observe optionPlaced)

def program (mode next : Pass) := Cmd.seq (NativeInternedParsePass.program mode)
  (.seq NativeBindWholeParseTree.program (NativeCompiledParseEdit.program next))
def budget (mode next : Pass) (a : Arena) (width : ℕ → ℕ) (side nextSide : ℕ → Bool) (xs : List ℕ) (t : Table) :=
  ((NativeInternedParsePass.program mode).emit.size+2)*NativeInternedParsePass.work (count t+xs.length) xs.length+
    (NativeBindWholeParseTree.program.emit.size+2)*10+
    ((NativeCompiledParseEdit.program next).emit.size+2)*duration a none 0 0 width nextSide (namedRows t (items mode side xs))

structure Binding (a : Arena) (frame bit q last : ℕ) (u v : NatState) : Prop where
  dictionary : v.mem (frame+4)=u.mem 50
  frameAt : v.mem 63=frame
  span : v.mem 57=last ∧ v.mem 58=q
  empty : v.mem 44=0 ∧ v.mem 45=0 ∧ v.mem 47=0
  next : v.mem 46=bit ∧ v.mem 48=a.C ∧ v.mem 49=a.heightBound ∧ v.mem 59=a.jobs
  source : v.mem 6=u.mem 6
  frameWords : ∀j,128 ≤ j  →  j≠frame+4  →  v.mem j=u.mem j

structure Input (σ w top src last frame bit : ℕ) (mode next : Pass) (a : Arena)
    (width : ℕ → ℕ) (side nextSide : ℕ → Bool) (S : Finset ParseSymbol) (xs : List ℕ) (word L : List ParseSymbol)
    (t : Table) (old : Finset ℕ) (c : Config w) : Prop where
  memBound : a.R=cap σ
  layout : top+wordCharge (count t+xs.length)*xs.length ≤ last ∧ last ≤ frame ∧ 128 ≤ frame ∧ frame+5 < cap σ
  repairFrame : a.jobs+a.limit≤frame
  control : (c.mem 63).toNat=frame ∧ wordsAt (observe c).mem frame [bit,a.C,a.heightBound,a.jobs]
  values : ∀j∈[bit,a.C,a.heightBound,a.jobs],j < cap σ
  input : Before (cap σ) a.B top src last width side xs t (observe c)
  names : models t L ∧ spells L xs word ∧ ∀i x,L[i]?=some x  →  width i=x.spell.length
  partition : mode=Pass.pairs  →  ∀i x,L[i]?=some x  →  (side i=true ↔ x∈S)
  assemble : ∀ (u v : NatState) (c' : Config w) (used : ℕ) (L' : List ParseSymbol),
    After (cap σ) a.B top last width side mode xs t used u →
    models (pack t (items mode side xs)).2 L' → spells L' (pack t (items mode side xs)).1 (symbols mode S word) →
    spans width (items mode side xs) (symbols mode S word) →
    Binding a frame bit (u.mem 61) last u v → Matches v (view c') →
    NativeCompiledParseEdit.Input next a (top+used) (u.mem 61) bit none 0 0 width nextSide (namedRows t (items mode side xs)) old (observe c')

def Spec : Prop :=
  ∀ (σ w top src last frame bit : ℕ) (mode next : Pass) (a : Arena)
    (width : ℕ → ℕ) (side nextSide : ℕ → Bool) (S : Finset ParseSymbol) (xs : List ℕ) (word L : List ParseSymbol)
    (t : Table) (old : Finset ℕ) (c : Config w),Input σ w top src last frame bit mode next a width side nextSide S xs word L t old c  → 
    8*((program mode next).degree+1)*Nat.clog 2 (σ+3)≤w  → 
    ∀ (P : Program) (η : ℕ → BitVec w) (pc : ℕ),c.pc=pc  →  At P pc ((program mode next).emit.code pc)  → 
    let rs:=items mode side xs
    let tree:=splice orderOps none 0 0 (build width nextSide (namedRows t rs))
    ∃ (cost names nodes : ℕ) (done : Finset ℕ) (L' : List ParseSymbol),
      cost ≤ budget mode next a width side nextSide xs t ∧ names ≤ wordCharge (count t+xs.length)*xs.length ∧
      nodes ≤ allocated none 0 0 width nextSide (namedRows t rs) ∧ old⊆done ∧
      L <+: L' ∧ models (pack t rs).2 L' ∧ spells L' (pack t rs).1 (symbols mode S word) ∧ spans width rs (symbols mode S word) ∧
      let d:=run P η c cost
      d.pc=pc+(program mode next).emit.size ∧ Result next a (top+names) nodes tree done (observe d) ∧
      (d.mem 63).toNat=frame ∧ optionPlaced a.B a.R (top+names+nodes) (observe d) (frame+4) (pack t rs).2 ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀j < cost,¬IsCompleted P (run P η c j)) ∧ ∀j ≤ cost,(run P η c j).coinPos=c.coinPos ∧ usedCells (run P η c j)≤usedCells c+cost
end DynApproxIdx.Main.NativeWholeParseLayer


