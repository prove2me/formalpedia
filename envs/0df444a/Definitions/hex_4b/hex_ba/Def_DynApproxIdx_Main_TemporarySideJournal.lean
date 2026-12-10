-- Prove2me | Definitions.hex_4b.hex_ba.Def_DynApproxIdx_Main_TemporarySideJournal
-- name    : DynApproxIdx_Main_TemporarySideJournal
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T10:13:28.247323+00:00
-- url     : https://prove2.me/theorems/4bba58be-bc89-5b95-bbb1-8910ded12750
-- title:
--   Query-local side cache with a physical rollback journal
-- statement:
--   A temporary query first consults the retained parse-side table, then its private table, and draws a new low bit exactly when both miss. On that miss it appends the two addresses it changes to a journal. The retained table is preserved, and all other data outside the new log and private entries retain their initial values. Lookup takes a constant number of physical instructions. At query exit a word-RAM loop clears all private cells represented in the journal and the journal itself in time linear in the number of entries, including repeated addresses and the empty journal.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 5 and Appendix B, consistent randomized partitions for query patterns in the dynamic string collection.

import Definitions.hex_33.hex_6c.Def_DynApproxIdx_Main_NativeLazyParseSide
namespace DynApproxIdx.Main.TemporarySideJournal
open DynBrooks RangeTree.RAM
open RangeTree.RAM.Expr (reg)

/-- Query misses append the two absolute addresses written by the side
cache. At the end of the query both data words and the journal are cleared. -/
def pop := Cmd.seq (.set 60 (reg 60-1)) (.seq (.store (.load (reg 60)) 0) (.store (reg 60) 0))
def clear := Cmd.whileLt (reg 61) (reg 60) pop

def flag (r : ℕ) := Expr.load (reg r+reg 55)
def choosePair (s f : ℕ) := Cmd.seq (.set 46 (reg s)) (.set 47 (reg f))
def appendPair := Cmd.seq (.store (reg 60) (reg 42+reg 55))
  (.seq (.store (reg 60+1) (reg 43+reg 55)) (.set 60 (reg 60+2)))
def route := Cmd.ifLt 0 (flag 41) (choosePair 40 41)
  (.seq (choosePair 42 43) (.ifLt 0 (flag 43) .skip appendPair))
def lookupCode (pc : ℕ) : Program := route.emit.code pc ++ NativeLazyParseSide.code (pc+route.emit.size)

def logAt (base : ℕ) (xs : List ℕ) (m : ℕ→ℕ) := ∀ j (h : j<xs.length),m (base+j)=xs[j]
def cleanFoot (base : ℕ) (xs : List ℕ) (addr : ℕ) := addr∈xs ∨ (base ≤ addr ∧ addr < base+xs.length)
def allowed (R base : ℕ) (xs : List ℕ) := ∀ j∈xs,128 ≤ j ∧ j<R ∧ (j<base ∨ base+xs.length ≤ j)
def observe {w : ℕ} (c : Config w) : NatState := ⟨fun i=>(c.mem i).toNat,c.input,c.output⟩
structure Planes where
  persistentSide : ℕ
  persistentFlag : ℕ
  querySide : ℕ
  queryFlag : ℕ
structure Layout (R N base : ℕ) (p : Planes) : Prop where
  floor : 128 ≤ p.persistentSide
  pside : p.persistentSide+N ≤ p.persistentFlag
  pflag : p.persistentFlag+N ≤ p.querySide
  qside : p.querySide+N ≤ p.queryFlag
  qflag : p.queryFlag+N ≤ base
  limit : base<R
def inputs (p : Planes) (id top : ℕ) (m : ℕ→ℕ) := m 40=p.persistentSide ∧ m 41=p.persistentFlag ∧ m 42=p.querySide ∧ m 43=p.queryFlag ∧ m 55=id ∧ m 60=top
def extra (p : Planes) (id : ℕ) (hp ht : Bool) : List ℕ := if hp || ht then [] else [p.querySide+id,p.queryFlag+id]
def selected (hp : Bool) (x y : ℕ) := if hp then x else y
def bit (b : Bool) : ℕ := if b then 1 else 0

/-- Only cells 46, 47, 60 and the freshly appended log entries are
modified by the routing routine. The cache read itself follows its code. -/
def routed (p : Planes) (top id : ℕ) (hp ht : Bool) (s d : NatState) :=
  let add:=extra p id hp ht
  d.input=s.input ∧ d.output=s.output ∧ d.mem 46=selected hp p.persistentSide p.querySide ∧
  d.mem 47=selected hp p.persistentFlag p.queryFlag ∧ d.mem 60=top+add.length ∧ logAt top add d.mem ∧
  ∀ j,j≠46 → j≠47 → j≠60 → (j<top ∨ top+add.length ≤ j) → d.mem j=s.mem j

/-- A transient request uses a retained bit on a hit. It allocates a local
copy only if both caches miss, when it also records the absolute addresses
that must be erased before returning to the persistent state. -/
def LookupSpec : Prop :=
  ∀ (σ w N base id top pc : ℕ) (p : Planes) (perm temp : NativeLazyParseSide.Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
    0<w → 8*(route.degree+1)*Nat.clog 2 (σ+3) ≤ w → base ≤ 2^w →
    Layout (cap σ) N base p → id<N → base ≤ top → top+2<cap σ →
    At P pc (lookupCode pc) → c.pc=pc → inputs p id top (observe c).mem →
    NativeLazyParseSide.cached c.mem p.persistentSide p.persistentFlag N perm → NativeLazyParseSide.cached c.mem p.querySide p.queryFlag N temp →
    let a:=perm id;let t:=temp id;let prior:=a.or t
    let val:=NativeLazyParseSide.chosen prior (ω c.coinPos)
    let added:=extra p id a.isSome t.isSome
    ∃ k,k ≤ (route.emit.size+2)*7+10 ∧ let d:=run P ω c k
      d.pc=pc+route.emit.size+12 ∧ d.mem 56=NativeLazyParseSide.word val ∧ d.coinPos=c.coinPos+NativeLazyParseSide.draws prior ∧
      NativeLazyParseSide.cached d.mem p.persistentSide p.persistentFlag N perm ∧
      NativeLazyParseSide.cached d.mem p.querySide p.queryFlag N (if a.isSome then temp else Function.update temp id (some val)) ∧
      (d.mem 60).toNat=top+added.length ∧ logAt top added (observe d).mem ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀ j,128 ≤ j → (j<top ∨ top+added.length ≤ j) → j∉added → d.mem j=c.mem j) ∧
      (∀ j<k,¬IsCompleted P (run P ω c j)) ∧ ∀ j ≤ k,usedCells (run P ω c j) ≤ usedCells c+k+7

def CleanupSpec : Prop :=
  ∀ (σ w base : ℕ) (xs : List ℕ) (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),
    8*(clear.degree+1)*Nat.clog 2 (σ+3) ≤ w → 128 ≤ base → base+xs.length<cap σ → At P pc (clear.emit.code pc) → c.pc=pc →
    (c.mem 60).toNat=base+xs.length → (c.mem 61).toNat=base → logAt base xs (observe c).mem → allowed (cap σ) base xs →
    ∃ k,k ≤ (clear.emit.size+2)*(4*xs.length+1) ∧ let d:=run P ω c k
      d.pc=pc+clear.emit.size ∧ (d.mem 60).toNat=base ∧ d.input=c.input ∧ d.output=c.output ∧
      (∀ j,128 ≤ j → (cleanFoot base xs j → d.mem j=0) ∧ (¬cleanFoot base xs j → d.mem j=c.mem j)) ∧
      (∀ j<k,¬IsCompleted P (run P ω c j)) ∧ ∀ j ≤ k,(run P ω c j).coinPos=c.coinPos ∧ usedCells (run P ω c j) ≤ usedCells c+j

end DynApproxIdx.Main.TemporarySideJournal


