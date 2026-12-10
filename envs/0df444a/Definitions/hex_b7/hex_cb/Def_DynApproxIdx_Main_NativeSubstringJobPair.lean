-- Prove2me | Definitions.hex_b7.hex_cb.Def_DynApproxIdx_Main_NativeSubstringJobPair
-- name    : DynApproxIdx_Main_NativeSubstringJobPair
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:41:27.853703+00:00
-- url     : https://prove2.me/theorems/b7cb2ba9-38db-59d8-80b2-c477e516ac06
-- title:
--   Sequential two-fringe execution in a single bounded scratch area
-- statement:
--   When a shared interior survives, the RAM executes two neighboring serialized fringe jobs with one scratch area and persistent name table. The right job sees every new name introduced by the left job, while the left result remains accessible and unchanged. The two output buffers and their counts survive at return. Only the sum of the compact input sizes enters the common space reservation and logarithmic work charge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sequential execution of a live two-fringe substring view.

import Definitions.hex_f5.hex_05.Def_DynApproxIdx_Main_NativeSubstringArmExecution
namespace DynApproxIdx.Main.NativeSubstringJobPair
open NativeSubstringCompression NativeSubstringLayerSplit NativeSubstringPassInput NativeSubstringArmExecution
open NativeNumericFormation NativeNumericBatch NativeOrderedLookup NumericParsePass NativeInternedParsePass SignatureArena RangeTree.RAM
open OrderedNameTable
open RangeTree.RAM.Expr (reg)

def nextArm := Cmd.seq (.store (pointer 63 9) (cell 63 7)) (.seq (.store (pointer 63 10) (cell 63 8))
  (.seq (.store (pointer 63 6) (cell 63 7)) (.set 62 (reg 62+8))))
def runBoth (mode : Pass) := Cmd.seq (NativeSubstringArmExecution.program mode) (.seq nextArm (NativeSubstringArmExecution.program mode))

def growWidth (a : Invocation) (L' : List ParseSymbol) (id : ℕ) :=
  if id<a.vocab.length then a.job.w id else (L'[id]?).elim 0 (fun x=>x.spell.length)
def growSide (a : Invocation) (L' : List ParseSymbol) (id : ℕ) :=
  if id<a.vocab.length then a.job.side id else (L'[id]?).elim false (fun x=>decide (x∈a.partition))
def advance (a : Invocation) (t' : Table) (L' : List ParseSymbol) (top last : ℕ) : Invocation :=
  {a with vocab:=L',job:={a.job with t:=t',top:=top,last:=last,w:=growWidth a L',side:=growSide a L'}}

structure Batch where
  left : Invocation
  right : Invocation
def Batch.n (a : Batch) := a.left.job.n+a.right.job.n
def Batch.N (a : Batch) := count a.left.job.t+a.n
def Batch.ceiling (a : Batch) := a.left.job.top+wordCharge a.N*a.n
def Batch.safeSpan (a : Batch) (p n : ℕ) := p+n≤a.left.job.top ∨ a.ceiling≤p
def Batch.layout (a : Batch) (R : ℕ) :=
  let l:=a.left;let r:=a.right;let g:=r.job.plan
  l.header=r.header ∧ r.instruction=l.instruction+8 ∧ r.job.mode=l.job.mode ∧ r.job.base=l.job.base ∧
  r.job.top=l.job.top ∧ r.job.t=l.job.t ∧ r.job.last=l.job.last ∧ r.vocab=l.vocab ∧
  g.dst=l.job.plan.dst ∧ g.widthBase=l.job.plan.widthBase ∧ g.sideBase=l.job.plan.sideBase ∧
  a.N+1<R ∧ a.ceiling<g.dst ∧ g.dst+9*a.n≤l.job.last ∧ l.header+11<R ∧
  (r.instruction+8≤l.header ∨ l.header+11≤l.instruction) ∧
  a.safeSpan g.widthBase g.radix ∧ a.safeSpan g.sideBase g.radix ∧
  a.safeSpan g.leftBase (6*g.leftIds.length) ∧ a.safeSpan g.rightBase (6*g.rightIds.length)
def Batch.ready (a : Batch) (R : ℕ) (s : NatState) :=
  a.layout R ∧ a.left.ready R s ∧ a.right.ready R (s.put 62 a.right.instruction)

def Batch.result (a : Batch) (R : ℕ) (s : NatState) :=
  let l:=a.left;let r:=a.right
  ∃ (cost wl wr start : ℕ) (u d : NatState) (L L' : List ParseSymbol),
    let next:=advance r (pack l.job.t l.job.rows).2 L (l.job.top+wl) start
    cost≤budget a.N l.job.n+budget a.N r.job.n+46 ∧ wl+wr≤wordCharge a.N*a.n ∧
    BEval R (runBoth l.job.mode) s cost d ∧ l.output R wl L u ∧ start=u.mem 61 ∧
    next.output R wr L' d ∧ d.mem (l.header+9)=start ∧ d.mem (l.header+10)=l.job.rows.length ∧
    wordsAt d.mem start (named l.job.w l.job.t l.job.rows) ∧
    d.input=s.input ∧ d.output=s.output ∧
    ∀i,i∉insert 62 changed → (i<l.job.top ∨ l.job.top+(wl+wr) ≤ i) →
      (i<l.job.plan.dst ∨ l.job.last ≤ i) → (i<l.header+3 ∨ l.header+11 ≤ i) → d.mem i=s.mem i

def Spec := (∀ (R : ℕ) (a : Batch) (s : NatState),a.ready R s → a.result R s) ∧ ∀ mode,(runBoth mode).room
end DynApproxIdx.Main.NativeSubstringJobPair


