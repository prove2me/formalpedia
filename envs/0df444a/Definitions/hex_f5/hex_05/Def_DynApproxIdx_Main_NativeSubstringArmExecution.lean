-- Prove2me | Definitions.hex_f5.hex_05.Def_DynApproxIdx_Main_NativeSubstringArmExecution
-- name    : DynApproxIdx_Main_NativeSubstringArmExecution
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:40:23.659977+00:00
-- url     : https://prove2.me/theorems/f505cb4e-61cd-55a2-90b6-7fdec6cb3cff
-- title:
--   Executing serialized substring compression jobs with a persistent vocabulary
-- statement:
--   The RAM consumes the eight-word job produced by the persistent layer splitter and a shared control record. It loads the fringe operands, runs the selected compression pass, and writes the new vocabulary root, heap cursor, output descriptor address, and exact count back to that record. Its output handles spell the designated fringe, with their original-letter widths. The interface adds exactly twenty-one setup and publication steps to the compression budget.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-fringe substring view controller and shared-vocabulary word RAM.

import Definitions.hex_7c.hex_82.Def_DynApproxIdx_Main_NativeSubstringLayerSplit

namespace DynApproxIdx.Main.NativeSubstringArmExecution
open NativeSubstringCompression NativeSubstringLayerSplit NativeSubstringPassInput NativeFragmentEndpoint NativeFragmentSplit
open NativeNumericFormation NativeNumericBatch NativeOrderedLookup NumericParsePass NativeInternedParsePass SignatureArena RangeTree.RAM
open OrderedNameTable DynBrooks
open RangeTree.RAM.Expr (reg)

def loaderPairs : List (ℕ×Expr) :=
  [(30,cell 62 0),(29,cell 62 0+6*cell 62 1),(33,cell 62 2),(32,cell 62 2+6*cell 62 3),
   (52,cell 62 4),(51,cell 62 5),(56,cell 62 6),(55,cell 62 7),
   (47,cell 63 0),(46,cell 63 1),(1,cell 63 2),(6,cell 63 3),(50,cell 63 4),
   (35,cell 63 5),(58,cell 63 5),(59,cell 63 6),(60,cell 63 6)]
def loadArm := NativeFragmentSplit.assigns loaderPairs
def saveArm := Cmd.seq (.store (pointer 63 3) (reg 6)) (.seq (.store (pointer 63 4) (reg 50))
  (.seq (.store (pointer 63 7) (reg 61)) (.store (pointer 63 8) ((reg 59-reg 61)/6))))
def program (mode : Pass) := Cmd.seq loadArm (.seq (code mode) saveArm)
def changed := (loaderPairs.map Prod.fst).toFinset ∪ used
def beforeWords (j : Job) (root : ℕ) := [j.plan.widthBase,j.plan.sideBase,j.base,j.top,root,j.plan.dst,j.last]
def packet (name : ParseSymbol→ℕ) (e : Option FragmentRow) : EndRow := e.map fun r=>(name r.1,r.2)

structure Invocation where
  job : Job
  arm : Arm
  header : ℕ
  instruction : ℕ
  name : ParseSymbol→ℕ
  vocab : List ParseSymbol
  partition : Finset ParseSymbol

def Invocation.target (a : Invocation) := a.arm.value (NativeSubstringCompression.op a.job.mode a.partition)
def Invocation.ready (a : Invocation) (R : ℕ) (s : NatState) : Prop :=
  let j:=a.job
  let g:=j.plan
  let u:=a.arm
  g.good R j.w ∧ j.base^3<R ∧ j.base<R ∧ 2<j.base ∧ j.ids.length<j.base ∧
  (∀b∈g.items,0<b.2 ∧ b.1<j.base) ∧ mass j.w j.ids<R ∧ j.N+1<R ∧
  128 ≤ j.top ∧ j.last≤a.header ∧ a.header+9<R ∧ j.last≤a.instruction ∧ a.instruction+8<R ∧
  (a.instruction+8≤a.header ∨ a.header+9≤a.instruction) ∧
  j.top+wordCharge j.N*j.n<g.dst ∧ g.dst+9*j.n≤j.last ∧ j.last<R ∧
  s.mem 62=a.instruction ∧ s.mem 63=a.header ∧ wordsAt s.mem a.instruction (u.words a.name) ∧
  (∃root,wordsAt s.mem a.header (beforeWords j root) ∧ optionPlaced j.base R j.top (s.put 50 root) 50 j.t) ∧
  g.leftBase=u.leftBase ∧ g.rightBase=u.rightBase ∧ spells a.vocab g.leftIds u.left ∧ spells a.vocab g.rightIds u.right ∧
  relates a.vocab g.leftEnd u.l ∧ relates a.vocab g.rightEnd u.r ∧
  g.leftEnd=packet a.name u.l ∧ g.rightEnd=packet a.name u.r ∧
  Handles s.mem g.leftBase g.leftIds ∧ Handles s.mem g.rightBase g.rightIds ∧
  (∀b∈g.items,s.mem (g.widthBase+b.1)=j.w b.1 ∧ s.mem (g.sideBase+b.1)=NativeSubstringPassInput.flag j.side b.1) ∧
  models j.t a.vocab ∧ (∀i x,a.vocab[i]?=some x → j.w i=x.spell.length) ∧
  (j.mode=Pass.pairs → ∀i x,a.vocab[i]?=some x → (j.side i=true ↔ x∈a.partition)) ∧
  (∀v∈u.words a.name,v<R)

def Invocation.output (a : Invocation) (R words : ℕ) (L' : List ParseSymbol) (d : NatState) :=
  let j:=a.job
  let rs:=j.rows
  let z:=pack j.t rs
  a.vocab <+: L' ∧ models z.2 L' ∧ spells L' z.1 a.target ∧ L'.length≤a.vocab.length+j.n ∧ spans j.w rs a.target ∧
  d.mem (a.header+3)=j.top+words ∧ d.mem (a.header+4)=d.mem 50 ∧ d.mem (a.header+7)=d.mem 61 ∧ d.mem (a.header+8)=rs.length ∧
  d.mem 61+6*rs.length=j.last ∧ wordsAt d.mem (d.mem 61) (named j.w j.t rs) ∧ optionPlaced j.base R (j.top+words) d 50 z.2

def Invocation.frame (a : Invocation) (words : ℕ) (s d : NatState) :=
  let j:=a.job
  ∀i,i∉changed → (i<j.top ∨ j.top+words ≤ i) → (i<d.mem 61 ∨ j.last ≤ i) → (i<j.plan.dst ∨ j.plan.dst+3*j.n ≤ i) →
    i≠a.header+3 → i≠a.header+4 → i≠a.header+7 → i≠a.header+8 → d.mem i=s.mem i

def Spec : Prop :=
  (∀ (R : ℕ) (a : Invocation) (s : NatState),a.ready R s →
    ∃ (cost words : ℕ) (d : NatState) (L' : List ParseSymbol),cost≤budget a.job.N a.job.n+21 ∧ words≤wordCharge a.job.N*a.job.n ∧
    BEval R (program a.job.mode) s cost d ∧ a.output R words L' d ∧ d.input=s.input ∧ d.output=s.output ∧ a.frame words s d) ∧ ∀mode,(program mode).room
end DynApproxIdx.Main.NativeSubstringArmExecution


