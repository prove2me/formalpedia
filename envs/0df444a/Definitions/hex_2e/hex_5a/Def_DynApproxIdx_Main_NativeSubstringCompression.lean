-- Prove2me | Definitions.hex_2e.hex_5a.Def_DynApproxIdx_Main_NativeSubstringCompression
-- name    : DynApproxIdx_Main_NativeSubstringCompression
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:27:32.361875+00:00
-- url     : https://prove2.me/theorems/2e5a3c2f-5458-5039-a4c6-673609cf72b6
-- title:
--   Shared-vocabulary substring fringe compression from physical descriptors
-- statement:
--   Given stored left and right fringe descriptors and two optional boundary symbols in the fragment-split registers, one RAM subprogram returns precisely the substring view's compressed fringe under either a run pass or a half pass. Its time and allocation depend on the compact input count and the current shared vocabulary size. It returns canonical names, raw spelling widths and the preserved vocabulary prefix. The bounds include formation of its own pass input and every word-RAM step.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-fringe substring views and shared run/half recompression.

import Definitions.hex_a8.hex_6f.Def_DynApproxIdx_Main_NativeSubstringPassInput
import Definitions.hex_1a.hex_dd.Def_DynApproxIdx_Main_SubstringFringeView

namespace DynApproxIdx.Main.NativeSubstringCompression
open NumericParsePass NativeNumericFormation NativeNumericBatch NativeInternedParsePass NativeSubstringPassInput NativeWeightedRunFormation NativeWeightedSubstringPass
open OrderedNameTable NativeOrderedLookup SignatureArena RangeTree.RAM SubstringFringeView DynBrooks
open RangeTree.RAM.Expr (reg)

def op : Pass → Finset ParseSymbol → FragmentPass | .runs,_ => .runs | .pairs,S => .half S
def text : Pass → List Packet → List ℕ | .runs,bs=>expand bs | .pairs,bs=>bs.map Prod.fst
def suffix : Pass → Cmd | .runs=>weightedProgram | .pairs=>NativeInternedParsePass.program .pairs
def code (mode : Pass) := Cmd.seq (NativeSubstringPassInput.program mode) (.seq (.set 57 (reg 35)) (suffix mode))
def budget (N n : ℕ) := 6*n+5+work N n
def used := ({30,33,35} : Finset ℕ) ∪ registers
def relates (L : List ParseSymbol) : EndRow → Option FragmentRow → Prop
 | none,none=>True
 | some (id,n),some (x,m)=>L[id]?=some x ∧ n=m ∧ 0 < m
 | _,_=>False

structure Job where
  plan : Plan
  mode : Pass
  base : ℕ
  top : ℕ
  last : ℕ
  w : ℕ→ℕ
  side : ℕ→Bool
  t : Table
def Job.n (j : Job) := j.plan.items.length
def Job.N (j : Job) := count j.t+j.n
def Job.ids (j : Job) := text j.mode j.plan.items
def Job.rows (j : Job) := items j.mode j.side j.ids
def Job.before (j : Job) (R : ℕ) (s : NatState) :=
  j.plan.good R j.w ∧ j.plan.ready j.w j.side s ∧ j.base^3<R ∧ j.base<R ∧ 2<j.base ∧
  j.ids.length<j.base ∧ (∀b∈j.plan.items,0<b.2 ∧ b.1<j.base) ∧ mass j.w j.ids<R ∧ j.N+1<R ∧ 128 ≤ j.top ∧
  j.top+wordCharge j.N*j.n<j.plan.dst ∧ j.plan.dst+9*j.n≤j.last ∧ j.last<R ∧
  s.mem 1=j.base ∧ s.mem 6=j.top ∧ s.mem 58=j.plan.dst ∧ s.mem 59=j.last ∧ s.mem 60=j.last ∧ optionPlaced j.base R j.top s 50 j.t
def Job.after (j : Job) (R words : ℕ) (d : NatState) := After R j.base j.top j.last j.w j.side j.mode j.ids j.t words d
def Job.frame (j : Job) (words : ℕ) (before after : NatState) :=
  ∀i,i∉used → (i<j.top ∨ j.top+words ≤ i) → (i<after.mem 61 ∨ j.last ≤ i) → (i<j.plan.dst ∨ j.plan.dst+3*j.n ≤ i) → after.mem i=before.mem i

def Kernel : Prop :=
  (∀ (R : ℕ) (j : Job) (s : NatState),j.before R s → valid j.t →
    ∃ (cost words : ℕ) (d : NatState),cost≤budget j.N j.n ∧ words≤wordCharge j.N*j.n ∧ BEval R (code j.mode) s cost d ∧
    d.input=s.input ∧ d.output=s.output ∧ j.after R words d ∧ valid (pack j.t j.rows).2 ∧ j.frame words s d) ∧ ∀ mode,(code mode).room

def Meaning : Prop :=
  ∀ (j : Job) (L a b : List ParseSymbol) (l r : Option FragmentRow) (S : Finset ParseSymbol),
  models j.t L → spells L j.plan.leftIds a → spells L j.plan.rightIds b → relates L j.plan.leftEnd l → relates L j.plan.rightEnd r →
  (∀ i x,L[i]?=some x → j.w i=x.spell.length) → (j.mode=Pass.pairs → ∀ i x,L[i]?=some x → (j.side i=true ↔ x∈S)) →
  let target:=compress (op j.mode S) a l r b
  ∃ L',L <+: L' ∧ models (pack j.t j.rows).2 L' ∧ spells L' (pack j.t j.rows).1 target ∧
    L'.length≤L.length+j.n ∧ spans j.w j.rows target

def Physical : Prop :=
  ∀ (σ bits : ℕ) (j : Job) (L a b : List ParseSymbol) (l r : Option FragmentRow) (S : Finset ParseSymbol) (P : Program)
    (ω : ℕ→BitVec bits) (pc : ℕ) (c : Config bits),
    let cmd:=code j.mode
    (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ bits → c.pc=pc → At P pc (cmd.emit.code pc) →
    j.before (cap σ) (observe c) → models j.t L → spells L j.plan.leftIds a → spells L j.plan.rightIds b →
    relates L j.plan.leftEnd l → relates L j.plan.rightEnd r → (∀i x,L[i]?=some x → j.w i=x.spell.length) →
    (j.mode=Pass.pairs → ∀ i x,L[i]?=some x → (j.side i=true ↔ x∈S)) →
    let target:=compress (op j.mode S) a l r b
    ∃ (steps words : ℕ) (L' : List ParseSymbol),steps≤(cmd.emit.size+2)*budget j.N j.n ∧ words≤wordCharge j.N*j.n ∧
      let out:=run P ω c steps
      out.pc=pc+cmd.emit.size ∧ j.after (cap σ) words (observe out) ∧
      L <+: L' ∧ models (pack j.t j.rows).2 L' ∧ spells L' (pack j.t j.rows).1 target ∧ L'.length≤L.length+j.n ∧ spans j.w j.rows target ∧
      out.input=c.input ∧ out.output=c.output ∧
      (∀i,Outside 64 i → i∉used → (i<j.top ∨ j.top+words ≤ i) → (i<(out.mem 61).toNat ∨ j.last ≤ i) →
        (i<j.plan.dst ∨ j.plan.dst+3*j.n ≤ i) → out.mem i=c.mem i) ∧
      (∀ i,i<steps → pc ≤ (run P ω c i).pc ∧ (run P ω c i).pc<pc+cmd.emit.size ∧ ¬ IsCompleted P (run P ω c i)) ∧
      ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i)≤usedCells c+i
end DynApproxIdx.Main.NativeSubstringCompression


