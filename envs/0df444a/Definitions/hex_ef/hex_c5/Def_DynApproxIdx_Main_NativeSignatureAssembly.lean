-- Prove2me | Definitions.hex_ef.hex_c5.Def_DynApproxIdx_Main_NativeSignatureAssembly
-- name    : DynApproxIdx_Main_NativeSignatureAssembly
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:33:32.21923+00:00
-- url     : https://prove2.me/theorems/efc59ed7-38e6-54e8-804b-25dbb9ea8787
-- title:
--   Symbolic pointer tables and native straight-line programs for persistent rebalancing
-- statement:
--   Consider a finite register program composed of persistent binary links, pointer copies and null writes. If its tracked input and child counts fit the word bound, the emitted program realizes the final symbolic pointer table. It appends exactly thirteen arena words per link and takes nineteen bounded command steps per link and one per copy or null write. All existing arena records and unmodified caller registers are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent mutation of balanced signature dictionaries and sequence indexes.

import Definitions.hex_cc.hex_86.Def_DynApproxIdx_Main_NativeBalancedNodes

namespace DynApproxIdx.Main.SignatureArena
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)

/-- Tracked high registers either have no contract, contain the null pointer,
or point at the indicated immutable physical tree. -/
inductive PointerSlot where
  | unused | nil | tree (value : Bin)

def PointerSlot.holds (B R top : ℕ) (m : ℕ → ℕ) (r : ℕ) : PointerSlot → Prop
  | .unused => True
  | .nil => m r=0
  | .tree a => placed B R top m (m r) a

abbrev PointerTable := ℕ → PointerSlot
def TableHolds (B R top : ℕ) (s : NatState) (T : PointerTable) :=
  ∀r,20≤r → r<64 → (T r).holds B R top s.mem r
inductive NodeAction where
  | link (a b arity dst : ℕ) | move (src dst : ℕ) | clear (dst : ℕ)
def NodeAction.dest : NodeAction → ℕ | .link _ _ _ d | .move _ d | .clear d => d
def NodeAction.words : NodeAction → ℕ | .link .. => 13 | _ => 0
def NodeAction.ticks : NodeAction → ℕ | .link .. => 19 | _ => 1
def NodeAction.emit : NodeAction → Cmd
  | .link a b n d => .seq (combineCall a b n) (.set d (reg 14))
  | .move a d => .set d (reg a)
  | .clear d => .set d 0

def NodeAction.next (T : PointerTable) (i : NodeAction) : PointerTable :=
  Function.update T i.dest <| match i with
  | .link a b ar _ => match T a,T b with | .tree x,.tree y => .tree (.fork ar x y) | _,_ => .unused
  | .move a _ => T a
  | .clear _ => .nil

def NodeAction.valid (R : ℕ) (T : PointerTable) (i : NodeAction) : Prop :=
  (20 ≤ i.dest ∧ i.dest<64) ∧ match i with
  | .link a b ar _ => (20≤a ∧ a<64) ∧ (20≤b ∧ b<64) ∧ ar<R ∧
    ∃x y,T a=.tree x ∧ T b=.tree y ∧ x.height<R ∧ x.raw.entries.length+y.raw.entries.length<R
  | .move a _ => (20≤a ∧ a<64) ∧ (T a=.nil ∨ ∃x,T a=.tree x)
  | .clear _ => True

namespace Assembly

def run (T : PointerTable) : List NodeAction → PointerTable
  | [] => T | i::is => run (i.next T) is

def emit : List NodeAction → Cmd
  | [] => .skip | i::is => .seq i.emit (emit is)
def valid (R : ℕ) (T : PointerTable) : List NodeAction → Prop
  | [] => True | i::is => i.valid R T ∧ valid R (i.next T) is

def room : List NodeAction → Prop
  | [] => True | i::is => (i.dest<64 ∧ match i with | .link a b _ _ => a<64 ∧ b<64 | .move a _ => a<64 | .clear _ => True) ∧ room is
end Assembly

/-- A statically assembled list of node links, register moves and null writes
executes directly on the native arena. The only possible writes are the listed
destination registers, the five constructor registers, and the fresh words. -/
def NativeSignatureAssemblySpec : Prop :=
  (∀ (R B top : ℕ) (T : PointerTable) (prog : List NodeAction) (s : NatState),
    B<R → 128 ≤ top → top+(prog.map NodeAction.words).sum<R → s.mem 6=top → TableHolds B R top s T →
    Assembly.valid R T prog → ∃ d : NatState,
      BEval R (Assembly.emit prog) s (prog.map NodeAction.ticks).sum d ∧ d.input=s.input ∧ d.output=s.output ∧
      d.mem 6=top+(prog.map NodeAction.words).sum ∧ TableHolds B R (top+(prog.map NodeAction.words).sum) d (Assembly.run T prog) ∧
      ∀j,j∉joinRegisters → j∉prog.map NodeAction.dest → (j<top ∨ top+(prog.map NodeAction.words).sum≤j) → d.mem j=s.mem j) ∧
  (∀prog,Assembly.room prog → (Assembly.emit prog).room)

end DynApproxIdx.Main.SignatureArena


