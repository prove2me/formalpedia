-- Prove2me | Definitions.hex_8a.hex_32.Def_DynApproxIdx_Main_NativeSpineDescent
-- name    : DynApproxIdx_Main_NativeSpineDescent
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:33:21.342898+00:00
-- url     : https://prove2.me/theorems/8a32e06e-bb36-5613-96a3-6caf807e8cbf
-- title:
--   Bounded register program and persistent ancestor chain for balanced-tree spine descent
-- statement:
--   Let a physical ordered signature tree have logical height $h$. For either orientation and any $f\le h$, a fixed native loop reaches its depth-$f$ extreme descendant in at most $8f+1$ bounded command steps. It appends exactly $2f$ words encoding a linked stack of original parent addresses. It preserves the preexisting trees, external tapes and all words outside four working registers and the new interval.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 7–8, persistent path updates on measured signature dictionaries.

import Definitions.hex_cc.hex_86.Def_DynApproxIdx_Main_NativeBalancedNodes

namespace DynApproxIdx.Main.SignatureArena

open MeasuredSequence OrderedNameTable NativeOrderedLookup RangeTree.RAM
open RangeTree.RAM.Expr (reg)

def deeper (rev : Bool) : Node → Node
  | t@(.leaf ..) => t
  | .two _ _ _ a b => if rev then a else b
  | .three _ _ _ a _ c => if rev then a else c

def spineRoute (rev : Bool) : ℕ → Node → Node×List Node
  | 0,t => (t,[])
  | n+1,t => let (focus,parents) := spineRoute rev n (deeper rev t); (focus,parents++[t])

/-- Fresh two-word frames contain the previous stack link and the address of
an unmodified logical tree. The stack labels run from the immediate parent
outward, exactly as required when rebalancing back toward the root. -/
def stacked (B R top : ℕ) (m : ℕ → ℕ) (p : ℕ) : List Node → Prop
  | [] => p=0
  | t::ts => 128≤p ∧ p+2≤top ∧ placed B R top m (m (p+1)) (encode t) ∧ stacked B R top m (m p) ts

def descendChild (rev : Bool) : Cmd :=
  if rev then .set 15 (cell 15 5) else .ifLt (cell 15 7) 3 (.set 15 (cell 15 6))
    (.set 15 (.load (cell 15 6+6)))

def descendBody (rev : Bool) : Cmd :=
  .seq (.store (reg 6) (reg 19)) (.seq (.store (reg 6+1) (reg 15))
    (.seq (.set 19 (reg 6)) (.seq (.set 6 (reg 6+2)) (.seq (descendChild rev) (.set 17 (reg 17-1))))))
def descend (rev : Bool) : Cmd := .whileLt 0 (reg 17) (descendBody rev)
def descentRegisters : Finset ℕ := {6,15,17,19}

/-- A fixed native while loop descends either spine, returning the exact focus
and a persistent chain of its original ancestor addresses using two words per
level. Future allocation starts immediately after this chain. -/
def NativeSpineDescentSpec : Prop :=
  (∀ (rev : Bool) (R B top f h : ℕ) (tree : Node) (parents : List Node) (s : NatState),
    Good orderOps h tree → f≤h → top+2*f<R → s.mem 6=top → s.mem 17=f →
    placed B R top s.mem (s.mem 15) (encode tree) → stacked B R top s.mem (s.mem 19) parents →
    let route := spineRoute rev f tree
    ∃ (steps : ℕ) (d : NatState), steps≤8*f+1 ∧ BEval R (descend rev) s steps d ∧
      d.input=s.input ∧ d.output=s.output ∧ d.mem 6=top+2*f ∧ d.mem 17=0 ∧
      placed B R (top+2*f) d.mem (d.mem 15) (encode route.1) ∧
      stacked B R (top+2*f) d.mem (d.mem 19) (route.2++parents) ∧
      ∀j,j∉descentRegisters → (j<top ∨ top+2*f≤j) → d.mem j=s.mem j) ∧
  (∀rev,(descend rev).room)

end DynApproxIdx.Main.SignatureArena


