-- Prove2me | Definitions.hex_9b.hex_5a.Def_DynApproxIdx_Main_CommandStoreFrame
-- name    : DynApproxIdx_Main_CommandStoreFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:31:28.560124+00:00
-- url     : https://prove2.me/theorems/9b5a6f55-aab8-580c-930f-8bd7a3cd3806
-- title:
--   Bound compiled word-RAM space for commands with a fixed set of destinations
-- statement:
--   If a command only writes heap words in a reserved finite set, all instruction prefixes preserve every other heap word and use at most that many additional heap cells.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink

namespace DynApproxIdx.Main.CommandStoreFrame
open RangeTree.RAM DynBrooks

/-- Source operations preserve the caller's layout invariant, and each
indirect store stays inside the reserved finite set of heap destinations. -/
def Safe (layout : (ℕ→ℕ)→Prop) (heap : Finset ℕ) : Cmd → Prop
  | .skip | .write _ => True
  | .set r e => ∀ m,layout m → layout (Function.update m r (e.eval m))
  | .read r => ∀ m x,layout m → layout (Function.update m r x)
  | .store a e => ∀ m,layout m → a.eval m ∈ heap ∧ layout (Function.update m (a.eval m) (e.eval m))
  | .seq x y | .ifLt _ _ x y => Safe layout heap x ∧ Safe layout heap y
  | .whileLt _ _ x => Safe layout heap x

def Spec : Prop :=
  ∀ (cmd : Cmd) (σ w : ℕ) (layout : (ℕ→ℕ)→Prop) (heap : Finset ℕ) (s t : NatState) (n : ℕ),
    layout s.mem → Safe layout heap cmd → cmd.room →
    (8*(cmd.degree+1))*Nat.clog 2 (σ+3) ≤ w → BEval (cap σ) cmd s n t →
    ∀ (P : Program) (η : ℕ→BitVec w) (pc : ℕ) (c : Config w),
      c.pc=pc → At P pc (cmd.emit.code pc) → Matches s (view c) →
      ∃ k,k ≤ (cmd.emit.size+2)*n ∧ (run P η c k).pc=pc+cmd.emit.size ∧ Matches t (view (run P η c k)) ∧ layout t.mem ∧
        (∀ j < k,pc ≤ (run P η c j).pc ∧ (run P η c j).pc < pc+cmd.emit.size ∧ ¬ IsCompleted P (run P η c j)) ∧
        ∀ j ≤ k,(run P η c j).coinPos=c.coinPos ∧
          (∀ a,128 ≤ a → a ∉ heap → (run P η c j).mem a=c.mem a) ∧
          usedCells (run P η c j)≤usedCells c+(128+heap.card : ℕ)

end DynApproxIdx.Main.CommandStoreFrame


