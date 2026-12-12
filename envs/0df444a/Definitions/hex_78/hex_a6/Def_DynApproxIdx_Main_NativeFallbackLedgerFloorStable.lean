-- Prove2me | Definitions.hex_78.hex_a6.Def_DynApproxIdx_Main_NativeFallbackLedgerFloorStable
-- name    : DynApproxIdx_Main_NativeFallbackLedgerFloorStable
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T20:37:01.919919+00:00
-- url     : https://prove2.me/theorems/78a63a18-5723-55ab-8ea5-9e956538910a
-- title:
--   Fallback ledger stability with a reserved cursor floor
-- statement:
--   Changing registers and the operation counter leaves a fallback ledger image, including a reserved lower bound on its heap cursor, unchanged.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Section 9.

import Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger

namespace DynApproxIdx.Main.NativeFallbackLedgerFloorStable
open DynBrooks RangeTree.RAM
open NativeFallbackLedger (counted)
open NativeRejectedLive (Live)
open NativeCellCountFrame (cellsIn)
open NativeFallbackImage (growth editCost queryCost)
open NativeEnterRejectedMode (width)
open FixedScaleController (header)

def FallbackAtFloor {w : ℕ} (floor sc M X E N C n : ℕ) (T : List ℕ)
    (m : ℕ → BitVec w) : Prop :=
  ∃ (U inv B top : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
    (old : OrderedNameTable.Table),
    Live (cap sc) U inv B top t L old T ⟨fun j => (m j).toNat, [], []⟩ ∧
    n ≤ N ∧ 0 < L.length ∧ L.length + (N-n) + 8 ≤ U ∧ B ≤ sc+1 ∧ M ≤ U ∧
    top + (N-n)*E ≤ width U ∧
    cellsIn m (counted U inv M) ≤ (X+n*E : ℕ) ∧
    growth U M ≤ E ∧ editCost U M ≤ C ∧ queryCost M ≤ C ∧ floor ≤ top

/-- Changing registers and the operation counter leaves both the fallback ledger and its
reserved heap-cursor floor unchanged. -/
def Spec : Prop :=
  ∀ (w floor sc M X E N C n : ℕ) (T : List ℕ) (a b : ℕ → BitVec w),
    FallbackAtFloor floor sc M X E N C n T a →
    (∀ j, 128 ≤ j → j ≠ FixedScaleController.header + 2 → b j = a j) →
    FallbackAtFloor floor sc M X E N C n T b

end DynApproxIdx.Main.NativeFallbackLedgerFloorStable


