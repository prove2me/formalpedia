-- Prove2me | Definitions.hex_72.hex_24.Def_DynApproxIdx_Main_NativeFallbackLedgerEditFloor
-- name    : DynApproxIdx_Main_NativeFallbackLedgerEditFloor
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T20:45:07.045579+00:00
-- url     : https://prove2.me/theorems/72248fdf-7ba9-532f-81c7-ba5a0b0e89ed
-- title:
--   Fallback ledger edit preservation with a cursor floor
-- statement:
--   A fallback update handler preserves a raw-text ledger and its resource bounds through one edit, including a lower bound on the heap cursor. The cursor floor is preserved because the raw replacement appends its new records after the previous cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Section 9.

import Definitions.hex_2f.hex_87.Def_DynApproxIdx_Main_NativeFallbackLedgerEdit
import Definitions.hex_ca.hex_90.Def_DynApproxIdx_Main_NativeRejectedEditHandlerFloor

namespace DynApproxIdx.Main.NativeFallbackLedgerEditFloor
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc)
open NativeAssembleFixedScale (RunHandler)
open NativeAssembleCoinFixedScale (Handoff)
open NativeDirectFixedScaleInvariant (Image Invariant)
open NativeDirectFixedScaleInvariant (editHistory)
open NativeFallbackImage (Fits)
open NativeFallbackQueryOperation (machineOf hardPc)
open NativeLetterIngress (Edit)
open NativeRejectedLive (Live)
open NativeFallbackImage (growth editCost queryCost)
open NativeEnterRejectedMode (width)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open FixedScaleController (header)

/-- A fallback ledger image with a reserved lower bound on its heap cursor. The same witness
supplies both the ordinary fallback-capacity fields and the cursor floor. -/
def FallbackAtFloor {w : ℕ} (floor sc M X E N C n : ℕ) (T : List ℕ)
    (m : ℕ → BitVec w) : Prop :=
  ∃ (U inv B top : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
    (old : OrderedNameTable.Table),
    Live (cap sc) U inv B top t L old T ⟨fun j => (m j).toNat, [], []⟩ ∧
    n ≤ N ∧ 0 < L.length ∧ L.length + (N-n) + 8 ≤ U ∧ B ≤ sc+1 ∧ M ≤ U ∧
    top + (N-n)*E ≤ width U ∧
    cellsIn m (counted U inv M) ≤ (X+n*E : ℕ) ∧
    growth U M ≤ E ∧ editCost U M ≤ C ∧ queryCost M ≤ C ∧ floor ≤ top

/-- Fallback-mode edit handling preserves an image when each fallback-ledger state carries a
cursor floor. The cursor-floor premise and conclusion are linked to the same concrete fallback
witness, so the raw edit's monotonicity can transport the invariant. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op)
    (w sc M X E N C floor : ℕ) (image : Image w) (η : ℕ→BitVec w) (good : Prop)
    (space budget : ℝ) (i p : ℕ) (e : Edit) (v u : Config w),
    let next := startPc levels power
    let T := textAt σ i
    Fits sc w M N k σ i (e.operation p) → ¬good →
    (∀ es ts coins m, FallbackAtFloor floor sc M X E N C es.length ts m →
      image es ts coins m) →
    ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space →
    Invariant image σ k next i v →
    FallbackAtFloor floor sc M X E N C (editHistory σ i).length T v.mem →
    Handoff next (endPc next) (hardPc levels power goodEdit) k i (e.operation p) T space v u →
    RunHandler (machineOf levels power goodEdit goodQuery) η
      (Invariant image σ k next) i k T (e.operation p) space budget good u

end DynApproxIdx.Main.NativeFallbackLedgerEditFloor


