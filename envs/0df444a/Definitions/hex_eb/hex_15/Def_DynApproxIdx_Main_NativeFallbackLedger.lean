-- Prove2me | Definitions.hex_eb.hex_15.Def_DynApproxIdx_Main_NativeFallbackLedger
-- name    : DynApproxIdx_Main_NativeFallbackLedger
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T09:15:48.520985+00:00
-- url     : https://prove2.me/theorems/eb1525d3-dfd9-522d-910a-387850b6687e
-- title:
--   The fallback image indexed by the number of edits
-- statement:
--   The fallback memory image after n edits, which bounds the counted heap cells outside the windows and the operation counter by X+n·E, is preserved by any change of the registers and of the operation counter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_93.hex_27.Def_DynApproxIdx_Main_NativeFallbackQueryOperation

namespace DynApproxIdx.Main.NativeFallbackLedger
open DynBrooks RangeTree.RAM SignatureArena OrderedNameTable
open FixedScaleController (header)
open NativeEnterRejectedMode (width)
open NativeRejectedLive (Live)
open NativeCellCountFrame (cellsIn)
open NativeFallbackImage (windows growth editCost queryCost)

/-- Heap cells outside the windows, other than the operation counter. -/
def counted (U inv M : ℕ) : Set ℕ := {j | 128 ≤ j ∧ j≠header+2 ∧ j∉windows U inv M}

/-- The memory image of the fallback mode after `n` edits: the live raw text of `T` with a
nonempty vocabulary and room for the remaining `N-n` edits, at most `X+n·E` nonzero counted
cells, and per-operation costs within `C`. It does not read the registers or the counter. -/
def FallbackAt {w : ℕ} (sc M X E N C n : ℕ) (T : List ℕ) (m : ℕ → BitVec w) : Prop :=
  ∃ (U inv B top : ℕ) (t : Table) (L : List ParseSymbol) (old : Table),
    Live (cap sc) U inv B top t L old T ⟨fun j=>(m j).toNat,[],[]⟩ ∧
    n ≤ N ∧ 0 < L.length ∧ L.length+(N-n)+8 ≤ U ∧ B ≤ sc+1 ∧ M ≤ U ∧
    top+(N-n)*E ≤ width U ∧
    cellsIn m (counted U inv M) ≤ (X+n*E : ℕ) ∧
    growth U M ≤ E ∧ editCost U M ≤ C ∧ queryCost M ≤ C

/-- The fallback image after `n` edits does not depend on the registers or the counter. -/
def Spec : Prop :=
  ∀ (w sc M X E N C n : ℕ) (T : List ℕ) (a b : ℕ → BitVec w),
    FallbackAt sc M X E N C n T a → (∀ j,128 ≤ j → j≠header+2 → b j=a j) → FallbackAt sc M X E N C n T b
end DynApproxIdx.Main.NativeFallbackLedger


