-- Prove2me | Definitions.hex_49.hex_a2.Def_DynApproxIdx_Main_NativeFallbackEditOperation
-- name    : DynApproxIdx_Main_NativeFallbackEditOperation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T09:10:01.593567+00:00
-- url     : https://prove2.me/theorems/49a25b95-5081-5a8e-9e91-3418043280f4
-- title:
--   An edit in the fallback mode of the installed machine
-- statement:
--   In the fallback mode of the installed fixed-scale machine, an insertion or deletion handed to the update slot runs the fallback edit on the live raw text, completes within the space bound, and leaves the fallback image of the edited text, with one more operation counted, for the next operation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_93.hex_27.Def_DynApproxIdx_Main_NativeFallbackQueryOperation

namespace DynApproxIdx.Main.NativeFallbackEditOperation
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Invariant)
open NativeFallbackImage (Fallback Fits)
open NativeFallbackQueryOperation (machineOf hardPc)
open NativeLetterIngress (Edit)

/-- In the fallback mode, an edit handed to the update slot runs the fallback edit on the live
raw text, stays within the space, and leaves the fallback image of the edited text for the next
operation. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op) (w sc M X E N C : ℕ)
    (image : Image w) (η : ℕ→BitVec w) (good : Prop) (space budget : ℝ) (i : ℕ) (e : Edit)
    (v u : Config w),
    let next:=startPc levels power
    let T:=textAt σ i
    Fits sc w M N k σ i (e.operation i) → ¬good →
    (∀ es ts coins m,Fallback sc M X E N C ts m → image es ts coins m) →
    ((128+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space →
    Invariant image σ k next i v → Fallback sc M X E N C T v.mem →
    Handoff next (endPc next) (hardPc levels power goodEdit) k i (e.operation i) T space v u →
    RunHandler (machineOf levels power goodEdit goodQuery) η (Invariant image σ k next) i k T (e.operation i) space budget good u
end DynApproxIdx.Main.NativeFallbackEditOperation


