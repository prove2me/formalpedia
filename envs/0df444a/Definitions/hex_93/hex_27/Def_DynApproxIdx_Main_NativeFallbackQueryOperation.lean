-- Prove2me | Definitions.hex_93.hex_27.Def_DynApproxIdx_Main_NativeFallbackQueryOperation
-- name    : DynApproxIdx_Main_NativeFallbackQueryOperation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T08:32:07.271348+00:00
-- url     : https://prove2.me/theorems/9327ee74-5f78-5096-95bc-951be03620b0
-- title:
--   A residual query in the fallback mode of the installed machine
-- statement:
--   In the fallback mode of the installed fixed-scale machine, a residual query handed to the query slot runs the exact fallback, completes with a correct answer within the space bound, and leaves the fallback image of the same text for the next operation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_93.hex_b7.Def_DynApproxIdx_Main_NativeFallbackImage
import Definitions.hex_f5.hex_e8.Def_DynApproxIdx_Main_NativeRejectedLiveQuery

namespace DynApproxIdx.Main.NativeFallbackQueryOperation
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (machine startPc endPc commitPc)
open NativeAssembleCoinFixedScale (Handoff)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Invariant)
open NativeFallbackEditFrame (base)
open NativeFallbackImage (Fallback Fits)

/-- The installed machine with the given good-path handlers. -/
def machineOf (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) : Program :=
  machine levels power (NativeInstallUpdateHandlers.updates (commitPc (startPc levels power)) goodEdit)
    (fun hard=>NativeFixedScaleResidualHandler.handler base hard (commitPc (startPc levels power)) goodQuery)

def hardPc (levels power : ℕ) (goodEdit : ℕ→Program) :=
  endPc (startPc levels power)+
    (NativeInstallUpdateHandlers.updates (commitPc (startPc levels power)) goodEdit (endPc (startPc levels power))).length

/-- In the fallback mode, a residual query handed to the query slot runs the exact fallback,
answers correctly, stays within the space, and leaves the fallback image of the same text for
the next operation. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op) (w sc M X E N C : ℕ)
    (image : Image w) (η : ℕ→BitVec w) (good : Prop) (space budget : ℝ) (i : ℕ) (κ : QKind) (P : List ℕ)
    (v u : Config w),
    let next:=startPc levels power
    let T:=textAt σ i
    Fits sc w M N k σ i (.qry κ P) → directCount k T.length P.length κ=none → ¬good →
    (∀ es ts coins m,Fallback sc M X E N C ts m → image es ts coins m) →
    ((128+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space →
    Invariant image σ k next i v → Fallback sc M X E N C T v.mem →
    Handoff next (endPc next) (hardPc levels power goodEdit) k i (.qry κ P) T space v u →
    RunHandler (machineOf levels power goodEdit goodQuery) η (Invariant image σ k next) i k T (.qry κ P) space budget good u
end DynApproxIdx.Main.NativeFallbackQueryOperation


