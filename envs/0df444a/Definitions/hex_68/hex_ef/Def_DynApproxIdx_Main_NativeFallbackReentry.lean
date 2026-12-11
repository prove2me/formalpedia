-- Prove2me | Definitions.hex_68.hex_ef.Def_DynApproxIdx_Main_NativeFallbackReentry
-- name    : DynApproxIdx_Main_NativeFallbackReentry
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T10:50:10.980783+00:00
-- url     : https://prove2.me/theorems/68ef0b10-0ac8-5e65-a9b8-c8669805d834
-- title:
--   Handing an operation over to the fallback mode by re-entering its slot
-- statement:
--   Off the good event, if a run of the installed machine reaches without completing a configuration at the slot entry of the current operation that holds the decoded operation, its header and the edit-indexed fallback image of the current text, then the operation completes within the space bound, with a correct answer for queries, and the next state satisfies every image containing the fallback image.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_3e.hex_93.Def_DynApproxIdx_Main_NativeFallbackLedgerOperations

namespace DynApproxIdx.Main.NativeFallbackReentry
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc Result Header)
open NativeAssembleFixedScale (RunHandler)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeFallbackImage (Fits)
open NativeFallbackLedger (FallbackAt)
open NativeFallbackQueryOperation (machineOf hardPc)

/-- A good-path handler may hand an operation over to the fallback mode by re-entering its slot:
if, off the good event, a run from `u` reaches without completing a configuration `u'` that holds
the decoded operation at the slot entry, the header of operation `i`, and the edit-indexed
fallback image of the current text (in particular the sticky flag), then the gate routes to the
fallback and the whole operation completes within the space and keeps the image. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program) (k : ℕ) (σ : List Op) (w sc M X E N C : ℕ)
    (image : Image w) (η : ℕ→BitVec w) (good : Prop) (space budget : ℝ) (i : ℕ) (o : Op)
    (u u' : Config w) (c₁ : ℕ),
    let next:=startPc levels power
    let T:=textAt σ i
    let R:=machineOf levels power goodEdit goodQuery
    Fits sc w M N k σ i o → ¬good →
    (∀ es ts coins m,FallbackAt sc M X E N C es.length ts m → image es ts coins m) →
    ((129+X+N*E+2*M+8+C : ℕ) : ℝ) ≤ space →
    (∀ κ P,o=.qry κ P → directCount k T.length P.length κ=none) →
    run R η u c₁=u' → (∀ j<c₁,¬IsCompleted R (run R η u j)) →
    (∀ j≤c₁,LeReal (usedCells (run R η u j)) space) → u'.output=u.output →
    Result next (endPc next) (hardPc levels power goodEdit) o k i T [] (feed u' o.words) u' →
    Header u' k T.length i → FallbackAt sc M X E N C (editHistory σ i).length T u'.mem →
    RunHandler R η (Invariant image σ k next) i k T o space budget good u
end DynApproxIdx.Main.NativeFallbackReentry


