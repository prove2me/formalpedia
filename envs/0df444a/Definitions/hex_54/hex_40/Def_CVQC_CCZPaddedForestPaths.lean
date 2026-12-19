-- Prove2me | Definitions.hex_54.hex_40.Def_CVQC_CCZPaddedForestPaths
-- name    : CVQC_CCZPaddedForestPaths
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T03:44:19.018064+00:00
-- url     : https://prove2.me/theorems/5440a18c-bee2-5904-affa-cb26cc04e746
-- title:
--   CCZ Padded Forest Reports and Prepared Paths
-- statement:
--   The padded reports of the original CCZ forest have the mass of the corresponding chronological readout. The prepared path uses the original node clock and chronological state trajectory.
--
--   Lean formal source: [Lem_QSampVerif_ProtocolCCZPaddedForestReports](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZPaddedForestReports.lean), [Lem_QSampVerif_ProtocolCCZPreparedPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZPreparedPath.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZPaddedForestReports.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_d3.hex_ec.Def_CVQC_CCZ_de18758783
import Definitions.hex_9d.hex_08.Def_CVQC_CCZ_f2bdc1e53f


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZPaddedForestReports


set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open HonestSourceEval
open scoped Classical

noncomputable section

/-- Render the strict physical report of each node at its actual root,
node and round positions in the original verifier. -/
def literalRenderForestReports {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word)) :
    (Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) ↪
      (Fin R.horizon → Word) :=
  (R.literalForestReportTable (OriginalNodeRecords v)).symm.toEmbedding.trans (R.literalRenderNodeReports pad)

theorem literalRenderForestReports_at {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) {Word : Type*}
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word))
    (raw : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) (k : Fin cczDistillationNodeRounds) :
    R.literalRenderForestReports pad raw (finProdFinEquiv (R.literalForestNodeEquiv (j,node),k)) = pad (raw j node) k := by
  unfold literalRenderForestReports
  rw [Function.Embedding.trans_apply,literalRenderNodeReports_at]
  apply congrArg (fun q => pad q k)
  change (R.literalForestReportTable (OriginalNodeRecords v)).symm raw (R.literalForestNodeEquiv (j,node)) = raw j node
  have h := congrFun (congrFun ((R.literalForestReportTable _).apply_symm_apply raw) j) node
  simpa only [literalForestReportTable_apply] using h

/-- Strict raw forest weights transport to the literal padded arrays
with the same total, using each accepted array once. -/
theorem literalRenderForestReports_mass {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    {Word : Type} [Fintype Word] [Fintype (OriginalNodeRecords v)]
    (pad : OriginalNodeRecords v ↪ (Fin cczDistillationNodeRounds → Word))
    (valid : (Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) → Prop)
    (weight : (Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → OriginalNodeRecords v) → ℝ) :
    let render := R.literalRenderForestReports pad
    (∑ q : Fin R.horizon → Word, if h : ∃ a, render a = q ∧ valid a then weight h.choose else 0) =
      ∑ a, if valid a then weight a else 0 := by
  classical
  intro render
  let ok a (_ : Unit) : Prop := valid a
  have hw := nativePaddedUse_sum ok render (fun a _ => weight a)
  refine Eq.trans ?_ (Eq.trans hw ?_)
  · apply Finset.sum_congr rfl
    intro q _
    by_cases h : ∃ a, render a = q ∧ valid a
    · let h' : ∃ a, render a = q ∧ ∃ s, ok a s := ⟨h.choose,h.choose_spec.1,(),h.choose_spec.2⟩
      rw [dif_pos h,dif_pos h']
      exact congrArg weight (render.injective (h.choose_spec.1.trans h'.choose_spec.1.symm))
    · have h' : ¬ ∃ a, render a = q ∧ ∃ s, ok a s := fun he => h ⟨he.choose,he.choose_spec.1,he.choose_spec.2.choose_spec⟩
      rw [dif_neg h,dif_neg h']
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : valid a
    · rw [if_pos h,dif_pos (show ∃ s, ok a s from ⟨(),h⟩)]
    · have hn : ¬ ∃ s, ok a s := fun he => h he.choose_spec
      rw [if_neg h,dif_neg hn]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZPreparedPath


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeProgramEncoding NativeEvalProgram

private theorem cvqcPrivate2_evalProgram_eq_of_circuit_eq {ambient gates reports : ℕ} {E F : EvalCircuit}
    (h : E = F) (hE : E.N ≤ ambient) (hF : F.N ≤ ambient) :
    evalProgram ambient gates reports E hE = evalProgram ambient gates reports F hF := by
  subst F
  rfl

/-- The physical records and local state paths of the original
prepared nodes are the command and reply ledger of the real verifier. -/
theorem literalPreparedPath {v depth ambient lam gates reports : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (boundary : Fin (R.nodes+1) → NativeCCZKeyState v)
    (nodePath : Fin R.nodes → Fin (cczDistillationNodeRounds+1) → NativeCCZKeyState v)
    (record : Fin R.nodes → Fin cczDistillationNodeRounds → SharedEvalRecord ambient gates reports)
    (hGlue : ∀ i, nodePath i 0 = boundary i.castSucc ∧ nodePath i 154 = boundary i.succ) :
    (∀ (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
      (k : Fin cczDistillationNodeRounds),
      let i := R.literalForestNodeEquiv (j,node)
      let P := B.originalCCZBlock (hJobs.symm.trans (R.rootAt j).jobsEq)
      let s := nodePath i k.castSucc
      let r := record i k
      r.circuit = P.roundEval split tracks node (cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState) k ∧
      P.roundAdvance split tracks node (j.val*cczDistillationNodes depth) R.π R.orders B.keyDigits
        k (List.ofFn r.reply) s = some (nodePath i k.succ)) →
    let flat := (R.literalNodeReplyTable (SharedEvalRecord ambient gates reports)).symm record
    ∃ trace : ℕ → NativeCCZKeyState v, trace 0 = boundary 0 ∧ trace R.horizon = boundary (Fin.last R.nodes) ∧
      ∀ r : Fin R.horizon,
        R.advance split tracks r.val (List.ofFn (flat r).reply) (trace r.val) = some (trace (r.val+1)) ∧
        R.command split tracks r.val gates reports r.isLt (trace r.val) =
          evalProgram ambient gates reports (flat r).circuit (flat r).dataFits := by
  intro hLocal flat
  have hFlat (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
      flat (finProdFinEquiv (i,k)) = record i k :=
    congrFun (congrFun ((R.literalNodeReplyTable _).apply_symm_apply record) i) k
  have hClock (i : Fin R.nodes) (k : Fin cczDistillationNodeRounds) :
      let r : Fin R.horizon := finProdFinEquiv (i,k)
      R.advance split tracks r.val (List.ofFn (flat r).reply) (nodePath i k.castSucc) = some (nodePath i k.succ) ∧
      R.command split tracks r.val gates reports r.isLt (nodePath i k.castSucc) =
        evalProgram ambient gates reports (flat r).circuit (flat r).dataFits := by
    obtain ⟨⟨j,node⟩,rfl⟩ := R.literalForestNodeEquiv.surjective i
    let i := R.literalForestNodeEquiv (j,node)
    intro r
    have hAt := hLocal j node k
    have hNative := R.literalPreparedNodeRound B hJobs hRoster split tracks j node k
      (List.ofFn (record i k).reply) (nodePath i k.castSucc) B.keyDigits
    have hReply : flat r = record i k := hFlat i k
    constructor
    · rw [hReply]
      exact hNative.1.trans hAt.2
    · rw [hReply]
      exact (hNative.2 gates reports).trans (cvqcPrivate2_evalProgram_eq_of_circuit_eq hAt.1.symm _ _)
  obtain ⟨trace,hStart,hEnd,hState,hSteps⟩ := R.literalChronologicalStatePath split tracks (fun r => (flat r).reply)
    boundary nodePath hGlue (fun i k => (hClock i k).1)
  refine ⟨trace,hStart,hEnd,fun r => ⟨hSteps r,?_⟩⟩
  obtain ⟨⟨i,k⟩,rfl⟩ := (finProdFinEquiv : Fin R.nodes × Fin cczDistillationNodeRounds ≃ Fin R.horizon).surjective r
  rw [hState i k]
  exact (hClock i k).2

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end


