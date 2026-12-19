-- Prove2me | Definitions.hex_df.hex_1a.Def_CVQC_CCZOriginalRootHandoff
-- name    : CVQC_CCZOriginalRootHandoff
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T05:17:01.016501+00:00
-- url     : https://prove2.me/theorems/df1a5ab1-2872-5a38-83d9-8c05a78e6cbd
-- title:
--   CCZ Native Original Root Handoff
-- statement:
--   - **CCZ Native Original Root Handoff.** Unopened evaluation auxiliaries lie outside the original physical Section 10 tree on that root's roster.
--
--   The corresponding formal source is [Lem_QSampVerif_CCZNativeOriginalRootHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalRootHandoff.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalRootHandoff.lean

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

import Definitions.hex_55.hex_6a.Def_CVQC_TargetCircuit_2fc56cd748


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalRootHandoff


set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 3200000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open HNTest.NativeMeasurement
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Unopened evaluation auxiliaries lie outside the original physical
Section 10 tree on that root's roster. -/
theorem originalRootUntouched_away (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let keep := fun a : (Σ j : Fin (cczGlobalJobs depth before after).length,
        Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) =>
      FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length
    SupportedAwayFrom (Set.range P.place) (forestSelectedProduct F.originalWirePlacement keep F.preparedLeaf) := by
  intro F keep x y h
  let order := targetCCZSecretOrder before.length (FourRosterReplay.secrets P.tapes)
  have hx := P.selectedCCZInterval_targetAux gates reports hDigits hSlots A order
    (P.targetSecretOrder_eq_originalJobSecret gates reports hDigits hSlots) x
  have hy := P.selectedCCZInterval_targetAux gates reports hDigits hSlots A order
    (P.targetSecretOrder_eq_originalJobSecret gates reports hDigits hSlots) y
  change forestSelectedProduct F.originalWirePlacement keep F.preparedLeaf x = _ at hx
  change forestSelectedProduct F.originalWirePlacement keep F.preparedLeaf y = _ at hy
  rw [hx,hy]
  exact targetCCZFreshResource_congrBits _ _ _ _ _ _ (fun ⟨p,q⟩ => h _ (P.targetUseFresh_not_tree p q))

/-- The completed original root and the untouched selected Four
auxiliaries give the precise frozen CCZ resource consumed by the target.
Only the originally retired tree wires remain in the branch residue. -/
theorem originalRootHandoff (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (hDepth : 0 < depth) (first : ℕ) (state : NativeCCZKeyState v)
    (A : TargetCCZAuxiliaryBank v before.length depth P.roster)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks (PreparationTreeKind.reportPerm v P.π)) :
    let π := PreparationTreeKind.reportPerm v P.π
    let root := cczTreeRoot hDepth
    let actual := cczStateMembers (depth := depth) first state.verifierState
    let order := targetCCZSecretOrder before.length (FourRosterReplay.secrets P.tapes)
    let leafKeys (l : Fin (14^depth)) (r : Fin 3) := P.originalPacketPad (.inl (l,r)) hDigits
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let keep := fun a : (Σ j : Fin (cczGlobalJobs depth before after).length,
        Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) =>
      FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length
    let untouched := forestSelectedProduct F.originalWirePlacement keep F.preparedLeaf
    let resource := targetFrozenCCZResource P hDepth hDigits first state π order A
    member root = actual root →
    (∀ r : Fin 3, P.liveTreePad hDigits state (root.retainedPacket member r) = (R root).final (firstCandidateAddress r)) →
    (∀ n i, childInitialKeys n member split tracks π (R n) i =
      treeSourceKeys member split tracks π R leafKeys (n.childSource i)) →
    ∀ external : QState ambient, SupportedAwayFrom (Set.range P.place) external →
    ∃ ρ : QState ambient, SupportedWithin (Set.range P.place) ρ ∧
      SupportedAwayFrom (targetFrozenCCZWires P hDepth first state) ρ ∧
      P.honestTreePrefix member split tracks π R (cczTreeNodeOrder depth).length
        (fun x => P.physicalRootSeed member split tracks π R leafKeys x * (untouched x * external x)) =
      fun x => resource x * (ρ x * external x) := by
  intro π root actual order leafKeys F keep untouched resource hMember hPads hChildren external hExternal
  have hPacket (r : Fin 3) : root.retainedPacket member r = root.retainedPacket actual r := by
    unfold CCZTreeNode.retainedPacket
    rw [hMember]
  have hKept (x : Qubits ambient) : P.honestNodeKeptColumn root member split tracks π (R root) x =
      authenticatedMagicColumn π (state.live (targetCCZRootPlacement P hDepth first state)
        (targetCCZRootOrigin P hDepth first state hDigits)) (ambientPacketBasis (targetCCZRootPlacement P hDepth first state) x).1 := by
    unfold honestNodeKeptColumn
    have hKey : (R root).final ∘ firstCandidateAddress = state.live (targetCCZRootPlacement P hDepth first state)
        (targetCCZRootOrigin P hDepth first state hDigits) := by
      funext r
      rw [P.targetCCZRootPad_eq_liveTreePad hDepth first state hDigits r, ← hPacket r]
      exact (hPads r).symm
    rw [hKey]
    apply congrArg (authenticatedMagicColumn π _)
    funext r q
    rw [ambientPacketBasis_used,hPacket]
    rfl
  have hFootprint : P.treeTargetWires member hDepth = targetFrozenCCZWires P hDepth first state := by
    rw [← P.treeTargetWires_eq_frozen hDepth first state]
    unfold treeTargetWires
    apply congrArg (fun place => Set.range place ∪ Set.range P.targetUseFreshPlacement)
    funext q
    obtain ⟨⟨r,p⟩,rfl⟩ := (PreparationTreeKind.ccz.flattenedResource v).surjective q
    exact (P.retainedCCZTreeWires_at root member r p).trans
      ((congrArg (fun a => P.place (a,finProdFinEquiv p)) (hPacket r)).trans
        (P.retainedCCZTreeWires_at root actual r p).symm)
  have hUntouched : SupportedAwayFrom (Set.range P.place) untouched := P.originalRootUntouched_away gates reports hDigits hSlots A
  have hScope : targetFrozenCCZWires P hDepth first state ∩ Set.range P.place ⊆ P.treeTargetWires member hDepth :=
    fun _ w => hFootprint.symm ▸ w.1
  obtain ⟨ρ,hWithin,hAway,hOutput⟩ := P.physicalRootBlock_step member split tracks π R leafKeys hDepth _ hScope
    hChildren (fun x => untouched x * external x) (hUntouched.mul hExternal)
  refine ⟨ρ,hWithin,hAway,hOutput.trans ?_⟩
  funext x
  have hResource := P.targetFrozenCCZResource_eq_originalAux gates reports hDigits hSlots hDepth first state A x
  change resource x = _ * untouched x at hResource
  rw [hKept x,hResource]
  ac_rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


