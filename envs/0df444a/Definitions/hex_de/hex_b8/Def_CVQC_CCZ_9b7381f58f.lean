-- Prove2me | Definitions.hex_de.hex_b8.Def_CVQC_CCZ_9b7381f58f
-- name    : CVQC_CCZ_9b7381f58f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:34:11.976867+00:00
-- url     : https://prove2.me/theorems/deb8ac74-bd0f-5da6-a9d9-45681d86a047
-- title:
--   CCZ Native Original Prepared Packet Product
-- statement:
--   - **CCZ Native Original Prepared Packet Product.** Every original auxiliary packet belongs to exactly one of the 271 original preparation roots with its literal within-resource index.
--   - **CCZ Original Boundary Pad Slots.** Completed original nodes are precisely the root-major ledger prefix.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalPreparedPacketProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPreparedPacketProduct.lean), [Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadSlots](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadSlots.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPreparedPacketProduct.lean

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

import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513
import Definitions.hex_72.hex_9b.Def_CVQC_CCZ_181f228003
import Definitions.hex_7d.hex_45.Def_CVQC_CCZ_8e7c75bceb
import Definitions.hex_1f.hex_c9.Def_CVQC_CCZ_2e87b9e8a0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalPreparedPacketProduct


set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

/-- Every original auxiliary packet belongs to exactly one of the 271
original preparation roots with its literal within-resource index. -/
def originalCCZPreparedAuxPacketEquiv : (Σ j : CCZPreparedAuxJob, Fin j.kind.logicalWires) ≃ CCZNodeAuxPacket :=
  let E : (Σ j : CCZPreparedAuxJob, Fin j.kind.logicalWires) ≃ CCZPreparedAuxPacket :=
    ⟨fun a => a.1.packet a.2,
      (fun
        | .inl j => ⟨.inl j,(0 : Fin 1)⟩
        | .inr (.inl j) => ⟨.inr (.inl j),(0 : Fin 1)⟩
        | .inr (.inr (.inl (j,r))) => ⟨.inr (.inr (.inl j)),r⟩
        | .inr (.inr (.inr (j,r))) => ⟨.inr (.inr (.inr j)),PreparationTreeKind.cnotGadgetEndpoints r⟩),
      (by
        rintro ⟨j,r⟩
        rcases j with j | (j | (j | j))
        · change Fin 1 at r
          have h := Subsingleton.elim r (0 : Fin 1)
          cases h
          rfl
        · change Fin 1 at r
          have h := Subsingleton.elim r (0 : Fin 1)
          cases h
          rfl
        · rfl
        · change Fin (16*2) at r
          change (⟨.inr (.inr (.inr j)),PreparationTreeKind.cnotGadgetEndpoints
            (PreparationTreeKind.cnotGadgetEndpoints.symm r)⟩ : Σ j : CCZPreparedAuxJob, Fin j.kind.logicalWires) = _
          rw [Equiv.apply_symm_apply]),
      (by
        rintro (a | (a | (⟨a,r⟩ | ⟨a,r⟩)))
        · rfl
        · rfl
        · rfl
        · change Sum.inr (Sum.inr (Sum.inr (a,PreparationTreeKind.cnotGadgetEndpoints.symm
            (PreparationTreeKind.cnotGadgetEndpoints r)))) = _
          rw [Equiv.symm_apply_apply])⟩
  E.trans cczPreparedAuxPacketEquiv.symm

theorem originalCCZPreparedAuxPacketEquiv_at (j : CCZPreparedAuxJob) (r : Fin j.kind.logicalWires) :
    originalCCZPreparedAuxPacketEquiv ⟨j,r⟩ = j.nodePacket r := rfl

/-- The norm of a product of independent prepared groups is precisely
the product of the group norms, including the original auxiliary
jobs whose word widths vary with their resource kind. -/
theorem originalCCZPacketProduct_weight {v : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (ψ : ∀ i, (J i → Report v) → ℂ) :
    nativePlainMass (fun x : (Σ i, J i) → Report v => ∏ i, ψ i (fun r => x ⟨i,r⟩)) =
      ∏ i, nativePlainMass (ψ i) := by
  let E := Equiv.piCurry (fun (i : I) (_ : J i) => Report v)
  let w (i : I) (x : J i → Report v) := ‖ψ i x‖ ^ 2
  unfold nativePlainMass
  simp only [norm_prod,← Finset.prod_pow]
  have he : (∑ x : (Σ i, J i) → Report v, ∏ i, w i (fun r => x ⟨i,r⟩)) =
      ∑ x : ∀ i, J i → Report v, ∏ i, w i (x i) :=
    E.symm.sum_comp (fun x => ∏ i, w i (fun r => x ⟨i,r⟩)) |>.symm
  exact he.trans (Fintype.prod_sum w).symm

/-- Relabeling all original packet coordinates preserves their joint
pad action, including rows that are entangled across the chart. -/
theorem packetBankPadMatrix_at_equiv {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {v : ℕ} (E : A ≃ B) (π : Equiv.Perm (Positions v)) (k : B → Pad (Positions v))
    (ψ : (B → Report v) → ℂ) (x : B → Report v) :
    (packetBankPadMatrix π k *ᵥ ψ) x =
      (packetBankPadMatrix π (k ∘ E) *ᵥ fun a => ψ (a ∘ E.symm)) (x ∘ E) := by
  simp only [packetBankPadMatrix_mulVec,applyPacketPads,Function.comp_apply]
  change (∏ j : B, sign ((k j).z ⬝ᵥ (x j + (k j).x))) * _ =
    (∏ j : A, sign ((k (E j)).z ⬝ᵥ (x (E j) + (k (E j)).x))) * _
  rw [E.prod_comp (fun j => sign ((k j).z ⬝ᵥ (x j + (k j).x)))]
  apply congrArg (_ * ·)
  apply congrArg ψ
  funext j
  simp only [Function.comp_apply,E.apply_symm_apply]

/-- Independent original packet pads applied to the entire prepared
frontier act on every original variable-width group at its own
physical packet coordinates. -/
theorem originalCCZPacketProduct_pad {v : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {J : I → Type*} [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    (π : Equiv.Perm (Positions v)) (k : (Σ i, J i) → Pad (Positions v))
    (ψ : ∀ i, (J i → Report v) → ℂ) (x : (Σ i, J i) → Report v) :
    (packetBankPadMatrix π k *ᵥ (fun z => ∏ i, ψ i (fun r => z ⟨i,r⟩))) x =
      ∏ i, (packetBankPadMatrix π (fun r => k ⟨i,r⟩) *ᵥ ψ i) (fun r => x ⟨i,r⟩) := by
  simp only [packetBankPadMatrix_mulVec,applyPacketPads,Fintype.prod_sigma,Finset.prod_mul_distrib]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalBoundaryPadSlots


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9900
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection NativeFixedTranscript
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

private abbrev cvqcPrivate2_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate2_Roots (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

/-- Completed original nodes are precisely the root-major ledger prefix. -/
theorem mem_originalCCZTreePrefix (past : ℕ) (j : cvqcPrivate2_Roots R) (node : CCZTreeNode depth) :
    node ∈ R.originalCCZTreePrefix past j ↔ (R.literalForestNodeEquiv (j,node)).val < past := by
  rw [R.literalForestNodeEquiv_val]
  let first := j.val*cczDistillationNodes depth
  let rows := cczTreeNodeOrder depth
  change node ∈ rows.take (past-first) ↔ first+(cczTreeNodeOrdinal node).val < past
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp h
    have hCut : i < past-first := by rw [List.length_take] at hi; omega
    have hRow : i < rows.length := by rw [List.length_take] at hi; omega
    have hk : rows[i]'hRow = node := by simpa only [List.getElem_take] using he
    have ho : (cczTreeNodeOrdinal node).val = i :=
      (congrArg (fun x => rows.idxOf x) hk).symm.trans ((cczTreeNodeOrder_nodup depth).idxOf_getElem i hRow)
    rw [ho]
    omega
  · intro h
    let i := (cczTreeNodeOrdinal node).val
    have hRow : i < rows.length := (cczTreeNodeOrdinal node).isLt.trans_eq (cczTreeNodeOrder_length depth).symm
    have hCut : i < (rows.take (past-first)).length := by rw [List.length_take]; omega
    exact List.mem_iff_getElem.mpr ⟨i,hCut,List.getElem_take.trans (cczTreeNodeOrdinal_at node)⟩

/-- The native packet slots still live at one completed-node boundary, together with all
later-node slots under the already fixed earlier member selections. -/
def boundaryPadSlots (past : ℕ) (old : cvqcPrivate2_Roots R → CCZPublicMembers depth) : Set ℕ :=
  {w | ∃ (j : cvqcPrivate2_Roots R) (source : MagicSource depth) (r : Fin 3), source ∈ cczLiveSources (R.originalCCZTreePrefix past j) ∧
    R.ledgerPadSlot (j,source.packet (old j) r) = w} ∪
  {w | ∃ (j : cvqcPrivate2_Roots R) (node : CCZTreeNode depth) (_hNode : node ∉ R.originalCCZTreePrefix past j)
    (member : CCZPublicMembers depth) (_hMember : ∀ n ∈ R.originalCCZTreePrefix past j, member n = old j n)
    (a : CCZTreePacket depth) (_hPacket : a ∈ node.honestNodePackets member), R.ledgerPadSlot (j,a) = w}

private theorem cvqcPrivate2_roundRoot_node_rank (clock : ℕ) (h : clock < R.horizon) :
    (R.literalForestNodeEquiv (R.roundRoot clock h,R.nodeAt clock h)).val = clock/cvqcPrivate2_Rounds := by
  rw [R.literalForestNodeEquiv_val,R.nodeAt_ordinal]
  change clock/cvqcPrivate2_Rounds/cczDistillationNodes depth*cczDistillationNodes depth+clock/cvqcPrivate2_Rounds%cczDistillationNodes depth = clock/cvqcPrivate2_Rounds
  rw [Nat.mul_comm (clock/cvqcPrivate2_Rounds/cczDistillationNodes depth)]
  exact Nat.div_add_mod _ _

/-- Completed original control cells determine the same physical member choices at every later admitted prefix. -/
theorem stateAt_completedMembers (past clock cap offset : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (tr : Transcript) (s t : NativeCCZKeyState v) (hTime : offset+clock ≤ tr.length)
    (hHorizon : clock ≤ R.horizon) (hAfter : past*cvqcPrivate2_Rounds ≤ clock)
    (hs : R.stateAt split tracks offset cap (tr.take (offset+past*cvqcPrivate2_Rounds)) = some s)
    (ht : R.stateAt split tracks offset cap (tr.take (offset+clock)) = some t)
    (j : cvqcPrivate2_Roots R) (n : CCZTreeNode depth) (hn : n ∈ R.originalCCZTreePrefix past j) :
    cczStateMembers (j.val*cczDistillationNodes depth) t.verifierState n =
      cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState n := by
  have hOrdinal := (R.mem_originalCCZTreePrefix past j n).1 hn
  rw [R.literalForestNodeEquiv_val] at hOrdinal
  let rank := j.val*cczDistillationNodes depth+(cczTreeNodeOrdinal n).val
  funext i g
  have hSignal : cczControlSignalAt rank i g < past*cvqcPrivate2_Rounds := by
    have hIndex := (nativeCCZControlReportIndex g).isLt
    have hi := i.isLt
    change rank*154+(1+10*i.val+(nativeCCZControlReportIndex g).val) < past*154
    change rank < past at hOrdinal
    omega
  exact (R.stateAt_member_of_final split tracks offset cap clock (past*cvqcPrivate2_Rounds) tr hTime hHorizon hAfter s t
    hs ht rank i g).trans (if_pos hSignal) |>.symm

/-- An admitted later prefix preserves all literal member choices already disclosed
at the start of the suffix. Its actual round only accesses the boundary's live slots. -/
theorem boundaryPadSlots_coversRound (past clock cap offset : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (tr : Transcript) (s t : NativeCCZKeyState v) (hTime : offset+clock ≤ tr.length)
    (hAfter : past*cvqcPrivate2_Rounds ≤ clock)
    (hs : R.stateAt split tracks offset cap (tr.take (offset+past*cvqcPrivate2_Rounds)) = some s)
    (ht : R.stateAt split tracks offset cap (tr.take (offset+clock)) = some t) :
    let old (j : cvqcPrivate2_Roots R) : CCZPublicMembers depth := cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    R.coversRoundPadSlots (R.boundaryPadSlots past old) clock t := by
  intro old hr
  let j := R.roundRoot clock hr
  let curr : CCZPublicMembers depth := cczStateMembers (j.val*cczDistillationNodes depth) t.verifierState
  let node := R.nodeAt clock hr
  change ∀ a ∈ node.honestNodePackets curr, R.ledgerPadSlot (j,a) ∈ R.boundaryPadSlots past old
  intro a ha
  have hRank : past ≤ (R.literalForestNodeEquiv (j,node)).val := by
    rw [R.cvqcPrivate2_roundRoot_node_rank clock hr]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < cvqcPrivate2_Rounds)).2 hAfter
  have hNew : node ∉ R.originalCCZTreePrefix past j := fun hn => Nat.not_lt_of_ge hRank ((R.mem_originalCCZTreePrefix past j node).1 hn)
  apply Set.mem_union_right
  exact ⟨j,node,hNew,curr,R.stateAt_completedMembers past clock cap offset split tracks tr s t hTime hr.le hAfter hs ht j,a,ha,rfl⟩

/-- The eventual target's live original magic root is still in the boundary pad set. -/
theorem boundaryPadSlots_targetRoot (past : ℕ) (old : cvqcPrivate2_Roots R → CCZPublicMembers depth)
    (j : cvqcPrivate2_Roots R) (hDepth : 0 < depth) (member : CCZPublicMembers depth)
    (hMember : ∀ n ∈ R.originalCCZTreePrefix past j, member n = old j n) (r : Fin 3) :
    let root := cczTreeRoot hDepth
    R.ledgerPadSlot (j,root.retainedPacket member r) ∈ R.boundaryPadSlots past old := by
  intro root
  let done := R.originalCCZTreePrefix past j
  by_cases hDone : root ∈ done
  · have hLive : (Sum.inr root : MagicSource depth) ∈ cczLiveSources done := by
      refine mem_cczLiveSources.mpr ⟨hDone,?_⟩
      intro n hn hChild
      obtain ⟨i,hi⟩ := CCZTreeNode.mem_childSources.mp hChild
      have hDepth := CCZTreeNode.childInternal_level hi
      change 0 = n.1.val+1 at hDepth
      omega
    have he : root.retainedPacket (old j) r = root.retainedPacket member r :=
      congrArg (fun m => (Sum.inr (root,CCZNodeAuxPacket.retained m r) : CCZTreePacket depth)) (hMember root hDone).symm
    apply Set.mem_union_left
    exact ⟨j,.inr root,r,hLive,congrArg (fun q => R.ledgerPadSlot (j,q)) he⟩
  · apply Set.mem_union_right
    exact ⟨j,root,hDone,member,hMember,root.retainedPacket member r,root.owned_mem_honestNodePackets member _,rfl⟩

end
end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end


