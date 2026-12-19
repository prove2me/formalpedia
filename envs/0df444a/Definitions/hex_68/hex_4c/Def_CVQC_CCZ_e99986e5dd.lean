-- Prove2me | Definitions.hex_68.hex_4c.Def_CVQC_CCZ_e99986e5dd
-- name    : CVQC_CCZ_e99986e5dd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:39:48.582666+00:00
-- url     : https://prove2.me/theorems/684ce5f9-c1df-513e-96c5-1e04afd420cb
-- title:
--   CCZ Native Original Placed Next Ket
-- statement:
--   - **CCZ Native Original Placed Next Ket.** Inserting the actual retired report in the carried exterior preserves the restored physical row. The same exterior column can therefore be used for the ket and its normalized reference budget.
--   - **CCZ Original Control Frontier.** Uniform retained keys and unopened supplies determine the exact masked native boundary comparison when the original past selections and fresh controls are given by their genuine original frontiers.
--   - **CCZ Native Original Clean Classification.** The single distinguished input of a clean original node is fixed by the leaf error support. It does not depend on the code permutation or on the clear dyad refinements of previously processed nodes.
--   - **CCZ Native Original Clean Decoder Cell.** The physical original decoder cell of a locally low one-bad history retains the exact clean padded parent, with all passive coordinates carried unchanged. The actual raw use report remains fixed in the outer ciphertext operator, including after absorbing the decoder Pauli.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalPlacedNextKet](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPlacedNextKet.lean), [Lem_QSampVerif_ProtocolCCZOriginalControlFrontier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalControlFrontier.lean), [Lem_QSampVerif_CCZNativeOriginalCleanClassification](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanClassification.lean), [Lem_QSampVerif_CCZNativeOriginalCleanDecoderCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanDecoderCell.lean), [Lem_QSampVerif_CCZNativeOriginalFrontierQuantum](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFrontierQuantum.lean), [Lem_QSampVerif_CCZNativeOriginalFutureAuxColumns](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFutureAuxColumns.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPlacedNextKet.lean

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

import Definitions.hex_e8.hex_a2.Def_CVQC_CCZ_3084a8f7bb
import Definitions.hex_a3.hex_b3.Def_CVQC_CCZ_94ca2b6939
import Definitions.hex_bd.hex_6e.Def_CVQC_TargetCircuit_01288f33c6
import Definitions.hex_42.hex_17.Def_CVQC_CCZ_b23fb2b775
import Definitions.hex_d9.hex_66.Def_CVQC_CCZ_69e569e8a3
import Definitions.hex_81.hex_b5.Def_CVQC_CCZ_d3085255b0
import Definitions.hex_42.hex_74.Def_CVQC_CCZ_0b3df73969
import Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513
import Definitions.hex_e3.hex_6b.Def_CVQC_CCZ_c77108addd
import Definitions.hex_39.hex_59.Def_CVQC_CCZ_67a31798a3
import Definitions.hex_de.hex_b8.Def_CVQC_CCZ_9b7381f58f
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_83.hex_80.Def_CVQC_TargetCircuit_6389f2bcea
import Definitions.hex_ba.hex_0f.Def_CVQC_Protocol_e311dedc00


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalPlacedNextKet


set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7400
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate1_Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev cvqcPrivate1_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate1_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate1_Reports (v : ℕ) := cvqcPrivate1_Use v × cvqcPrivate1_Tail v × cvqcPrivate1_Inactive v × SyndromeRetiredBank v
private abbrev cvqcPrivate1_Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

/-- Inserting the actual retired report in the carried exterior preserves the restored physical row.
The same exterior column can therefore be used for the ket and its normalized reference budget. -/
theorem originalNodeRetiredParentAmbient_nextKet {n roles later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (all : cvqcPrivate1_Placed v roles ambient) (next : cvqcPrivate1_Placed v later ambient)
    (hSubset : Set.range next ⊆ Set.range all)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range next)
    (raw : cvqcPrivate1_Reports v) (ξ : AmbientPacketReference all → ℂ)
    (χ : QState ambient) (a : cvqcPrivate1_Alt v)
    (Q : Matrix (Qubits n) (RegisterBasis v 3 × P.OriginalNodePassiveSpectators node member) ℂ) :
    let A := ambientPacketBasis all
    let B := ambientPacketBasis next
    let M := P.originalNodeRetiredParentAmbient node member split tr raw Q
    let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr raw (normalizedBasisForFrontier a)
    let ξ' := P.originalCCZPlacedNextOutsideColumn node member split tr all next raw ξ
    (M * D) *ᵥ (fun x => χ x * ξ (A x).2) = (M * D) *ᵥ (fun x => χ x * ξ' (B x).2) := by
  intro A B M D ξ'
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let fill (x : Qubits ambient) := B.symm (0,(B x).2)
  have hExterior (x : Qubits ambient) : (A (fill x)).2 = (A x).2 :=
    oldOutside_unchanged all next hSubset x
  have hReport (x : Qubits ambient) : (E (fill x)).2 = (E x).2 := by
    apply P.originalNodeRetiredParentPlacement_reports_congr node member split tr
    intro z u hz
    exact originalPlacedBankOutside_fill next x (P.place (z,u)) (hRetired z hz u)
  have hColumn (x : Qubits ambient) :
      ξ' (B x).2 = if (E x).2 = raw then ξ (A x).2 else 0 := by
    change (if (E (fill x)).2 = raw then ξ (A (fill x)).2 else 0) = _
    rw [hReport,hExterior]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  apply congrArg (M *ᵥ ·)
  ext x
  simp only [D,originalNodeRetiredParentInactiveDiagonal,Matrix.mulVec_diagonal,hColumn]
  change (if (E x).2 = raw then _ else 0) * _ = (if (E x).2 = raw then _ else 0) * _
  by_cases h : (E x).2 = raw
  · simp only [h,if_true]
  · simp only [h,if_false,zero_mul]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalControlFrontier


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9900

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout

variable {v depth ambient lam : ℕ} {C : TargetCircuit}

private abbrev cvqcPrivate2_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate2_Roots (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length

theorem originalCCZReplayBlock_ledgerLivePad (R : NativeCCZRun v depth ambient)
    (B : TargetAcceptedLayout v depth ambient lam C) (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (s : NativeCCZKeyState v) (j : cvqcPrivate2_Roots R) (p : CCZTreePacket depth) :
    (R.originalCCZReplayBlock B hJobs j).liveTreePad B.keyDigits s p = R.ledgerLivePad s j p :=
  (R.originalCCZReplayBlock B hJobs j).liveTreePad_eq_of_roster (R.rootAt j).layout
    ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt j).jobsEq)).trans (hRoster.trans (R.rootAt j).rosterEq.symm))
    B.keyDigits (R.rootAt j).keyDigits s p

namespace SuffixGeometryOn

variable {R T : NativeCCZRun v depth ambient} {past : ℕ} (h : R.SuffixGeometryOn T (past*cvqcPrivate2_Rounds))

include h in
theorem nodes : R.nodes = T.nodes := by unfold NativeCCZRun.nodes; rw [h.jobs]

theorem otherRoot_rank (j : cvqcPrivate2_Roots R) (n : CCZTreeNode depth) :
    (T.literalForestNodeEquiv (h.otherRoot j,n)).val = (R.literalForestNodeEquiv (j,n)).val := by
  rw [T.literalForestNodeEquiv_val,R.literalForestNodeEquiv_val]
  rfl

/-- Uniform retained keys and unopened supplies determine the exact
masked native boundary comparison when the original past selections
and fresh controls are given by their genuine original frontiers. -/
theorem boundaryAgreement_of_frontiers
    (B D : TargetAcceptedLayout v depth ambient lam C)
    (hR : R.jobs = protocolPreparationJobs lam C) (hT : T.jobs = protocolPreparationJobs lam C)
    (hBR : B.roster = R.roster) (hDT : D.roster = T.roster)
    (member : cvqcPrivate2_Roots R → CCZPublicMembers depth) (other : cvqcPrivate2_Roots T → CCZPublicMembers depth)
    (keys : cvqcPrivate2_Roots R → MagicSource depth → RegisterKeys v 3) (otherKeys : cvqcPrivate2_Roots T → MagicSource depth → RegisterKeys v 3)
    (s t : NativeCCZKeyState v) (hPast : past ≤ R.nodes)
    (hs : R.OriginalCCZForestFrontier B hR member keys past s)
    (ht : T.OriginalCCZForestFrontier D hT other otherKeys past t)
    (hMember : ∀ j n, (R.literalForestNodeEquiv (j,n)).val < past → member j n = other (h.otherRoot j) n)
    (hKeys : ∀ j p, p ∈ cczLiveSources (R.originalCCZTreePrefix past j) → keys j p = otherKeys (h.otherRoot j) p)
    (hFresh : ∀ j n, past ≤ (R.literalForestNodeEquiv (j,n)).val → ∀ a : CCZNodeAuxPacket,
      (R.originalCCZReplayBlock B hR j).originalPacketPad (.inr (n,a)) B.keyDigits =
        (T.originalCCZReplayBlock D hT (h.otherRoot j)).originalPacketPad (.inr (n,a)) D.keyDigits) :
    let old (j : cvqcPrivate2_Roots R) : CCZPublicMembers depth := cczStateMembers (j.val*cczDistillationNodes depth) s.verifierState
    R.OriginalBoundaryAgreement T past (R.boundaryPadSlots past old) s t := by
  intro old
  have hControls : (s.forgetPrivateBefore (42*past)).controls = (t.forgetPrivateBefore (42*past)).controls := by
    apply NativeCCZKeyState.forgetPrivateBefore_controls_eq_of_nodes past R.nodes
      s t hs.valid.2.1 (h.nodes.symm ▸ ht.valid.2.1)
    · intro k hk i g
      obtain ⟨⟨j,n⟩,he⟩ := R.literalForestNodeEquiv.surjective ⟨k,hk.trans_le hPast⟩
      have hr : (R.literalForestNodeEquiv (j,n)).val = k := congrArg Fin.val he
      have hearly : (R.literalForestNodeEquiv (j,n)).val < past := hr.symm ▸ hk
      have ho : (T.literalForestNodeEquiv (h.otherRoot j,n)).val < past := (h.otherRoot_rank j n).symm ▸ hearly
      rw [← hr,R.literalForestNodeEquiv_val]
      exact (congrFun (congrFun (hs.usedMembers j n hearly) i) g).trans
        ((congrFun (congrFun (hMember j n hearly) i) g).trans
          (congrFun (congrFun (ht.usedMembers (h.otherRoot j) n ho) i) g).symm)
    · intro k hk hEnd i g
      obtain ⟨⟨j,n⟩,he⟩ := R.literalForestNodeEquiv.surjective ⟨k,hEnd⟩
      have hr : (R.literalForestNodeEquiv (j,n)).val = k := congrArg Fin.val he
      have ho : (T.literalForestNodeEquiv (h.otherRoot j,n)).val = k := (h.otherRoot_rank j n).trans hr
      exact (hr ▸ hs.unusedControl j n (hr.symm ▸ hk) i g).trans
        (ho ▸ ht.unusedControl (h.otherRoot j) n (ho.symm ▸ hk) i g).symm
  apply h.boundaryAgreement_of_live s t (hs.valid.1.trans ht.valid.1.symm) hControls
  · intro j p hp r
    have hPrefix : T.originalCCZTreePrefix past (h.otherRoot j) = R.originalCCZTreePrefix past j := rfl
    have hLeft : p.packet (old j) r = p.packet (member j) r := by
      cases p with
      | inl leaf => rfl
      | inr n =>
        have hDone := (R.mem_originalCCZTreePrefix past j n).mp (mem_cczLiveSources.mp hp).1
        exact congrArg (fun u => (Sum.inr (n,CCZNodeAuxPacket.retained u r) : CCZTreePacket depth)) (hs.usedMembers j n hDone)
    have hRight : p.packet (old j) r = p.packet (other (h.otherRoot j)) r := by
      cases p with
      | inl leaf => rfl
      | inr n =>
        have hDone := (R.mem_originalCCZTreePrefix past j n).mp (mem_cczLiveSources.mp hp).1
        exact congrArg (fun u => (Sum.inr (n,CCZNodeAuxPacket.retained u r) : CCZTreePacket depth))
          ((hs.usedMembers j n hDone).trans (hMember j n hDone))
    rw [← R.originalCCZReplayBlock_ledgerLivePad B hR hBR,← T.originalCCZReplayBlock_ledgerLivePad D hT hDT,hLeft]
    have hr := ht.livePads (h.otherRoot j) p (hPrefix.symm ▸ hp) r
    rw [← hLeft.symm.trans hRight] at hr
    exact (hs.livePads j p hp r).trans ((congrFun (hKeys j p hp) r).trans hr.symm)
  · intro j n hn a
    have hRank : past ≤ (R.literalForestNodeEquiv (j,n)).val := Nat.le_of_not_gt ((R.mem_originalCCZTreePrefix past j n).not.mp hn)
    rw [← R.originalCCZReplayBlock_ledgerLivePad B hR hBR,← T.originalCCZReplayBlock_ledgerLivePad D hT hDT]
    exact (hs.freshPads j n hRank a).trans ((hFresh j n hRank a).trans
      (ht.freshPads (h.otherRoot j) n ((h.otherRoot_rank j n).symm ▸ hRank) a).symm)

end SuffixGeometryOn
end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCleanClassification


set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8300

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

/-- The single distinguished input of a clean original node is fixed
by the leaf error support. It does not depend on the code permutation
or on the clear dyad refinements of previously processed nodes. -/
noncomputable def originalCCZDistinguishedChild {depth : ℕ} (leaf : Fin (14^depth) → Bool) (node : CCZTreeNode depth) :
    Fin 14 :=
  if h : originalCCZPropagatedFault leaf node = false then
    Classical.choose (originalCCZPropagatedFault_choose leaf node h)
  else 0

theorem originalCCZDistinguishedChild_good {depth : ℕ} (leaf : Fin (14^depth) → Bool)
    (node : CCZTreeNode depth) (hClean : originalCCZPropagatedFault leaf node = false)
    (i : Fin 14) (hi : i ≠ originalCCZDistinguishedChild leaf node) :
    originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = false := by
  exact Classical.choose_spec (originalCCZPropagatedFault_choose leaf node hClean) i
    (by simpa only [originalCCZDistinguishedChild,dif_pos hClean] using hi)

/-- Convert the physical frontier's actual fourteen clear origins
into the one-bad input at exactly its distinguished child. -/
theorem originalCCZDistinguishedChild_input {v depth : ℕ} {R : Type*}
    (leaf : Fin (14^depth) → Bool) (node : CCZTreeNode depth)
    (hClean : originalCCZPropagatedFault leaf node = false)
    (clear : MagicSource depth → RegisterBasis v 3 → ℂ)
    (hGood : ∀ i, originalCCZChildFault leaf (originalCCZPropagatedFault leaf) node i = false →
      clear (node.childSource i) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (η : R → ℂ) (x : Fin 14 → RegisterBasis v 3) (r : R) :
    let b := originalCCZDistinguishedChild leaf node
    (∏ i, clear (node.childSource i) (x i)) * η r =
      originalNodeOneBadChildColumn v b (clear (node.childSource b)) η x r := by
  intro b
  let ψ (i : Fin 14) := clear (node.childSource i) (x i)
  change (∏ i, ψ i) * η r = _
  rw [Fintype.prod_eq_mul_prod_compl b]
  unfold originalNodeOneBadChildColumn
  have hSet : ∀ i : Fin 14, i ∈ ({b}ᶜ : Finset (Fin 14)) ↔ i ≠ b := by simp
  rw [Finset.prod_subtype ({b}ᶜ) hSet ψ]
  apply congrArg (· * η r)
  apply congrArg (ψ b * ·)
  apply Finset.prod_congr rfl
  intro i _
  exact congrFun (hGood i.1 (originalCCZDistinguishedChild_good leaf node hClean i.1 i.2)) (x i.1)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCleanDecoderCell


set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate4_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate4_Ret := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate4_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate4_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate4_Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate4_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate4_Width v)
private abbrev cvqcPrivate4_Old (v : ℕ) := OriginalDecoderOutsideData → Report v
private abbrev cvqcPrivate4_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The physical original decoder cell of a locally low one-bad history
retains the exact clean padded parent, with all passive coordinates
carried unchanged. The actual raw use report remains fixed in the
outer ciphertext operator, including after absorbing the decoder Pauli. -/
theorem originalNodeRetiredDecoderCell_clean {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : Fin 14 → UseBankReports v)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (c : (Fin 14 → RegisterBasis v 6) → ℂ) (η : P.cvqcPrivate4_Passive node member → ℂ)
    (G : Matrix (Qubits n) (P.cvqcPrivate4_Ret node member) ℂ)
    (hG : G * ((1 : Matrix (cvqcPrivate4_Old v) (cvqcPrivate4_Old v) ℂ) ⊗ₖ ((1 : Matrix (RegisterBasis v 11) _ ℂ) ⊗ₖ
      P.originalNodeDecoderFixedUseRecord node member split tr records)) = G)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))) :
    let A := originalDecoderActiveBasis v (P.cvqcPrivate4_Ext node member)
    let L := P.originalDecoderActiveLowerBasis node member
    let H (i : cvqcPrivate4_Inactive v) := discardedResourceResidual (G.submatrix id A.symm) i
    let H' (i : cvqcPrivate4_Inactive v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((H i).submatrix id L.symm) l
    let D (i : cvqcPrivate4_Inactive v) := originalDecoderReconstructedResidual bad syn G i
    let D' (i : cvqcPrivate4_Inactive v) (l : SyndromeRetiredBank v) := discardedResourceResidual ((D i).submatrix id L.symm) l
    let K (i : cvqcPrivate4_Inactive v) (l : SyndromeRetiredBank v) := P.originalNodeRetiredParentOperator node member split tr records (D' i l)
    let ξ (r : P.cvqcPrivate4_Ext node member) := c (P.originalUseDecoderLowerBank node member r) *
      η (P.originalNodeDecoderPassiveSpectators node member split tr r)
    let m : ℕ → ℕ := fun _ => cvqcPrivate4_Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate4_Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let a (y : Y) := originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d)
      (originalDecoderReconstructedRows π bad syn ξ) y
    let σ (y : Y) := P.originalDecoderNativeActiveRow node member π decoded k (a y)
    let τ (y : Y) := traceExtracted ((σ y).submatrix L.symm L.symm)
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let old : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    (Fintype.card (Fin 11 → cvqcPrivate4_Word v) : ℂ) • ∑ y : Y, ∑ i : cvqcPrivate4_Inactive v,
      ∑ l : SyndromeRetiredBank v, H' i l * τ y * (H' i l)ᴴ =
    if bellPairHistoryPasses v 11 π e f then
      (↑(originalDecoderCleanWeight π old decoded raw) : ℂ) •
        ∑ i : cvqcPrivate4_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ x : SyndromeRetiredBank v,
          amplitudeDensity (c (fun i j => x (i,j)) • (K i l *ᵥ originalDecoderLiveMagicColumn π k η))
    else 0 := by
  intro A L H H' D D' K ξ m path w test Y a σ τ raw pads e f old
  let φ := originalDecoderReconstructedRows π bad syn ξ
  have hWeighted := P.originalNodeRetiredDecoderCell_weightedAverage node member π cap F decoded d k φ G
  dsimp only at hWeighted
  have hClean := P.originalDecoderReconstructedRows_retiredLow node member π cap F decoded d bad syn k ξ G hWidth hLow
  dsimp only [originalDecoderReconstructedInactiveWeighted] at hClean
  refine hWeighted.symm.trans (hClean.trans ?_)
  by_cases hTest : bellPairHistoryPasses v 11 π e f
  · rw [if_pos hTest,if_pos hTest]
    apply congrArg ((↑(originalDecoderCleanWeight π old decoded raw) : ℂ) • ·)
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro x _
    apply congrArg amplitudeDensity
    let T := originalDecoderRetainedPauli (Ref := P.cvqcPrivate4_Ext node member) (originalDecoderReconstructedOutsidePauli bad syn)
    let M : Matrix (Qubits n) (P.cvqcPrivate4_Ret node member) ℂ := G*T
    let H₀ := discardedResourceResidual (M.submatrix id A.symm) i
    let D₀ := discardedResourceResidual (H₀.submatrix id L.symm) l
    let V := (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr records
    have hD₀ : D₀ * V = D₀ :=
      P.originalNodeReconstructedRetiredOuter_fixedUseRecord node member split tr records bad syn G hG i l
    have hD : D i = H₀ := originalDecoderReconstructedResidual_enumeration
      (P.originalDecoderRetainedBasis_fintype node member) bad syn G i
    let lower (H : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate4_Ext node member) ℂ) :=
      discardedResourceResidual (H.submatrix id L.symm) l
    have hD' : D' i l = D₀ := by
      change lower (D i) = lower H₀
      exact congrArg lower hD
    have hFrame : (D' i l) * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
        P.originalNodeRetiredFixedUseRecord node member split tr records) = D' i l :=
      (congrArg (fun H : Matrix (Qubits n) (RegisterBasis v 3 × P.cvqcPrivate4_Rest node member) ℂ => H*V) hD').trans
        (hD₀.trans hD'.symm)
    have hu := P.originalNodeRetiredParentOperator_cleanColumn node member split tr records (D' i l)
      hFrame π k x c η
    dsimp only at hu
    exact hu
  · rw [if_neg hTest,if_neg hTest]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFrontierQuantum


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 8100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate5_Ret := P.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate5_Lower := SyndromeRetiredBank
private abbrev cvqcPrivate5_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate5_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate5_Use (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate5_Tail (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev cvqcPrivate5_Placed (v roles ambient : ℕ) := Fin roles × Fin (3*7^v) ↪ Fin ambient

/-- Reinstall a physical retired ciphertext record and contract the
exact unused prepared packet basis into the common ambient operator. -/
noncomputable def originalNodeFrontierAmbientOperator {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : cvqcPrivate5_Use v) (tail : cvqcPrivate5_Tail v) (Q : Matrix (Qubits n) (P.cvqcPrivate5_Ret node member) ℂ)
    (i : cvqcPrivate5_Inactive v) (l : cvqcPrivate5_Lower v) (a : cvqcPrivate5_Alt v) : Matrix (Qubits n) (Qubits ambient) ℂ :=
  let K := P.originalNodeFrontierBellOuter node member split tr records Q i l
  let M := P.originalNodeRetiredParentAmbient node member split tr (records,tail,i,l) K
  let D := P.originalNodeRetiredParentInactiveDiagonal node member split tr (records,tail,i,l)
    (normalizedBasisForFrontier a)
  M * D

/-- On the next forest chart the complete outgoing density is the
positive sum of original physical columns with the same carried
exterior used in their reference charge. -/
theorem originalNodeFrontierParentRow_as_nextKet {n roles later : ℕ}
    (gates reports : ℕ) (hDigits : ∀ w ∈ P.keys,w.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : cvqcPrivate5_Use v) (tail : cvqcPrivate5_Tail v) (Q : Matrix (Qubits n) (P.cvqcPrivate5_Ret node member) ℂ)
    (i : cvqcPrivate5_Inactive v) (l : cvqcPrivate5_Lower v) (parent : RegisterBasis v 3 → ℂ)
    (column : MagicSource depth → RegisterBasis v 3 → ℂ) (done future : List (CCZTreeNode depth))
    (ρ external χ : QState ambient)
    (all : cvqcPrivate5_Placed v roles ambient) (next : cvqcPrivate5_Placed v later ambient)
    (hSubset : Set.range next ⊆ Set.range all)
    (hRetired : ∀ z ∈ node.retiredNodePackets member, ∀ u, P.place (z,u) ∉ Set.range next)
    (ξ : AmbientPacketReference all → ℂ)
    (hKet : P.originalArbitraryFrontier member gates reports hDigits hSlots
      (Function.update column (.inr node) parent) (done ++ [node]) future ρ external =
      fun x => χ x * ξ (ambientPacketBasis all x).2) :
    let ξ' := P.originalCCZPlacedNextOutsideColumn node member split tr all next (records,tail,i,l) ξ
    P.originalNodeFrontierParentRow node member gates reports hDigits hSlots split tr records tail Q i l
      parent column done future ρ external =
      ∑ a : cvqcPrivate5_Alt v, amplitudeDensity (P.originalNodeFrontierAmbientOperator node member split tr records tail Q i l a *ᵥ
        (fun x => χ x * ξ' (ambientPacketBasis next x).2)) := by
  intro ξ'
  unfold originalNodeFrontierParentRow
  dsimp only
  rw [hKet]
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg amplitudeDensity
  exact P.originalNodeRetiredParentAmbient_nextKet node member split tr all next hSubset hRetired (records,tail,i,l)
    ξ χ a (P.originalNodeFrontierBellOuter node member split tr records Q i l)

/-- The physical budget sums exactly the same outgoing ambient
operators and exterior column as the outgoing ket expansion. -/
theorem originalNodePlacedFrontierBellCharge_eq_refMass {n roles later : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (records : cvqcPrivate5_Use v) (tail : cvqcPrivate5_Tail v) (Q : Matrix (Qubits n) (P.cvqcPrivate5_Ret node member) ℂ)
    (i : cvqcPrivate5_Inactive v) (l : cvqcPrivate5_Lower v)
    (all : cvqcPrivate5_Placed v roles ambient) (next : cvqcPrivate5_Placed v later ambient) (ξ : AmbientPacketReference all → ℂ) :
    let ξ' := P.originalCCZPlacedNextOutsideColumn node member split tr all next (records,tail,i,l) ξ
    let Ω := (liveReference (RegisterBasis v later) (amplitudeDensity ξ')).submatrix (ambientPacketBasis next) (ambientPacketBasis next)
    P.originalNodePlacedFrontierBellCharge node member split tr all next ξ records tail Q i l =
      ∑ a : cvqcPrivate5_Alt v, refMass Ω (P.originalNodeFrontierAmbientOperator node member split tr records tail Q i l a) := rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFutureAuxColumns


set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

private noncomputable def cvqcPrivate6_originalAuxLogicalColumn (v : ℕ) (kind : PreparationTreeKind) (order : Bool)
    (x : RegisterBasis v kind.logicalWires) : ℂ :=
  encodeRegister v kind.logicalWires (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun b (_ : Unit) => runLayer (kind.logicalWord order) (zeroState kind.logicalWires) b) x ()

private theorem cvqcPrivate6_originalAuxLogicalColumn_weight (v : ℕ) (kind : PreparationTreeKind) (order : Bool) :
    nativePlainMass (cvqcPrivate6_originalAuxLogicalColumn v kind order) = 1 := by
  unfold nativePlainMass cvqcPrivate6_originalAuxLogicalColumn
  rw [encodeRegister_total_weight]
  exact (runLayered_preserves_born_weight [kind.logicalWord order] (zeroState kind.logicalWires)).trans
    (bornWeight_zeroState _)

private def cvqcPrivate6_originalAuxCNOTChart :
    (Σ _ : Bool, GadgetMemberEndpoint 2) ≃ Fin PreparationTreeKind.cnotPair.logicalWires :=
  let E : (Σ _ : Bool, GadgetMemberEndpoint 2) ≃ GadgetEndpoint 2 :=
    ⟨fun a => ((a.1,a.2.1),a.2.2),fun a => ⟨a.1.1,(a.1.2,a.2)⟩,fun _ => rfl,fun _ => rfl⟩
  E.trans PreparationTreeKind.cnotGadgetEndpoints

private theorem cvqcPrivate6_originalAuxCNOTChart_at (m : Bool) (r : GadgetMemberEndpoint 2) :
    cvqcPrivate6_originalAuxCNOTChart ⟨m,r⟩ = PreparationTreeKind.cnotGadgetEndpoints ((m,r.1),r.2) := rfl

private noncomputable def cvqcPrivate6_originalAuxMemberColumn (v : ℕ) (order m : Bool)
    (x : GadgetMemberEndpoint 2 → Report v) : ℂ :=
  indexedCipherColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) (decoratedRoutedMember (m ^^ order) 0 1) x

/-- Before its original packet keys are applied, the future auxiliary
column is the actual normalized prepared resource with its original
job order. The CNOT job uses the two original decorated alternatives. -/
noncomputable def originalAuxRootBareColumn (v : ℕ) (order : Bool) :
    (a : CCZPreparedAuxJob) → RegisterBasis v a.kind.logicalWires → ℂ
  | .inl _, x => cvqcPrivate6_originalAuxLogicalColumn v .zero order x
  | .inr (.inl _), x => cvqcPrivate6_originalAuxLogicalColumn v .plus order x
  | .inr (.inr (.inl _)), x => cvqcPrivate6_originalAuxLogicalColumn v .hadamard order x
  | .inr (.inr (.inr _)), x =>
      ∏ m : Bool, cvqcPrivate6_originalAuxMemberColumn v order m (fun r => x (cvqcPrivate6_originalAuxCNOTChart ⟨m,r⟩))

theorem originalAuxRootBareColumn_weight (v : ℕ) (order : Bool) (a : CCZPreparedAuxJob) :
    nativePlainMass (originalAuxRootBareColumn v order a) = 1 := by
  rcases a with a | (a | (a | a))
  · exact cvqcPrivate6_originalAuxLogicalColumn_weight v .zero order
  · exact cvqcPrivate6_originalAuxLogicalColumn_weight v .plus order
  · exact cvqcPrivate6_originalAuxLogicalColumn_weight v .hadamard order
  · let E := cvqcPrivate6_originalAuxCNOTChart.symm.arrowCongr (Equiv.refl (Report v))
    let ψ (x : (Σ _ : Bool, GadgetMemberEndpoint 2) → Report v) :=
      ∏ m : Bool, cvqcPrivate6_originalAuxMemberColumn v order m (fun r => x ⟨m,r⟩)
    calc
      _ = nativePlainMass ψ := E.sum_comp (fun x => ‖ψ x‖ ^ 2)
      _ = ∏ m : Bool, nativePlainMass (cvqcPrivate6_originalAuxMemberColumn v order m) :=
        originalCCZPacketProduct_weight (cvqcPrivate6_originalAuxMemberColumn v order)
      _ = 1 := Finset.prod_eq_one (fun m _ =>
        targetUseMemberColumn_weight (Equiv.refl (Positions v)) (fun _ => ⟨0,0⟩) (m ^^ order))

private theorem cvqcPrivate6_originalAuxCNOTColumn_pad {v : ℕ} (π : Equiv.Perm (Positions v)) (j : Fin 42)
    (order : Bool) (k : RegisterKeys v PreparationTreeKind.cnotPair.logicalWires)
    (x : RegisterBasis v PreparationTreeKind.cnotPair.logicalWires) :
    (packetBankPadMatrix π k *ᵥ originalAuxRootBareColumn v order (.inr (.inr (.inr j)))) x =
      ∏ m : Bool, indexedCipherColumn π
        (fun r : GadgetMemberEndpoint 2 => k (cvqcPrivate6_originalAuxCNOTChart ⟨m,r⟩))
        (decoratedRoutedMember (m ^^ order) 0 1) (fun r => x (cvqcPrivate6_originalAuxCNOTChart ⟨m,r⟩)) := by
  let E := cvqcPrivate6_originalAuxCNOTChart
  let clear : RegisterBasis v PreparationTreeKind.cnotPair.logicalWires → ℂ :=
    originalAuxRootBareColumn v order (.inr (.inr (.inr j)))
  let ψ (a : (Σ _ : Bool, GadgetMemberEndpoint 2) → Report v) :=
    ∏ m : Bool, cvqcPrivate6_originalAuxMemberColumn v order m (fun r => a ⟨m,r⟩)
  have hBare : (fun a : (Σ _ : Bool, GadgetMemberEndpoint 2) → Report v =>
      clear (a ∘ E.symm)) = ψ := by
    funext a
    unfold clear originalAuxRootBareColumn ψ
    apply Finset.prod_congr rfl
    intro m _
    apply congrArg (cvqcPrivate6_originalAuxMemberColumn v order m)
    funext r
    exact congrArg a (E.symm_apply_apply ⟨m,r⟩)
  change (packetBankPadMatrix π k *ᵥ clear) x = _
  rw [packetBankPadMatrix_at_equiv E π k clear x,hBare,originalCCZPacketProduct_pad]
  apply Finset.prod_congr rfl
  intro m _
  rw [packetBankPadMatrix_mulVec,indexedCipherColumn_removePads]
  rfl

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- Each original prepared future resource appears with its own exact
surviving original Four keys on the actual packet positions. -/
theorem originalAuxRootColumn_packetPad
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (a : CCZPreparedAuxJob) (x : Qubits ambient) :
    let order := P.auxOriginalOrder gates reports hDigits hSlots node a
    let k (r : Fin a.kind.logicalWires) := P.originalPacketPad (.inr (node,a.nodePacket r)) hDigits
    let y (r : Fin a.kind.logicalWires) := P.auxPacketBasis node x (a.nodePacket r)
    P.auxRootColumn gates reports hDigits hSlots node a x =
      (packetBankPadMatrix (PreparationTreeKind.reportPerm v P.π) k *ᵥ originalAuxRootBareColumn v order a) y := by
  intro order k y
  by_cases hC : a.kind = .cnotPair
  · have hJob : ∃ j : Fin 42, a = .inr (.inr (.inr j)) := by
      rcases a with a | (a | (a | a))
      · change PreparationTreeKind.zero = .cnotPair at hC
        cases hC
      · change PreparationTreeKind.plus = .cnotPair at hC
        cases hC
      · change PreparationTreeKind.hadamard = .cnotPair at hC
        cases hC
      · exact ⟨a,rfl⟩
    obtain ⟨j,rfl⟩ := hJob
    exact (P.auxRootColumn_cnotPair gates reports hDigits hSlots node j x).trans
      (cvqcPrivate6_originalAuxCNOTColumn_pad (PreparationTreeKind.reportPerm v P.π) j order k y).symm
  · have hCCZ : a.kind ≠ .ccz := by
      intro h
      rcases a with a | (a | (a | a)) <;> cases h
    let bank := P.auxRootBank node a
    let p := distillationReplayKey (a.kind.distillationOrientation v) (terminalDistillationLeaves bank) 0 depth
    let w := (bitsEquiv (a.kind.resourceRows v)).symm (P.auxRootWord node a x)
    let π := PreparationTreeKind.reportPerm v P.π
    have hRoot : P.auxRootColumn gates reports hDigits hSlots node a x =
        (wordPadMatrix p *ᵥ a.kind.plainResourceColumn v order P.π) w := by
      rw [P.auxRootColumn_basic gates reports hDigits hSlots node a x hCCZ hC]
      rfl
    have hRead : a.kind.resourceReportEquiv v (bitsEquiv _ w) = y := by
      exact funext (fun r => P.auxRootReport node a r x)
    have hPad : a.kind.binaryResourcePads v p = k := by
      have hNative : nativePreparedPacketKeys a.kind v bank 0 depth =
          distillationReplayPacketKey (a.kind.distillationOrientation v) bank 0 depth := by
        rcases a with a | (a | (a | a))
        · rfl
        · rfl
        · rfl
        · exact False.elim (hC rfl)
      rw [PreparationTreeKind.binaryResourcePads_replayed,← hNative]
      exact funext (fun r => (P.auxRootPad node a hDigits r).symm)
    have hClear : originalAuxRootBareColumn v order a = cvqcPrivate6_originalAuxLogicalColumn v a.kind order := by
      rcases a with a | (a | (a | a))
      · rfl
      · rfl
      · rfl
      · exact False.elim (hC rfl)
    rw [hRoot,PreparationTreeKind.wordPad_plainResourceColumn,hRead,hPad,hClear]
    rw [packetBankPadMatrix_mulVec]
    change _ = applyRegisterPads π k (fun b (_ : Unit) => cvqcPrivate6_originalAuxLogicalColumn v a.kind order b) y ()
    exact (applyRegisterPads_encodeRegister _ _ _ _ _).symm

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end


