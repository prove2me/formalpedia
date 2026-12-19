-- Prove2me | Definitions.hex_70.hex_ad.Def_CVQC_CCZ_f02fd98bbe
-- name    : CVQC_CCZ_f02fd98bbe
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:32:26.101017+00:00
-- url     : https://prove2.me/theorems/70ad4aaa-884e-5dff-b10b-e581ad11d93e
-- title:
--   CCZ Native Original Parent Retired Coordinates
-- statement:
--   - **CCZ Native Original Parent Retired Coordinates.** All original retired reports depend only on wires that remain outside the support of every subsequent node.
--   - **CCZ Original Forest Report Mass.** The weight of an original chronological report history. It uses the actual child outputs and all original local key banks.
--   - **CCZ Original Node Live Readout.** Read the original clipped replies from the same adaptive native path used by its strict guard and full ciphertext replay.
--   - **CCZ Original Node Order.** The original controlled-gadget job in the CCZ verifier and the Four column at that job read the same private order bit.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalParentRetiredCoordinates](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalParentRetiredCoordinates.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestReportMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestReportMass.lean), [Lem_QSampVerif_ProtocolCCZOriginalNodeLiveReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeLiveReadout.lean), [Lem_QSampVerif_ProtocolCCZOriginalNodeOrder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalNodeOrder.lean), [Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeSend](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeSend.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalParentRetiredCoordinates.lean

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

import Definitions.hex_c0.hex_75.Def_CVQC_CCZ_14aa5aeb80
import Definitions.hex_af.hex_9e.Def_CVQC_CCZ_045fc34999
import Definitions.hex_92.hex_4d.Def_CVQC_CCZ_ec7bff8210
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_d3.hex_ec.Def_CVQC_CCZ_de18758783
import Definitions.hex_cb.hex_ef.Def_CVQC_CCZ_84128f6f88
import Definitions.hex_dd.hex_13.Def_CVQC_CCZ_766b98b5cf
import Definitions.hex_f0.hex_b5.Def_CVQC_CCZ_1b1aab4f1f
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_31.hex_4a.Def_CVQC_CCZ_200aeb7296
import Definitions.hex_a5.hex_7e.Def_CVQC_TargetCircuit_2b92a64753
import Definitions.hex_46.hex_cb.Def_CVQC_CCZ_ca29b3ebde
import Definitions.hex_7b.hex_0a.Def_CVQC_CCZ_26ea40666c
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalParentRetiredCoordinates


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 11800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker
noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)
  (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private theorem cvqcPrivate1_originalNodeRetiredParent_use
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.1 =
      (P.originalNodeUseTerminalBasis node member split tr x).2 := by
  let S := ambientPacketBasis (P.syndromePlace node member)
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let A := P.originalNodeParentReferenceEquiv node member split tr
  change (A (L (J (S x).2).2).2).1 = _
  have h := congrArg Prod.fst (P.originalNodeParentReferenceEquiv_at node member split tr (S x).2)
  dsimp only at h
  exact h.trans (P.originalNodeUseTerminalBasis_rawFiber node member split tr x).symm

private theorem cvqcPrivate1_originalNodeRetiredParent_useInactive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient) :
    (P.originalNodeRetiredParentPlacement node member split tr x).1.2.1 =
      (P.originalNodeUseTerminalBasis node member split tr x).1.2.1 := by
  let C := ambientPacketBasis (P.syndromePlace node member)
  let E := P.originalNodeUseTerminalBasis node member split tr
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let A := P.originalNodeParentReferenceEquiv node member split tr
  let r := (C x).2
  have hRef := P.originalNodeParentReferenceEquiv_at node member split tr r
  dsimp only at hRef
  have hPassive := P.originalNodeDecoderPassiveSpectators_syndrome node member split tr r
  dsimp only at hPassive
  have hLoaded := P.originalNodeLoadedSpectators_syndromeFiber node member split tr x
  dsimp only at hLoaded
  change (A (L (J r).2).2).2.1 = (E x).1.2.1
  exact (congrArg (fun a => a.2.1) hRef).trans
    ((congrArg Prod.fst hPassive).symm.trans (congrArg Prod.fst hLoaded).symm)

private theorem cvqcPrivate1_originalNodeRetiredParent_syndrome
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.2.1.1 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2.2.1.1 := by
  let E := P.originalNodeRetiredParentPlacement node member split tr
  let S := ambientPacketBasis (P.syndromePlace node member)
  let F := syndromeRegisterBasis (Report v)
  change (F (S x).1).2 = (F (S y).1).2
  have hs := P.syndrome_retired_congr node member h
  rw [P.syndromeBasisReport_eq,P.syndromeBasisReport_eq] at hs
  exact Prod.ext (congrArg Prod.snd hs) (congrArg Prod.fst hs)

private theorem cvqcPrivate1_originalNodeRetiredParent_bellAt
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (x : Qubits ambient)
    (g : OriginalDecoderRemaining 0) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.2.1.2 g =
      P.decoderBasisBellReport node member g.1 x := by
  let S := ambientPacketBasis (P.syndromePlace node member)
  let a := (syndromeRegisterBasis (Report v) (S x).1).1
  let r := (S x).2
  let j := g.1
  let d := P.originalDecoderFullInputBasis node member (a,r)
  change d.1 g = _
  let u : Positions v := ⟨0,0⟩
  have hLeft : (d.1 g).1 = a (decoderHData j) :=
    (P.originalDecoderSyndromeBasis_selectedPair node member a r j u).1
  have hRight (p : Positions v) : (d.1 g).2 p =
      packetBit (r (P.originalDecoderFirstFreshPlace node member (j,finProdFinEquiv p))) :=
    (P.originalDecoderSyndromeBasis_selectedPair node member a r j p).2
  change d.1 g = ((ambientPacketBasis (P.decoderBellPlace node member j) x).1 0,
    (ambientPacketBasis (P.decoderBellPlace node member j) x).1 1)
  apply Prod.ext
  · rw [hLeft]
    have hData := P.syndromeData_eq_decoderWorking node member x
    change a = _ at hData
    rw [hData]
    funext p
    let q := P.decoderBellPlace node member j
    change P.decoderPacketReport x (node.decoderWorkingPackets member 0 (decoderHData j)) p =
      (ambientPacketBasis q x).1 0 p
    rw [ambientPacketBasis_used,node.decoderWorkingPackets_zero]
    have hPacket : node.decoderInputPacket member (decoderHData j) = cczDecoderBellPacket node member j 0 := by
      let b := decoderHadamardWire j
      unfold decoderHData
      change node.syndromePacket member (syndromeDataSite (finProdFinEquiv.symm (finProdFinEquiv b)).1
        (finProdFinEquiv.symm (finProdFinEquiv b)).2) = _
      rw [Equiv.symm_apply_apply]
      change _ = Sum.inr (node,(cczDecoderBellPacketChoice j 0).selected (member node))
      rw [cczDecoderBellPacketChoice_data]
      change node.syndromePacket member (syndromeSites (.inl b)) = _
      change Sum.inr (node,match syndromeSites.symm (syndromeSites (.inl b)) with
        | .inl (i,k) => CCZNodeAuxPacket.useOutput (member node k) k i
        | .inr (.inl (i,c)) => CCZNodeAuxPacket.checkX i c
        | .inr (.inr (i,c)) => CCZNodeAuxPacket.checkZ i c) = _
      rw [Equiv.symm_apply_apply]
    rw [hPacket]
    rfl
  · funext p
    rw [hRight]
    let w := P.originalDecoderFirstFreshPlace node member (j,finProdFinEquiv p)
    have hr : r w = x w.val := ambientPacketBasis_unused (P.syndromePlace node member) x w
    let q := P.decoderBellPlace node member j
    change packetBit (r w) = (ambientPacketBasis q x).1 1 p
    rw [hr,ambientPacketBasis_used]
    apply congrArg (packetBit ∘ x)
    change P.place (.inr (node,CCZNodeAuxPacket.decoderH j 0),finProdFinEquiv p) =
      P.place (cczDecoderBellPacket node member j 1,finProdFinEquiv p)
    apply congrArg (fun a : CCZTreePacket depth => P.place (a,finProdFinEquiv p))
    change Sum.inr (node,CCZNodeAuxPacket.decoderH j 0) =
      Sum.inr (node,(cczDecoderBellPacketChoice j 1).selected (member node))
    rw [cczDecoderBellPacketChoice_first]

private theorem cvqcPrivate1_originalNodeRetiredParent_decoderInactive
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.2.2.1 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2.2.2.1 := by
  let C := originalDecoderActiveBasis v (P.OriginalDecoderExternalReference node member)
  let E := P.originalNodeDecoderTerminalBasis node member
  let W := originalDecoderInactiveWorkingEquiv
  have hWork (z : Qubits ambient) : originalDecoderWorkingOutput (E z).1 =
      P.decoderWorkingReport node member 11 z := by
    let S := ambientPacketBasis (P.syndromePlace node member)
    let a (j : Fin 42) := P.decoderPacketReport z (node.decoderWorkingPackets member 0 j)
    have hData := P.syndromeData_eq_decoderWorking node member z
    change (syndromeRegisterBasis (Report v) (S z).1).1 = a at hData
    change originalDecoderWorkingOutput
      (P.originalDecoderFullInputBasis node member ((syndromeRegisterBasis (Report v) (S z).1).1,(S z).2)).2 = _
    rw [hData]
    exact P.originalDecoderWorkingOutput_physical node member z
  have hSlice (z : Qubits ambient) :
      (C (E z).1).1 ∘ W.symm =
        (selectedRegister firstCandidateAddress (Report v) (P.decoderWorkingReport node member 11 z)).2 :=
    (originalDecoderActiveBasis_inactive (E z).1).trans
      (congrArg (fun b => (selectedRegister firstCandidateAddress (Report v) b).2) (hWork z))
  change (C (E x).1).1 = (C (E y).1).1
  funext i
  have hRet := (hSlice x).trans ((P.decoderTail_retired_congr node member h).trans (hSlice y).symm)
  have hAt := congrFun hRet (W i)
  change (C (E x).1).1 (W.symm (W i)) = (C (E y).1).1 (W.symm (W i)) at hAt
  rw [Equiv.symm_apply_apply] at hAt
  exact hAt

private theorem cvqcPrivate1_originalNodeRetiredParent_lower
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2.2.2.2 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2.2.2.2 := by
  let S := ambientPacketBasis (P.syndromePlace node member)
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let L := P.originalDecoderLowerBasis node member
  let F := P.originalUseSyndromeReferenceBasis node member
  have hLow (z : Qubits ambient) : (L (J (S z).2).2).1 = (F (S z).2).1 :=
    P.originalDecoderLowerBasis_syndrome node member 0 (S z).2
  change (L (J (S x).2).2).1 = (L (J (S y).2).2).1
  rw [hLow x,hLow y]
  ext i p
  obtain ⟨j,k⟩ := i
  obtain ⟨⟨g,r⟩,rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 2 ≃ Fin 6).surjective k
  have hx := congrFun (P.originalUseSyndromeReferenceBasis_lower node member x j g r) p
  have hy := congrFun (P.originalUseSyndromeReferenceBasis_lower node member y j g r) p
  change (F (S x).2).1 (j,finProdFinEquiv (g,r)) p = _ at hx
  change (F (S y).2).1 (j,finProdFinEquiv (g,r)) p = _ at hy
  rw [hx,hy]
  unfold useBankLowerReport
  rw [ambientPacketBasis_used,ambientPacketBasis_used]
  apply congrArg packetBit
  let a := useBankLowerSlot (member node j) g r
  have hRet := h _ (finProdFinEquiv p) (node.unusedUseBank_mem_retired member j a (fun w =>
    (terminalWork_ne_lower (member node j) w (g,r)).symm))
  simpa only [a,P.useBankPlace_packet] using hRet

/-- All original retired reports depend only on wires that remain
outside the support of every subsequent node. -/
theorem originalNodeRetiredParentPlacement_reports_congr
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).2 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2 := by
  let E := P.originalNodeRetiredParentPlacement node member split tr
  have hUse : (E x).2.1 = (E y).2.1 := by
    change (P.originalNodeRetiredParentPlacement node member split tr x).2.1 =
      (P.originalNodeRetiredParentPlacement node member split tr y).2.1
    rw [P.cvqcPrivate1_originalNodeRetiredParent_use,P.cvqcPrivate1_originalNodeRetiredParent_use]
    funext i s j p
    rw [P.originalNodeUseTerminalBasis_raw,P.originalNodeUseTerminalBasis_raw,
      P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
    let a := nativeLocalUseRole split tr (member node i) i s ((cczUseReadWord s).get j)
    exact congrArg packetBit (h _ _ (node.unusedUseBank_mem_retired member i a (fun w =>
      terminalRaw_ne_work split tr (member node i) i ⟨s,j⟩ w)))
  have hBell : (E x).2.2.1.2 = (E y).2.2.1.2 := by
    funext g
    exact (P.cvqcPrivate1_originalNodeRetiredParent_bellAt node member split tr x g).trans
      ((P.decoderBell_retired_congr node member h g.1).trans
        (P.cvqcPrivate1_originalNodeRetiredParent_bellAt node member split tr y g).symm)
  exact Prod.ext hUse (Prod.ext (Prod.ext
    (P.cvqcPrivate1_originalNodeRetiredParent_syndrome node member split tr h) hBell)
    (Prod.ext (P.cvqcPrivate1_originalNodeRetiredParent_decoderInactive node member split tr h)
      (P.cvqcPrivate1_originalNodeRetiredParent_lower node member split tr h)))

/-- The unused prepared alternatives remain outside the subsequent
node along with both original retired readout banks. -/
theorem originalNodeRetiredParentPlacement_unused_congr
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) {x y : Qubits ambient}
    (h : P.RetiredAgree node member x y) :
    (P.originalNodeRetiredParentPlacement node member split tr x).1.2.1 =
      (P.originalNodeRetiredParentPlacement node member split tr y).1.2.1 := by
  rw [P.cvqcPrivate1_originalNodeRetiredParent_useInactive,P.cvqcPrivate1_originalNodeRetiredParent_useInactive]
  funext i g s p
  rw [P.originalNodeUseTerminalBasis_inactive,P.originalNodeUseTerminalBasis_inactive,
    P.fullNodeBankBasis_at,P.fullNodeBankBasis_at]
  let a := terminalInactiveSlot (member node i) (g,s)
  exact congrArg packetBit (h _ _ (node.unusedUseBank_mem_retired member i a (fun w =>
    (terminalWork_ne_inactive (member node i) w (g,s)).symm)))

end
end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestReportMass


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10500

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms.Complexity HonestSourceEval TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)

abbrev OriginalForestReports (v depth : ℕ) (J : Type*) := J → CCZTreeNode depth → OriginalNodeRecords v

/-- The weight of an original chronological report history. It uses the
actual child outputs and all original local key banks. -/
def originalForestReportWeight
    (K : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → Fin 14 → Fin 3 → Bool)
    (leaf : Fin (cczRootJobIndices R.jobs).length → Fin (14^depth) → RegisterKeys v 3)
    (raw : OriginalForestReports v depth (Fin (cczRootJobIndices R.jobs).length)) : ℝ :=
  ∏ j, ∏ node, originalTreeNodeRecordWeight split tracks R.π (K j) (order j) (leaf j) (raw j) node (raw j node)

/-- Strictness of the individual physical node paths on every original
root, with the exact earlier child results determining the next keys. -/
def OriginalForestReportsStrict
    (K : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → Fin 14 → Fin 3 → Bool)
    (leaf : Fin (cczRootJobIndices R.jobs).length → Fin (14^depth) → RegisterKeys v 3)
    (raw : OriginalForestReports v depth (Fin (cczRootJobIndices R.jobs).length)) : Prop :=
  ∀ j node, (originalTreeNodeResult split tracks R.π (K j) (order j) (leaf j) (raw j) node).isSome = true

/-- The strict original report histories retain the full normalized
local weight, including all child-dependent feedback across each tree. -/
theorem originalForestReportWeight_strict_total [Fintype (OriginalNodeRecords v)] [Nonempty (OriginalNodeRecords v)]
    (K : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin (cczRootJobIndices R.jobs).length → CCZTreeNode depth → Fin 14 → Fin 3 → Bool)
    (leaf : Fin (cczRootJobIndices R.jobs).length → Fin (14^depth) → RegisterKeys v 3) :
    (∑ raw, if R.OriginalForestReportsStrict split tracks K order leaf raw then
      R.originalForestReportWeight split tracks K order leaf raw else 0) = 1 := by
  let w (j : Fin (cczRootJobIndices R.jobs).length) (r : CCZTreeNode depth → OriginalNodeRecords v) :=
    ∏ node, originalTreeNodeRecordWeight split tracks R.π (K j) (order j) (leaf j) r node (r node)
  have hZero (raw : OriginalForestReports v depth (Fin (cczRootJobIndices R.jobs).length))
      (h : ¬ R.OriginalForestReportsStrict split tracks K order leaf raw) :
      R.originalForestReportWeight split tracks K order leaf raw = 0 := by
    unfold OriginalForestReportsStrict at h
    push Not at h
    obtain ⟨j,node,hfail⟩ := h
    let child := originalTreeChildKeys split tracks R.π (K j) (order j) (leaf j) (raw j) node
    have hb : ¬ OriginalNodeStrictReplayAt split tracks R.π (order j node) (K j node) child node (raw j node) := by
      intro hp
      apply hfail
      rw [originalTreeNodeResult_eq]
      exact (originalNodeStrictResult_isSome ..).mpr hp
    have hLocal : originalTreeNodeRecordWeight split tracks R.π (K j) (order j) (leaf j) (raw j) node (raw j node) = 0 :=
      originalNodeRecordWeight_zero_outside split tracks R.π (order j node) (K j node) (originalNodeUseInput (K j node) child)
        (originalNodeDerivedSyndrome split tracks R.π (order j node) (K j node) child node) (fun _ _ => originalNodeDecoderKeys (K j node)) _ hb
    have hj : w j (raw j) = 0 := Finset.prod_eq_zero (Finset.mem_univ node) hLocal
    exact Finset.prod_eq_zero (Finset.mem_univ j) hj
  calc
    _ = ∑ raw, R.originalForestReportWeight split tracks K order leaf raw := by
      refine Finset.sum_congr rfl (fun raw _ => ?_)
      split
      · rfl
      · rename_i h
        exact (hZero raw h).symm
    _ = ∏ j, ∑ raw, w j raw := (Fintype.prod_sum w).symm
    _ = 1 := by simp only [w,originalTreeNodeRecordWeight_total,Finset.prod_const_one]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeLiveReadout


set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 10500
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript TrapCode CCZInjection Distillation CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] originalNodeRetainedTapeEquiv originalNodeUsePads originalNodeSyndromeKeys

private abbrev cvqcPrivate3_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate3_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)

/-- Read the original clipped replies from the same adaptive native
path used by its strict guard and full ciphertext replay. -/
theorem originalNodeClippedReplies_adaptive {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (P : Prover) (next : Transcript → Str) (start cap : ℕ) (prior : Transcript)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let begin := start+rank*cvqcPrivate3_Rounds
    prior.length = begin → ∀ a : Path P begin cvqcPrivate3_Rounds,
      let τ := adaptiveResourceHistory P next begin cvqcPrivate3_Rounds a prior
      let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive P next begin cvqcPrivate3_Rounds a prior) 0
      ∀ k : Fin cvqcPrivate3_Rounds, R.acceptedNodeClippedReplies start cap τ j node k = (List.ofFn (F.raw k.val)).take cap := by
  intro rank begin hPrior a τ F k
  let fields := NativePacketPathFields.adaptive P next begin cvqcPrivate3_Rounds a prior
  have h := NativePacketPathFields.adaptive_raw_at P next begin cvqcPrivate3_Rounds a prior k.val k.isLt
  dsimp only at h
  change _ = (τ.getD (prior.length+k.val) ([],[])).2 at h
  have hFields : List.ofFn (F.raw k.val) = List.ofFn (fields.raw k.val) :=
    congrArg (fun i => List.ofFn (fields.raw i)) (Nat.zero_add k.val)
  rw [hFields,show List.ofFn (fields.raw k.val) = _ from h,List.getD_eq_getElem?_getD,hPrior]
  have hi : start+(rank*cvqcPrivate3_Rounds+k.val) = begin+k.val := (Nat.add_assoc ..).symm
  change (((τ[start+(rank*cvqcPrivate3_Rounds+k.val)]?).map Prod.snd).getD []).take cap =
    ((τ[begin+k.val]?.getD ([],[])).2).take cap
  rw [hi]
  cases τ[begin+k.val]? <;> rfl

/-- On a fixed literal raw node path, condition the original admitted
readout on its selected members and its surviving pad. The unique
passing decoded refinement gives exactly that same physical density. -/
theorem originalNodeRetainedKeyReadout_eq {v depth ambient lam reports : ℕ} {C : TargetCircuit}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (prover : Prover) (next : Transcript → Str) (prior : Transcript)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (ψ : QState prover.n) (live : RegisterKeys v 3)
    (read : Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let begin := start+rank*cvqcPrivate3_Rounds
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    prior.length = begin →
    R.stateAt split tracks start cap prior = some seed →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    ∀ a : Path prover begin cvqcPrivate3_Rounds,
      let τ := adaptiveResourceHistory prover next begin cvqcPrivate3_Rounds a prior
      let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive prover next begin cvqcPrivate3_Rounds a prior) 0
      let D := amplitudeDensity ((adaptiveRecords prover next begin cvqcPrivate3_Rounds a prior).foldl replayRecord ψ)
      let admissible := ∃ s, R.stateAt split tracks start cap τ = some s ∧
        cczStateMembers first s.verifierState node = member j node ∧
        P.liveTreePad B.keyDigits s ∘ node.retainedPacket (member j) = live
      (if admissible then read D else 0) =
        ∑ b : cvqcPrivate3_Labels,
          if (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i)) ∧
              (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2 = live then
            read (originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ)
          else 0 := by
  intro rank begin first P K child old ord hPrior hSeed hFrontier a τ F D admissible
  let guard (b : cvqcPrivate3_Labels) := originalNodeTapeGuards R.π split tracks cap F old.1 old.2.1 old.2.2 b
  let pick (b : cvqcPrivate3_Labels) := (∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i)) ∧
    (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2 = live
  have hLen : τ.length = start+(rank+1)*cvqcPrivate3_Rounds := by
    rw [adaptiveResourceHistory_length,hPrior,Nat.succ_mul,Nat.add_assoc]
  have hTakeEnd : τ.take (start+(rank+1)*cvqcPrivate3_Rounds) = τ := by rw [← hLen,List.take_length]
  have hTakeStart : τ.take (start+rank*cvqcPrivate3_Rounds) = prior := by
    change τ.take begin = prior
    rw [← hPrior]
    exact List.take_append_length
  have hAt : R.stateAt split tracks start cap (τ.take (start+rank*cvqcPrivate3_Rounds)) = some seed := hTakeStart.symm ▸ hSeed
  have hRaw := R.originalNodeClippedReplies_adaptive prover next start cap prior j node hPrior a
  have hGuard : admissible ↔ ∃ b : cvqcPrivate3_Labels, pick b ∧ guard b := by
    constructor
    · rintro ⟨s,hs,hm,hk⟩
      obtain ⟨b,z,hMember,hPass,hPad⟩ := R.stateAt_literalPreparedNode_guards B hJobs hRoster split tracks start cap τ
        j node member keys seed s F hLen.ge hAt (hTakeEnd.symm ▸ hs) hFrontier hRaw hm
      exact ⟨(b,z),⟨hMember,hPad.trans hk⟩,hPass⟩
    · rintro ⟨⟨b,z⟩,⟨hMember,hk⟩,hPass⟩
      obtain ⟨s,hs,hm,hPad⟩ := R.stateAt_literalPreparedNode_of_guards (reports := reports) B hJobs hRoster split tracks start cap τ
        j node member keys seed F b z hUse hSyn hBell hLen.ge hAt hFrontier hRaw hMember hPass
      exact ⟨s,hTakeEnd ▸ hs,hm,hPad.trans hk⟩
  have hTest (b : cvqcPrivate3_Labels) : (if pick b then read (originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ) else 0) =
      if pick b ∧ guard b then read D else 0 := by
    by_cases hp : pick b
    · rw [if_pos hp]
      by_cases hg : guard b
      · rw [if_pos ⟨hp,hg⟩]
        obtain ⟨s,hs,_,_⟩ := hGuard.mpr ⟨b,hp,hg⟩
        have hAll := (R.acceptedNodePrefix_schedule_complete split tracks prover next start cap
          (R.literalForestNodeEquiv (j,node)) a prior hPrior s hs).1
        have h := originalNodeRefinedPhysicalDensity_eq_ite prover next begin cvqcPrivate3_Rounds 0 a prior hAll
          (Nat.zero_add cvqcPrivate3_Rounds).le R.π split tracks cap old b ψ
        dsimp only at h
        rw [List.drop_zero,List.take_of_length_le (adaptiveRecords_length prover next begin cvqcPrivate3_Rounds a prior).le,
          if_pos hg] at h
        exact congrArg read h
      · rw [if_neg (fun h => hg h.2)]
        rw [originalNodeRefinedPhysicalDensity_zero_of_guard R.π split tracks cap F old b ψ hg,map_zero]
    · rw [if_neg hp,if_neg (fun h => hp h.1)]
  change (if admissible then read D else 0) = ∑ b : cvqcPrivate3_Labels, if pick b then _ else 0
  simp only [hTest]
  by_cases hb : ∃ b : cvqcPrivate3_Labels, pick b ∧ guard b
  · rw [if_pos (hGuard.mpr hb)]
    obtain ⟨b,hb⟩ := hb
    rw [Finset.sum_eq_single b,if_pos hb]
    · intro c _ hc
      apply if_neg
      intro hc'
      exact hc (originalNodeTapeGuards_unique R.π split tracks cap F old.1 old.2.1 old.2.2 hc'.2 hb.2)
    · simp
  · rw [if_neg (fun h => hb (hGuard.mp h))]
    exact (Finset.sum_eq_zero fun b _ => if_neg (fun h => hb ⟨b,h⟩)).symm

/-- Schedule the same positive native continuation at the actual retained
key, then sum over the unique admissible key group. -/
theorem originalNodeRetainedReadout_eq {v depth ambient lam reports : ℕ} {C : TargetCircuit}
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (keys : Fin (cczRootJobIndices R.jobs).length → MagicSource depth → RegisterKeys v 3)
    (seed : NativeCCZKeyState v) (prover : Prover) (next : Transcript → Str) (prior : Transcript)
    (hUse : ∀ k, (cczUseReadWord k).length*(3*7^v) ≤ reports)
    (hSyn : 36*(3*7^v) ≤ reports) (hBell : 2*(3*7^v) ≤ reports)
    (ψ : QState prover.n)
    (read : RegisterKeys v 3 → Matrix (Qubits prover.n) (Qubits prover.n) ℂ →ₗ[ℂ] Y) :
    let rank := (R.literalForestNodeEquiv (j,node)).val
    let begin := start+rank*cvqcPrivate3_Rounds
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let K (p : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,p)) B.keyDigits
    let child (i : Fin 14) := keys j (node.childSource i)
    let old := (originalNodeUsePads node (member j) tracks K child,originalNodeCheckKeys K,originalNodeDecoderKeys K)
    let ord (i : Fin 14) (g : Fin 3) := R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
    prior.length = begin →
    R.stateAt split tracks start cap prior = some seed →
    R.OriginalCCZForestFrontier B hJobs member keys rank seed →
    ∀ a : Path prover begin cvqcPrivate3_Rounds,
      let τ := adaptiveResourceHistory prover next begin cvqcPrivate3_Rounds a prior
      let F := originalNodeFieldSuffix (NativePacketPathFields.adaptive prover next begin cvqcPrivate3_Rounds a prior) 0
      let D := amplitudeDensity ((adaptiveRecords prover next begin cvqcPrivate3_Rounds a prior).foldl replayRecord ψ)
      ((R.stateAt split tracks start cap τ).elim 0
        (fun s => if cczStateMembers first s.verifierState node = member j node then
            read (P.liveTreePad B.keyDigits s ∘ node.retainedPacket (member j)) D else 0)) =
        ∑ b : cvqcPrivate3_Labels,
          if ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i) then
            read (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2
              (originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ)
          else 0 := by
  intro rank begin first P K child old ord hPrior hSeed hFrontier a τ F D
  let after := R.stateAt split tracks start cap τ
  let keep (s : NativeCCZKeyState v) := P.liveTreePad B.keyDigits s ∘ node.retainedPacket (member j)
  let chosen (s : NativeCCZKeyState v) := cczStateMembers first s.verifierState node = member j node
  let chosenRefinement (b : cvqcPrivate3_Labels) := ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (ord i)
  let refinedKey (b : cvqcPrivate3_Labels) := (originalNodeRetainedTapeEquiv R.π split tracks b.1 b.2 old).2.2.2.2.2
  let refined (b : cvqcPrivate3_Labels) := originalNodeRefinedPhysicalDensity R.π split tracks cap F old b ψ
  have hCell (l : RegisterKeys v 3) :
      (if ∃ s, after = some s ∧ chosen s ∧ keep s = l then read l D else 0) =
        ∑ b : cvqcPrivate3_Labels, if chosenRefinement b ∧ refinedKey b = l then read l (refined b) else 0 :=
    R.originalNodeRetainedKeyReadout_eq B hJobs hRoster split tracks start cap j node member keys seed prover next prior
      hUse hSyn hBell ψ l (read l) hPrior hSeed hFrontier a
  have hLeft : after.elim 0 (fun s => if chosen s then read (keep s) D else 0) =
      ∑ l : RegisterKeys v 3, if ∃ s, after = some s ∧ chosen s ∧ keep s = l then read l D else 0 := by
    clear hCell
    cases after with
    | none => simp
    | some s =>
      by_cases hChoose : chosen s
      · simp only [Option.elim,Option.some.injEq,exists_eq_left',hChoose,if_true,true_and]
        symm
        calc
          _ = (if keep s = keep s then read (keep s) D else 0) :=
            Finset.sum_eq_single_of_mem (f := fun l => if keep s = l then read l D else 0)
              (keep s) (Finset.mem_univ _) (fun l _ hl => if_neg (Ne.symm hl))
          _ = _ := if_pos rfl
      · simp [hChoose]
  have hRight (b : cvqcPrivate3_Labels) :
      (∑ l : RegisterKeys v 3, if chosenRefinement b ∧ refinedKey b = l then read l (refined b) else 0) =
        if chosenRefinement b then read (refinedKey b) (refined b) else 0 := by
    by_cases hb : chosenRefinement b
    · simp only [hb,true_and,if_true]
      calc
        _ = (if refinedKey b = refinedKey b then read (refinedKey b) (refined b) else 0) :=
          Finset.sum_eq_single_of_mem (f := fun l => if refinedKey b = l then read l (refined b) else 0)
            (refinedKey b) (Finset.mem_univ _) (fun l _ hl => if_neg (Ne.symm hl))
        _ = _ := if_pos rfl
    · simp [hb]
  change after.elim 0 (fun s => if chosen s then read (keep s) D else 0) = _
  rw [hLeft]
  simp only [hCell]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => hRight b

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalNodeOrder


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms.Complexity HonestSourceEval HNTest.NativeMeasurement

/-- The original controlled-gadget job in the CCZ verifier and the Four
column at that job read the same private order bit. -/
theorem auxNodeOriginalOrder_eq_tape {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (gates reports : ℕ) (digits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :
    (FourRosterReplay.secrets P.tapes).getD (cczUseControlJob (firstNodeJob before node) i g) false =
      P.auxNodeOriginalOrder gates reports digits hSlots node i g := by
  let a : CCZPreparedAuxJob := .inr (.inr (.inr (finProdFinEquiv (i,g))))
  let j := auxJob (before := before) (after := after) node a
  have hJ : j.val = cczUseControlJob (firstNodeJob before node) i g := by
    unfold j auxJob
    rw [cczGlobalAuxJob_val]
    change firstNodeJob before node+(229+(finProdFinEquiv (i,g) : Fin 42).val) = _
    unfold cczUseControlJob
    omega
  have hFit : j.val < (FourRosterReplay.secrets P.tapes).length := by
    rw [FourRosterReplay.secrets,List.length_map,← P.tapes_length]
    exact j.isLt
  rw [← hJ,List.getD_eq_getElem _ _ hFit]
  rfl

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

namespace QSampVerif.TargetAcceptedLayout

open QAlgorithms.Complexity HonestSourceEval HNTest.NativeMeasurement TriorthogonalCCZ

/-- A canonical physical root block shares the verifier's exact private
order reads at every native controlled-gadget cut. -/
theorem originalCCZBlock_order_eq {v depth ambient lam : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout v depth ambient lam C) {before after : List PreparationTreeKind}
    (hJobs : protocolPreparationJobs lam C = cczGlobalJobs depth before after)
    (R : NativeCCZRun v depth ambient) (boundary : ℕ) (tape : Str)
    (hTapes : B.tapes = protocolPreparationRunTapes lam C boundary tape)
    (hOrders : R.orders = protocolDistillationOrderTable lam C boundary tape)
    (gates reports : ℕ) (digits : ∀ d ∈ (B.originalCCZBlock hJobs).keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) :
    R.orders.getD (cczUseControlJob (CCZGlobalPreparationLayout.firstNodeJob before node) i g) false =
      (B.originalCCZBlock hJobs).auxNodeOriginalOrder gates reports digits hSlots node i g := by
  rw [(B.originalCCZBlock hJobs).auxNodeOriginalOrder_eq_tape gates reports digits hSlots node i g |>.symm,hOrders]
  unfold protocolDistillationOrderTable FourRosterReplay.secrets
  change ((protocolPreparationRunTapes lam C boundary tape).map (fun w => w.getD 0 false)).getD _ _ =
    (B.tapes.map (fun w => w.getD 0 false)).getD _ _
  rw [hTapes]

end QSampVerif.TargetAcceptedLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalSelectedNodeSend


set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 9300
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript TrapCode CCZInjection Distillation NativeProgramEncoding

private abbrev cvqcPrivate5_Rounds := cczDistillationNodeRounds

/-- On every admitted original node prefix, the actual clipped verifier
send is the common fixed-member native send. The original verifier
still uses its own tape and literal raw records to establish admission. -/
theorem originalSelectedNodeNext_onPath {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x tape : Str) (start gates reports : ℕ)
    (τ : Transcript) (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (seed : NativeCCZKeyState v) (final : RegisterKeys v 42) :
    let rank := R.literalForestNodeEquiv (j,node)
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let cap := V.msgBound x
    let begin := start+rank.val*cvqcPrivate5_Rounds
    let raw := R.acceptedNodeClippedReplies start cap τ j node
    start+(rank.val+1)*cvqcPrivate5_Rounds ≤ τ.length →
    R.stateAt split tracks start cap (τ.take begin) = some seed →
    (∀ t : Transcript, τ.take begin <+: t → ∀ h : t.length-start < R.horizon, V.next (V.view x tape t) =
      ((R.stateAt split tracks start cap t).map (R.command split tracks (t.length-start) gates reports h)).getD []) →
    ∀ (_path : P.HonestCCZNodeLiteralPath node member first B.keyDigits
      (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final)
      (k : Fin cvqcPrivate5_Rounds),
      let t := τ.take (begin+k.val)
      (V.next (V.view x tape t)).take cap =
        P.originalCCZSelectedNodeNext node member split tracks begin gates reports cap t := by
  intro rank first P cap begin raw hLength hSeed hRoute path k t
  have hLen : t.length = begin+k.val := by
    change (τ.take (begin+k.val)).length = _
    rw [List.length_take_of_le]
    unfold begin
    rw [Nat.succ_mul] at hLength
    have hk := k.isLt
    omega
  let r : Fin R.horizon := finProdFinEquiv (rank,k)
  have hClock : t.length-start = r.val := by
    rw [hLen]
    change start+rank.val*cvqcPrivate5_Rounds+k.val-start = k.val+cvqcPrivate5_Rounds*rank.val
    rw [Nat.mul_comm cvqcPrivate5_Rounds rank.val]
    omega
  have hAt := R.stateAt_literalPreparedNodePath B hJobs hRoster split tracks start cap τ j node member seed final
    hLength hSeed path k.castSucc
  have hAt' : R.stateAt split tracks start cap t = some (path.state k.castSucc) := hAt
  have hPref : τ.take begin <+: t := List.take_prefix_take_left (Nat.le_add_right ..)
  have hRoute' := hRoute t hPref (hClock.symm ▸ r.isLt)
  rw [hAt',Option.map_some,Option.getD_some] at hRoute'
  have hIndex {m n : ℕ} (h : m = n) (hm : m < R.horizon) (hn : n < R.horizon) :
      R.command split tracks m gates reports hm (path.state k.castSucc) =
        R.command split tracks n gates reports hn (path.state k.castSucc) := by
    subst n
    rfl
  have hCommand := hIndex hClock (hClock.symm ▸ r.isLt) r.isLt
  have hEval := (R.literalPreparedNodeRound B hJobs hRoster split tracks j node k (raw k) (path.state k.castSucc)
    B.keyDigits).2 gates reports
  have hCommon := P.roundEval_onOriginalSelectedPath node member first B.keyDigits
    (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final path split tracks k
  have hEnc {A D : EvalCircuit} (hAD : A = D) (hA : A.N ≤ ambient) (hD : D.N ≤ ambient) :
      evalProgram ambient gates reports A hA = evalProgram ambient gates reports D hD := by
    subst D
    rfl
  have hSend : V.next (V.view x tape t) =
      evalProgram ambient gates reports (P.roundEval split tracks node member k)
        (P.roundEval_wires split tracks node member k).le :=
    hRoute'.trans (hCommand.trans (hEval.trans (hEnc hCommon _ _)))
  rw [hSend]
  have hk : t.length-begin = k.val := by omega
  unfold CCZGlobalPreparationLayout.originalCCZSelectedNodeNext
  rw [dif_pos (hk.symm ▸ k.isLt)]
  have hK : (⟨t.length-begin,hk.symm ▸ k.isLt⟩ : Fin cvqcPrivate5_Rounds) = k := Fin.ext hk
  exact congrArg (List.take cap) (hEnc (congrArg (P.roundEval split tracks node member) hK.symm) _ _)

/-- One admitted original 154-reply record can be evaluated by the
same fixed public sender over its entire physical Kraus expansion. -/
theorem originalSelectedNodeRecords_onPath {v depth ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V : ClassicalVerifier) (x tape : Str) (start gates reports : ℕ)
    (j : Fin (cczRootJobIndices R.jobs).length) (node : CCZTreeNode depth)
    (member : CCZPublicMembers depth) (seed : NativeCCZKeyState v) (final : RegisterKeys v 42)
    (prover : Prover) (prior : Transcript) :
    let rank := R.literalForestNodeEquiv (j,node)
    let first := j.val*cczDistillationNodes depth
    let P := R.originalCCZReplayBlock B hJobs j
    let cap := V.msgBound x
    let begin := start+rank.val*cvqcPrivate5_Rounds
    let next (t : Transcript) := (V.next (V.view x tape t)).take cap
    let fixed := P.originalCCZSelectedNodeNext node member split tracks begin gates reports cap
    prior.length = begin → R.stateAt split tracks start cap prior = some seed →
    (∀ t : Transcript, prior <+: t → ∀ h : t.length-start < R.horizon, V.next (V.view x tape t) =
      ((R.stateAt split tracks start cap t).map (R.command split tracks (t.length-start) gates reports h)).getD []) →
    ∀ a : Path prover begin cvqcPrivate5_Rounds,
      let τ := adaptiveResourceHistory prover next begin cvqcPrivate5_Rounds a prior
      let raw := R.acceptedNodeClippedReplies start cap τ j node
      ∀ (_path : P.HonestCCZNodeLiteralPath node member first B.keyDigits
        (P.roundAdvance split tracks node first R.π R.orders B.keyDigits) raw seed final),
        adaptiveRecords prover next begin cvqcPrivate5_Rounds a prior = adaptiveRecords prover fixed begin cvqcPrivate5_Rounds a prior := by
  intro rank first P cap begin next fixed hLen hSeed hRoute a τ raw path
  have hτ : τ.length = prior.length+cvqcPrivate5_Rounds := adaptiveResourceHistory_length prover next begin cvqcPrivate5_Rounds a prior
  have hLength : start+(rank.val+1)*cvqcPrivate5_Rounds ≤ τ.length := by
    rw [hτ,hLen,Nat.succ_mul,Nat.add_assoc]
  have hPrior : τ.take begin = prior := by
    rw [← hLen]
    exact List.take_append_length
  apply adaptiveRecords_eq_of_prefixCommand
  intro i hi
  change next (τ.take (prior.length+i)) = fixed (τ.take (prior.length+i))
  rw [hLen]
  exact R.originalSelectedNodeNext_onPath B hJobs hRoster split tracks V x tape start gates reports τ j node member
    seed final hLength (hPrior.symm ▸ hSeed) (fun t ht => hRoute t (hPrior ▸ ht)) path ⟨i,hi⟩

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript TrapCode CCZInjection Distillation NativeProgramEncoding

/-- The common ciphertext node fields are independent of both prior
private bytes and the revealed private preparation keys. At the same
physical carrier and clock they use exactly the same public messages
and original raw replies. -/
theorem originalCCZSelectedNodeFields_eq_of_place {v depth ambient : ℕ} {before after before' after' : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after) (Q : CCZGlobalPreparationLayout v depth ambient before' after')
    (hPlace : P.place = Q.place)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start gates reports cap : ℕ)
    (prover : Prover) (a : Path prover start cczDistillationNodeRounds) (left right : Transcript)
    (hLength : left.length = right.length) :
    NativePacketPathFields.adaptive prover (P.originalCCZSelectedNodeNext node member split tracks start gates reports cap)
      start cczDistillationNodeRounds a left =
    NativePacketPathFields.adaptive prover (Q.originalCCZSelectedNodeNext node member split tracks start gates reports cap)
      start cczDistillationNodeRounds a right := by
  unfold NativePacketPathFields.adaptive
  apply congrArg _
  apply adaptiveRecords_eq_of_length _ _ _ _ _ _ _ _ hLength
  intro t u hLen
  unfold originalCCZSelectedNodeNext
  by_cases hFit : t.length-start < cczDistillationNodeRounds
  · have hRight : u.length-start < cczDistillationNodeRounds := hLen ▸ hFit
    rw [dif_pos hFit,dif_pos hRight]
    let k : Fin cczDistillationNodeRounds := ⟨t.length-start,hFit⟩
    have hRightRound : (⟨u.length-start,hRight⟩ : Fin cczDistillationNodeRounds) = k :=
      Fin.ext (congrArg (· - start) hLen.symm)
    have hEval := (P.roundEval_eq_of_place Q hPlace split tracks node member k).trans
      (congrArg (Q.roundEval split tracks node member) hRightRound.symm)
    have hCode {p q : EvalCircuit} (he : p = q) (hp : p.N ≤ ambient) (hq : q.N ≤ ambient) :
        evalProgram ambient gates reports p hp = evalProgram ambient gates reports q hq := by cases he; rfl
    exact congrArg (List.take cap) (hCode hEval _ _)
  · have hRight : ¬ u.length-start < cczDistillationNodeRounds := hLen ▸ hFit
    rw [dif_neg hFit,dif_neg hRight]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


