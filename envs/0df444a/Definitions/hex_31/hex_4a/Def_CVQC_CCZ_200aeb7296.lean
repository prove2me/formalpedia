-- Prove2me | Definitions.hex_31.hex_4a.Def_CVQC_CCZ_200aeb7296
-- name    : CVQC_CCZ_200aeb7296
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:00:22.722161+00:00
-- url     : https://prove2.me/theorems/314a0930-cf89-5bc9-bc3c-7f79115b2e7f
-- title:
--   CCZ Native Prepared Aux Roster
-- statement:
--   - **CCZ Native Prepared Aux Roster.** Exactly the live Four roots belonging to the Section 10 node auxiliaries, after the original Section 11 target resource jobs.
--   - **CCZ Native Original Encoder Joint Input.** The originally supplied ambient input with the actual incoming child pads and arbitrary amplitude on the original loaded reference.
--   - **CCZ Native Original Placed Loaded Resources.** The loaded selected controlled group is exactly the originally decorated member on the actual native packet wires, together with its two independently prepared original lower zero packets.
--   - **CCZ Native Original Tree Seed.** The entire original node-auxiliary portion of the selected roster equals the fresh ingredients of the native bottom-up tree.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativePreparedAuxRoster](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePreparedAuxRoster.lean), [Lem_QSampVerif_CCZNativeOriginalEncoderJointInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalEncoderJointInput.lean), [Lem_QSampVerif_CCZNativeOriginalPlacedLoadedResources](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPlacedLoadedResources.lean), [Lem_QSampVerif_CCZNativeOriginalTreeSeed](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalTreeSeed.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativePreparedAuxRoster.lean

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
import Definitions.hex_32.hex_93.Def_CVQC_CCZ_591866cd14
import Definitions.hex_b3.hex_95.Def_CVQC_CCZ_eff0d1be22
import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_41.hex_b4.Def_CVQC_CCZ_1e1a013635
import Definitions.hex_bf.hex_10.Def_CVQC_CCZ_7ae02d90e7
import Definitions.hex_a4.hex_28.Def_CVQC_TargetCircuit_84803dd432
import Definitions.hex_5d.hex_18.Def_CVQC_CCZ_dc2fc0ea4a


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativePreparedAuxRoster


set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 5300000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

namespace CCZPreparedAuxJob

theorem index_injective : Function.Injective index := by
  intro a b h
  have hv := congrArg Fin.val h
  rcases a with a | (a | (a | a)) <;> rcases b with b | (b | (b | b))
  all_goals
    have ha := a.isLt
    have hb := b.isLt
    simp only [index,packet,CCZPreparedAuxPacket.job] at hv
  all_goals try omega
  · exact congrArg Sum.inl (Fin.ext hv)
  · exact congrArg (Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Fin.ext (by omega))
  · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Fin.ext (by omega))

theorem index_surjective : Function.Surjective index := by
  obtain ⟨e⟩ : Nonempty (CCZPreparedAuxJob ≃ Fin cczDistillationNodeJobs.length) := by
    apply Fintype.card_eq.mp
    simp [CCZPreparedAuxJob,Fintype.card_sum,CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
  have h : Function.Injective (index ∘ e.symm) := index_injective.comp e.symm.injective
  intro j
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective h j
  exact ⟨e.symm k,hk⟩

end CCZPreparedAuxJob

theorem cczTreeNodeOrdinal_surjective (depth : ℕ) : Function.Surjective (cczTreeNodeOrdinal (depth := depth)) := by
  intro i
  have h : i.val < (cczTreeNodeOrder depth).length := i.isLt.trans_eq (cczTreeNodeOrder_length depth).symm
  refine ⟨(cczTreeNodeOrder depth)[i.val]'h,Fin.ext ?_⟩
  exact (cczTreeNodeOrder_nodup depth).idxOf_getElem i.val h

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem cvqcPrivate1_auxRoot_jobVal (a : CCZTreeNode depth × CCZPreparedAuxJob) :
    (auxRoot (before := before) (after := after) a.1 a.2).1.val =
      before.length+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal a.1).val+a.2.index.val := by
  change (auxJob (before := before) (after := after) a.1 a.2).val = _
  rw [auxJob,cczGlobalAuxJob_val]
  simp only [cczNodeRosterBase,CCZPreparedAuxPacket.cczDistillationNodeJobs_length,CCZPreparedAuxJob.index]

private theorem cvqcPrivate1_auxRoot_injective :
    Function.Injective (fun a : CCZTreeNode depth × CCZPreparedAuxJob =>
      auxRoot (before := before) (after := after) a.1 a.2) := by
  intro a b h
  have hj := congrArg (fun q => q.1.val) h
  rw [cvqcPrivate1_auxRoot_jobVal,cvqcPrivate1_auxRoot_jobVal] at hj
  have ha := a.2.index.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
  have hb := b.2.index.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
  have hn : (cczTreeNodeOrdinal a.1).val = (cczTreeNodeOrdinal b.1).val := by omega
  have hr : a.2.index.val = b.2.index.val := by omega
  exact Prod.ext (cczTreeNodeOrdinal_injective depth (Fin.ext hn)) (CCZPreparedAuxJob.index_injective (Fin.ext hr))

/-- Exactly the live Four roots belonging to the Section 10 node
auxiliaries, after the original Section 11 target resource jobs. -/
def isTreeAuxRoot (a : Σ j : Fin (cczGlobalJobs depth before after).length,
    Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) : Prop :=
  FourRosterReplay.isPreparedLeaf a ∧ before.length+cczEvaluationJobs.length ≤ a.1.val ∧
    a.1.val < before.length+cczEvaluationJobs.length+271*cczDistillationNodes depth

private theorem cvqcPrivate1_fin_heq {m n : ℕ} (h : m = n) (a : Fin m) (b : Fin n) (hv : a.val = b.val) : HEq a b := by
  subst n
  exact heq_of_eq (Fin.ext hv)

private theorem cvqcPrivate1_auxRoot_mem_iff (a : Σ j : Fin (cczGlobalJobs depth before after).length,
    Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :
    isTreeAuxRoot a ↔ ∃ z : CCZTreeNode depth × CCZPreparedAuxJob,
      auxRoot (before := before) (after := after) z.1 z.2 = a := by
  constructor
  · rintro ⟨hPrepared,hLow,hHigh⟩
    let offset := before.length+cczEvaluationJobs.length
    let t := a.1.val-offset
    have ht : t < 271*cczDistillationNodes depth := by dsimp [t,offset] at *; omega
    have hn : t/271 < cczDistillationNodes depth := (Nat.div_lt_iff_lt_mul (by decide : 0 < 271)).2 (by omega)
    have hm : t%271 < cczDistillationNodeJobs.length := by
      rw [CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
      exact Nat.mod_lt _ (by decide)
    obtain ⟨node,hNode⟩ := cczTreeNodeOrdinal_surjective depth ⟨t/271,hn⟩
    obtain ⟨job,hJob⟩ := CCZPreparedAuxJob.index_surjective ⟨t%271,hm⟩
    let z := (node,job)
    have hIndex : (auxRoot (before := before) (after := after) z.1 z.2).1 = a.1 := by
      apply Fin.ext
      rw [cvqcPrivate1_auxRoot_jobVal]
      change offset+271*(cczTreeNodeOrdinal node).val+job.index.val = a.1.val
      rw [hNode,hJob]
      have hT := Nat.mod_add_div t 271
      change offset+271*(t/271)+t%271 = a.1.val
      dsimp [t,offset] at *
      omega
    have hKind : (cczGlobalJobs depth before after)[a.1] = job.kind :=
      (congrArg (cczGlobalJobs depth before after).get hIndex).symm.trans (auxJob_kind node job)
    have hNo : (cczGlobalJobs depth before after)[a.1] ≠ .ccz := by
      rw [hKind]
      rcases job with j | (j | (j | j)) <;> intro h <;> cases h
    have hFirst := hPrepared.resolve_left hNo
    refine ⟨z,Sigma.ext hIndex ?_⟩
    apply cvqcPrivate1_fin_heq (congrArg (fun j : Fin (cczGlobalJobs depth before after).length =>
      (cczGlobalJobs depth before after)[j].realCopies depth) hIndex)
    exact hFirst.symm
  · rintro ⟨z,rfl⟩
    refine ⟨Or.inr rfl,?_,?_⟩
    · rw [cvqcPrivate1_auxRoot_jobVal]
      omega
    · rw [cvqcPrivate1_auxRoot_jobVal]
      have hm := z.2.index.isLt.trans_eq CCZPreparedAuxPacket.cczDistillationNodeJobs_length
      have hn := (cczTreeNodeOrdinal z.1).isLt
      omega

/-- Every originally selected auxiliary Four root occurs once, in the
same public order of node and original job used by the evaluator. -/
theorem selectedAuxRoster_product_of_columns (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns : ∀ j : Fin (cczGlobalJobs depth before after).length,
      Fin ((cczGlobalJobs depth before after)[j].realCopies depth) →
        (Fin ((cczGlobalJobs depth before after)[j].resourceRows v) → ZMod 2) → ℂ)
    (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestSelectedProduct F.originalWirePlacement isTreeAuxRoot columns x =
      ∏ node : CCZTreeNode depth, ∏ job : CCZPreparedAuxJob,
        forestColumn F.originalWirePlacement columns
          (auxRoot (before := before) (after := after) node job) x := by
  intro F
  let chart : CCZTreeNode depth × CCZPreparedAuxJob ↪ (Σ j : Fin (cczGlobalJobs depth before after).length,
      Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :=
    ⟨fun z => auxRoot (before := before) (after := after) z.1 z.2,cvqcPrivate1_auxRoot_injective⟩
  have hFilter : Finset.univ.filter isTreeAuxRoot = Finset.univ.map chart := by
    ext a
    rw [Finset.mem_filter,Finset.mem_map]
    simp only [Finset.mem_univ,true_and]
    exact cvqcPrivate1_auxRoot_mem_iff a
  unfold forestSelectedProduct
  rw [hFilter,Finset.prod_map,Fintype.prod_prod_type]
  rfl

theorem selectedAuxRoster_product (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestSelectedProduct F.originalWirePlacement isTreeAuxRoot F.preparedLeaf x =
      ∏ node : CCZTreeNode depth, ∏ job : CCZPreparedAuxJob,
        forestColumn F.originalWirePlacement F.preparedLeaf
          (auxRoot (before := before) (after := after) node job) x :=
  P.selectedAuxRoster_product_of_columns gates reports hDigits hSlots
    (P.fourRosterReplay gates reports hDigits hSlots).preparedLeaf x

end CCZGlobalPreparationLayout

end

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalEncoderJointInput


set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 2600
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate2_Ref := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate2_Children (v : ℕ) := Fin 14 → RegisterBasis v 3

/-- The originally supplied ambient input with the actual incoming
child pads and arbitrary amplitude on the original loaded reference. -/
noncomputable def originalNodeJointCipherColumn
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Ref node member → ℂ) : QState ambient :=
  let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
  let p := originalNodeUsePads node member tr K child
  let E := P.originalNodeLoadedInputBasis node member split tr
  let L := nativeUseLayerInitialEquiv v split tr (P.cvqcPrivate2_Ref node member)
  let kids (x : Qubits ambient) (i : Fin 14) (j : Fin 3) := P.decoderPacketReport x (node.childPacket member i j)
  let kidPhase (x : Qubits ambient) := ∏ i : Fin 14, ∏ j : Fin 3,
    sign ((child i j).z ⬝ᵥ (kids x i j + (child i j).x))
  let kidPull (x : Qubits ambient) (i : Fin 14) (j : Fin 3) := rawZIndex π (child i j) (kids x i j)
  let fresh (x : Qubits ambient) (i : Fin 14) :=
    nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 ((L (E x)).1 i).2
  fun x => encodeRegister v 42 π (originalNodeOuterKeys K)
    (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
    (ambientPacketBasis place x).1 () * ((kidPhase x * η (kidPull x) (L (E x)).2) * ∏ i, fresh x i)

noncomputable def originalNodeBareEncoderData (v : ℕ)
    (a : Fin 14 → RegisterBasis v 6) : ℂ :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun a (_ : Unit) => outerEncodedPlus a)
    (fun j => let f : Fin 3 × Fin 14 := finProdFinEquiv.symm j; a f.2 (f.1.natAdd 3)) ()

/-- The zero-pad encoded data and fourteen arbitrary original child
inputs, on the bare working carrier of the loaded use chronology. -/
noncomputable def originalNodeBareWorkingColumn {R : Type*} (v : ℕ)
    (η : cvqcPrivate2_Children v → R → ℂ) : NativeUseLayerBareRegister v 0 R → ℂ :=
  fun a =>
    let x := (nativeUseBareInitialEquiv v Unit (a.1,())).1
    originalNodeBareEncoderData v x * η (fun i j => x i (j.castAdd 3)) a.2

noncomputable def originalNodeJointLoadedBare
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Ref node member → ℂ) : NativeUseLayerBareRegister v 0 (P.cvqcPrivate2_Ref node member) → ℂ :=
  fun a =>
    let x := nativeUseBareInitialEquiv v (P.cvqcPrivate2_Ref node member) a
    originalNodeBareEncoderData v x.1 * η (fun i j => x.1 i (j.castAdd 3)) x.2

private theorem cvqcPrivate2_nativeUseBareInitialEquiv_reference {R : Type*} (v : ℕ)
    (a : NativeUseLayerBareRegister v 0 R) :
    nativeUseBareInitialEquiv v R a = ((nativeUseBareInitialEquiv v Unit (a.1,())).1,a.2) := rfl

theorem originalNodeJointLoadedBare_eq_workingColumn
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Ref node member → ℂ) :
    P.originalNodeJointLoadedBare node member η = originalNodeBareWorkingColumn v η := by
  funext a
  let f (x : (Fin 14 → RegisterBasis v 6) × P.cvqcPrivate2_Ref node member) :=
    originalNodeBareEncoderData v x.1 * η (fun i j => x.1 i (j.castAdd 3)) x.2
  have h := congrArg f (cvqcPrivate2_nativeUseBareInitialEquiv_reference v a)
  dsimp only [f] at h
  dsimp only [originalNodeJointLoadedBare,originalNodeBareWorkingColumn]
  exact h

/-- The complete original round-zero response on arbitrary jointly
loaded children and the original fresh encoder and use resources.
The same arbitrary native outer operator is applied to the actual
loaded 140-use input. -/
theorem originalNodeEncoderOuter_jointLoaded {n : ℕ}
    [Fintype (P.cvqcPrivate2_Ref node member)] [DecidableEq (P.cvqcPrivate2_Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Ref node member → ℂ) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) P.place
    let p := originalNodeUsePads node member tr K child
    let E := P.originalNodeLoadedInputBasis node member split tr
    let L := nativeUseLayerInitialEquiv v split tr (P.cvqcPrivate2_Ref node member)
    let kids (x : Qubits ambient) (i : Fin 14) (j : Fin 3) := P.decoderPacketReport x (node.childPacket member i j)
    let kidPhase (x : Qubits ambient) := ∏ i : Fin 14, ∏ j : Fin 3,
      sign ((child i j).z ⬝ᵥ (kids x i j + (child i j).x))
    let kidPull (x : Qubits ambient) (i : Fin 14) (j : Fin 3) := rawZIndex π (child i j) (kids x i j)
    let fresh (x : Qubits ambient) (i : Fin 14) :=
      nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 ((L (E x)).1 i).2
    let resources (x : Qubits ambient) := (kidPhase x * η (kidPull x) (L (E x)).2) * (∏ i, fresh x i)
    let initial : QState ambient := fun x => encodeRegister v 42 π (originalNodeOuterKeys K)
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis place x).1 () * resources x
    let clear (a : RegisterBasis v 42) :=
      encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun a (_ : Unit) => outerEncodedPlus a) a ()
    let ψ (a : Fin 14 → Fin 6 → Report v) (r : P.cvqcPrivate2_Ref node member) :=
      clear (fun j => let f : Fin 3 × Fin 14 := finProdFinEquiv.symm j; a f.2 (f.1.natAdd 3)) *
        η (fun i j => a i (j.castAdd 3)) r
    let bare (a : NativeUseLayerBareRegister v 0 (P.cvqcPrivate2_Ref node member)) :=
      let x := nativeUseBareInitialEquiv v (P.cvqcPrivate2_Ref node member) a
      ψ x.1 x.2
    let padded := nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ nativeUseLayerFutureTensor v split tr b 0 bare
    answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ (G *ᵥ initial) =
      P.originalNodeEncoderOuter node member split tr F G *ᵥ padded := by
  intro place p E L kids kidPhase kidPull fresh resources initial clear ψ bare padded
  let B := ambientPacketBasis place
  have hIndependent (x : Qubits ambient) : resources (B.symm (0,(B x).2)) = resources x := by
    let y := B.symm (0,(B x).2)
    have hOutside (w : Fin ambient) (hw : w ∉ Set.range place) : y w = x w := by
      let s : AmbientPacketReference place := (B x).2
      have hPair : B y = (0,s) := B.apply_symm_apply (0,s)
      have hs := congrArg Prod.snd hPair
      exact (ambientPacketBasis_unused place y ⟨w,hw⟩).symm.trans
        ((congrFun hs ⟨w,hw⟩).trans (ambientPacketBasis_unused place x ⟨w,hw⟩))
    have hK (i : Fin 14) (j : Fin 3) : kids y i j = kids x i j :=
      P.originalNodeEncoder_child_fixed node member y x hOutside i j
    have hS := P.originalNodeLoadedInputBasis_encoderSpectators node member split tr y x hOutside
    have hT (i : Fin 14) : fresh y i = fresh x i :=
      congrArg (nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10) (hS.1 i)
    have hR : (L (E y)).2 = (L (E x)).2 := hS.2
    have hPull : kidPull y = kidPull x := by
      funext i j
      simp only [kidPull,hK]
    change resources y = resources x
    simp only [resources,kidPhase,hK,hT,hR,hPull]
  let enc := runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K)
  let eψ (a : Qubits 42) (_ : Unit) := outerEncodedPlus a
  let encoded : QState ambient := fun x => encodeRegister v 42 π enc eψ (B x).1 () * resources x
  have hBare : nativeUseLayerFutureTensor v split tr b 0 bare =
      fun a => ψ (fun i => ((L a).1 i).1) (L a).2 * ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((L a).1 i).2 := by
    funext a
    have h := nativeUseLayerFutureTensor_initial v split tr b bare a
    dsimp only [bare] at h
    rwa [Equiv.apply_symm_apply] at h
  have hLoaded (x : Qubits ambient) : padded (E x) = encoded x := by
    let φ (d : cvqcPrivate2_Children v) (a : RegisterBasis v 42) (r : P.cvqcPrivate2_Ref node member) := clear a * η d r
    have h := P.originalNodeInitialWorkingPad_jointChildren node member split tr π K child b φ x
    dsimp only at h
    change (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
        (fun a => ψ (fun i => ((L a).1 i).1) (L a).2 *
          ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((L a).1 i).2)) (E x) =
      kidPhase x * applyRegisterPads π enc (φ (kidPull x)) (B x).1 (L (E x)).2 * ∏ i, fresh x i at h
    unfold padded
    rw [hBare,h]
    have hEncode : applyRegisterPads π enc (φ (kidPull x)) (B x).1 (L (E x)).2 =
        encodeRegister v 42 π enc eψ (B x).1 () * η (kidPull x) (L (E x)).2 := by
      rw [← applyRegisterPads_encodeRegister]
      simp only [registerPads_explicit,φ,clear,eψ,mul_assoc]
    rw [hEncode]
    unfold encoded resources
    ring
  have hEq : encoded ∘ E.symm = padded := by
    funext a
    have h := (hLoaded (E.symm a)).symm
    rw [E.apply_symm_apply] at h
    simpa only [Function.comp_apply] using h
  have hResponse := P.originalNodeEncoderOuter_loaded node member split tr F G π (originalNodeOuterKeys K) resources hIndependent
  dsimp only at hResponse
  change _ = P.originalNodeEncoderOuter node member split tr F G *ᵥ (encoded ∘ E.symm) at hResponse
  rwa [hEq] at hResponse

/-- The original encoder equality with the loaded input named on both sides. -/
theorem originalNodeEncoderOuter_namedJointLoaded {n : ℕ}
    [Fintype (P.cvqcPrivate2_Ref node member)] [DecidableEq (P.cvqcPrivate2_Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Ref node member → ℂ) :
    let p := originalNodeUsePads node member tr K child
    let initial := P.originalNodeJointCipherColumn node member split tr π K child b η
    let padded := nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseLayerFutureTensor v split tr b 0 (P.originalNodeJointLoadedBare node member η)
    answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ (G *ᵥ initial) =
    P.originalNodeEncoderOuter node member split tr F G *ᵥ padded := by
  dsimp only [originalNodeJointCipherColumn,originalNodeJointLoadedBare,originalNodeBareEncoderData]
  have H := P.originalNodeEncoderOuter_jointLoaded node member split tr π K child b F G η
  dsimp only at H
  exact H

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalPlacedLoadedResources


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 9800
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection GardenHose Distillation PauliBinary
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private noncomputable def cvqcPrivate3_loadedOriginalAuxWord (x : Qubits ambient) (i : Fin 14) :
    TargetCCZAuxPacket → Report v :=
  fun j => (P.fullNodeBankBasis node member x).1 (.inl (i,targetCCZLocalBank.symm (.inr j)))

private theorem cvqcPrivate3_loadedOriginalAuxWord_physical (x : Qubits ambient) (i : Fin 14) (j : TargetCCZAuxPacket) :
    P.cvqcPrivate3_loadedOriginalAuxWord node member x i j = P.auxPacketBasis node x (nodeUseAuxAddress i j) := by
  funext u
  unfold cvqcPrivate3_loadedOriginalAuxWord
  rw [P.fullNodeBankBasis_at]
  rcases j with ⟨h,s⟩ | (⟨g,r⟩ | ⟨g,s⟩) <;> rfl

private theorem cvqcPrivate3_originalUsePads_relative_loaded
    (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (i : Fin 14) (K : CCZNodeAuxPacket → Pad (Positions v)) (keys : RegisterKeys v 6) :
    targetCCZOriginalUsePads tr selected (Sum.elim keys (K ∘ nodeUseAuxAddress i)) =
      nodeUseOriginalPads tr selected i K keys := by
  apply Prod.ext
  · funext p
    rcases p with r | (g | ⟨g,j⟩) <;> rfl
  · rfl

private theorem cvqcPrivate3_loadedOriginalControlledWord (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tr : Fin 4 ≃ Bool × Fin 2) (selected : Fin 3 → Bool)
    (bank : TargetCCZAuxPacket → Report v) (g : Fin 3) :
    let E := targetCCZLoadedAuxEquiv v split tr selected
    let z := targetCCZLoadedAuxByGate v split tr (E bank).1
    controlledResourceReindex split tr (z.2 g).1 (z.2 g).2 =
      Sum.elim (fun e : GadgetMemberEndpoint 2 => bank (.gadget g ((selected g,e.1),e.2)))
        (fun j : Fin 2 => bank (.lower g j)) := by
  intro E z
  funext j
  rcases j with e | j
  · have h := targetCCZLoadedAuxEquiv_symm_gadget v split tr selected (E bank) g (selected g) e
    dsimp only at h
    rw [E.symm_apply_apply,if_pos rfl] at h
    exact h.symm
  · have h := targetCCZLoadedAuxEquiv_symm_lower v split tr selected (E bank) g j
    dsimp only at h
    rw [E.symm_apply_apply] at h
    exact h.symm

private noncomputable def cvqcPrivate3_controlledCipherFromReindexed {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool)
    (k : GadgetMemberEndpoint 2 ⊕ Fin 2 → Pad (Positions v))
    (u : GadgetMemberEndpoint 2 ⊕ Fin 2 → Report v) : ℂ :=
  wordGadgetMemberPad (nativeGadgetMemberBasis π (fun e => (k (.inl e)).x))
    (nativeGadgetMemberBasis π (fun e => (k (.inl e)).z)) (gadgetMemberPhysicalAmplitudes c false ∘ memberTerminalCnot 0 1)
    (nativeGadgetMemberBasis π (u ∘ Sum.inl)) *
    indexedCipherColumn π (k ∘ Sum.inr) (fun w => cnotLowerTrack ((bitsEquiv 2).symm w)) (u ∘ Sum.inr)

private theorem cvqcPrivate3_controlledCipherFromReindexed_columns {v : ℕ} (π : Equiv.Perm (Positions v)) (c : Bool)
    (k : GadgetMemberEndpoint 2 → Pad (Positions v)) (z : Fin 2 → Pad (Positions v))
    (u : GadgetMemberEndpoint 2 → Report v) (b : Fin 2 → Report v) :
    cvqcPrivate3_controlledCipherFromReindexed π c (Sum.elim k z) (Sum.elim u b) =
      indexedCipherColumn π k (decoratedRoutedMember c 0 1) u * ∏ j, cipherBasis v π (z j) false (b j) := by
  simp only [cvqcPrivate3_controlledCipherFromReindexed,Function.comp_def,Sum.elim_inl,Sum.elim_inr]
  rw [indexedCipherColumn_decoratedRoutedMember c 0 1 (by decide),indexed_lowerZeros]
  rfl

/-- The loaded selected controlled group is exactly the originally
decorated member on the actual native packet wires, together with its
two independently prepared original lower zero packets. -/
theorem originalNodeLoadedControlledResource_placed
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (order : Fin 14 → Fin 3 → Bool)
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i))
    (i : Fin 14) (g : Fin 3) (x : Qubits ambient) :
    let z := nativeUseLayerInitialEquiv v split tr _ (P.originalNodeLoadedInputBasis node member split tr x)
    let tail := (z.1 i).2
    let bank := targetCCZLoadedAuxByGate v split tr tail
    let p := originalNodeUsePads node member tr K child i
    nativeUseOriginalCipherResource v split tr π p (b i) (.controlled g) (bank.2 g) =
      P.placedDecoratedMember node π K i g (member node i g) (order i g) x *
        P.placedLowerZeroPackets node π K i g x := by
  intro z tail bank p
  let selected := member node i
  let a := P.cvqcPrivate3_loadedOriginalAuxWord node member x i
  let E := targetCCZLoadedAuxEquiv v split tr selected
  have hTail : tail = (E a).1 := P.originalNodeLoadedInputBasis_aux node member split tr x i
  let key := Sum.elim (originalNodeUseInput K child i) (K ∘ nodeUseAuxAddress i)
  have hp : targetCCZOriginalUsePads tr selected key = p :=
    cvqcPrivate3_originalUsePads_relative_loaded tr selected i K (originalNodeUseInput K child i)
  have hPads := targetCCZLoadedControlledResourceKeys split tr π selected key (b i) g
  dsimp only at hPads
  rw [hp] at hPads
  have hWords := cvqcPrivate3_loadedOriginalControlledWord split tr selected a g
  dsimp only at hWords
  have hBank : bank = targetCCZLoadedAuxByGate v split tr (E a).1 :=
    congrArg (targetCCZLoadedAuxByGate v split tr) hTail
  have hRoute : xor (selected g) (order i g) = useDecodedBit (b i).2.2 g := by
    have h := congrFun (hMember i) g
    change selected g = xor (useDecodedBit (b i).2.2 g) (order i g) at h
    rw [h]
    cases useDecodedBit (b i).2.2 g <;> cases order i g <;> rfl
  let k (e : GadgetMemberEndpoint 2) := K (CCZNodeAuxPacket.gadget i g ((selected g,e.1),e.2))
  let u (e : GadgetMemberEndpoint 2) := P.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((selected g,e.1),e.2))
  let k' (j : Fin 2) := K (CCZNodeAuxPacket.lower i g j)
  let u' (j : Fin 2) := P.auxPacketBasis node x (CCZNodeAuxPacket.lower i g j)
  have hSelected (e : GadgetMemberEndpoint 2) :
     a (.gadget g ((selected g,e.1),e.2)) = u e :=
    P.cvqcPrivate3_loadedOriginalAuxWord_physical node member x i _
  have hZero (j : Fin 2) : a (.lower g j) = u' j := P.cvqcPrivate3_loadedOriginalAuxWord_physical node member x i _
  let c := useDecodedBit (b i).2.2 g
  let q := nativeControlledReadKeys split tr (originalNativeUseAux p |>.2 g)
    (originalNativeUseKeys p) (![0,0,1] g) (![1,2,2] g)
  let out j := originalNativeUseKeys p (useControlledEndpoint g j)
  let words := controlledResourceReindex split tr (bank.2 g).1 (bank.2 g).2
  let pads := controlledResourceReindex split tr (packetData q.1 q.2 ∘ Subtype.val) out
  have hU : words = Sum.elim u u' := by
    unfold words
    rw [hBank,hWords]
    exact funext fun e => Sum.rec (fun t => hSelected t) (fun j => hZero j) e
  have hK : pads = Sum.elim k k' := hPads
  have hF : nativeUseOriginalCipherResource v split tr π p (b i) (.controlled g) (bank.2 g) =
      cvqcPrivate3_controlledCipherFromReindexed π c pads words :=
    controlledResourceCipher_selected_member split tr π q.1 q.2 out c (bank.2 g).1 (bank.2 g).2
  have hEnd : indexedCipherColumn π k (decoratedRoutedMember c 0 1) u * ∏ j, cipherBasis v π (k' j) false (u' j) =
      P.placedDecoratedMember node π K i g (member node i g) (order i g) x * P.placedLowerZeroPackets node π K i g x := by
    unfold placedDecoratedMember placedLowerZeroPackets
    exact congrArg (fun t => indexedCipherColumn π k (decoratedRoutedMember t 0 1) u *
      ∏ j, cipherBasis v π (k' j) false (u' j)) hRoute.symm
  exact hF.trans ((congrArg₂ (cvqcPrivate3_controlledCipherFromReindexed π c) hK hU).trans
    ((cvqcPrivate3_controlledCipherFromReindexed_columns π c k k' u u').trans hEnd))

/-- The originally supplied H group at the native entry chart is the
actual pair of independently authenticated original root columns. -/
theorem originalNodeLoadedHadamardResource_placed
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (i : Fin 14) (h : Fin 4) (x : Qubits ambient) :
    let z := nativeUseLayerInitialEquiv v split tr _ (P.originalNodeLoadedInputBasis node member split tr x)
    let tail := (z.1 i).2
    let bank := targetCCZLoadedAuxByGate v split tr tail
    let p := originalNodeUsePads node member tr K child i
    nativeUseOriginalCipherResource v split tr π p (b i) (.hadamard h) (bank.1 h) =
      encryptedHadamardResource v π (K (CCZNodeAuxPacket.useH i h 0)) (K (CCZNodeAuxPacket.useH i h 1))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 0))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 1)) := by
  intro z tail bank p
  let selected := member node i
  let a := P.cvqcPrivate3_loadedOriginalAuxWord node member x i
  let E := targetCCZLoadedAuxEquiv v split tr selected
  have hTail : tail = (E a).1 := P.originalNodeLoadedInputBasis_aux node member split tr x i
  have hBank : bank = targetCCZLoadedAuxByGate v split tr (E a).1 :=
    congrArg (targetCCZLoadedAuxByGate v split tr) hTail
  have hAt (s : Fin 2) : ![(bank.1 h).1,(bank.1 h).2] s = P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h s) := by
    have w := targetCCZLoadedAuxEquiv_symm_hadamard v split tr selected (E a) h s
    dsimp only at w
    rw [E.symm_apply_apply,← hBank] at w
    exact w.symm.trans (P.cvqcPrivate3_loadedOriginalAuxWord_physical node member x i (.hadamard h s))
  have hk0 : (originalNativeUseAux p).1 h = K (CCZNodeAuxPacket.useH i h 0) := by
    unfold p originalNodeUsePads nodeUseOriginalPads
    simp [originalNativeUseAux]
  have hk1 : originalNativeUseKeys p (useHadamardEndpoint h) = K (CCZNodeAuxPacket.useH i h 1) := by
    unfold p originalNodeUsePads nodeUseOriginalPads
    simp [originalNativeUseKeys,useHadamardEndpoint]
  rw [nativeUseOriginalCipherResource.eq_1]
  rw [hk0,hk1]
  exact congrArg₂ _ (hAt 0) (hAt 1)

private theorem cvqcPrivate3_originalCipherResourceTail_byGate
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) (tail : NativeUseResourceTail v split tr 0 10) :
    let bank := targetCCZLoadedAuxByGate v split tr tail
    let f := nativeUseOriginalCipherResource v split tr π p b
    nativeUseOriginalCipherResourceTail v split tr π p b 0 10 tail =
      (∏ h : Fin 4, f (.hadamard h) (bank.1 h)) * ∏ g : Fin 3, f (.controlled g) (bank.2 g) := by
  intro T f
  let h (j : Fin 4) := f (.hadamard j) (T.1 j)
  let c (j : Fin 3) := f (.controlled j) (T.2 j)
  rcases tail with ⟨h₀,u₀,h₁,c₀,h₂,u₁,c₁,u₂,c₂,h₃,u₃⟩
  have hu₀ : nativeUseOriginalCipherResource v split tr π p b (nativeUseLayerGroup 1) u₀ = 1 := rfl
  have hu₁ : nativeUseOriginalCipherResource v split tr π p b (nativeUseLayerGroup 5) u₁ = 1 := rfl
  have hu₂ : nativeUseOriginalCipherResource v split tr π p b (nativeUseLayerGroup 7) u₂ = 1 := rfl
  change _ = (∏ h' : Fin 4, h h') * ∏ g : Fin 3, c g
  simp only [nativeUseOriginalCipherResourceTail,Nat.reduceAdd,hu₀,hu₁,hu₂,Fin.prod_univ_four,
    Fin.prod_univ_three,one_mul,mul_one]
  change h 0 * (h 1 * (c 0 * (h 2 * (c 1 * (c 2 * h 3))))) = _
  ac_rfl

/-- The exact loaded original ten-cut resource bank is the product of
the actual four H pairs, the three disclosed decorated members and
their original lower zero packets. -/
theorem originalNodeLoadedResourceTail_placed
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (order : Fin 14 → Fin 3 → Bool)
    (hMember : ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i))
    (i : Fin 14) (x : Qubits ambient) :
    let z := nativeUseLayerInitialEquiv v split tr _ (P.originalNodeLoadedInputBasis node member split tr x)
    let p := originalNodeUsePads node member tr K child i
    nativeUseOriginalCipherResourceTail v split tr π p (b i) 0 10 (z.1 i).2 =
      (∏ h : Fin 4, encryptedHadamardResource v π (K (CCZNodeAuxPacket.useH i h 0)) (K (CCZNodeAuxPacket.useH i h 1))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 0))
        (P.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 1))) *
      ∏ g : Fin 3, P.placedDecoratedMember node π K i g (member node i g) (order i g) x *
        P.placedLowerZeroPackets node π K i g x := by
  intro z p
  exact (cvqcPrivate3_originalCipherResourceTail_byGate split tr π p (b i) (z.1 i).2).trans (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun h _ => P.originalNodeLoadedHadamardResource_placed node member split tr π K child b i h x)
    (Finset.prod_congr rfl fun g _ => P.originalNodeLoadedControlledResource_placed node member split tr π K child b order hMember i g x))

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalTreeSeed


set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 6000000

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (member : CCZPublicMembers depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (R : ∀ n, HonestPlacedNodeReplay (v := v) n member split tracks (PreparationTreeKind.reportPerm v P.π))

def auxNodeOriginalOrder (node : CCZTreeNode depth) (i : Fin 14) (g : Fin 3) : Bool :=
  P.auxOriginalOrder gates reports hDigits hSlots node (.inr (.inr (.inr (finProdFinEquiv (i,g)))))

/-- The entire original node-auxiliary portion of the selected roster
equals the fresh ingredients of the native bottom-up tree. -/
theorem selectedAuxRoster_treeFresh
    (hBasic : ∀ n, PostFourBasicPads n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits))
    (hCtrl : ∀ n, nativeControlledRootPadChart n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits))
    (hInactive : ∀ n i x, (R n).inactive i (P.placedInactiveAux n member i x) =
      ∏ g : Fin 3, P.placedDecoratedMember n (PreparationTreeKind.reportPerm v P.π)
        (fun a => P.originalPacketPad (.inr (n,a)) hDigits) i g (!(member n i g)) ((R n).order i g) x)
    (hOrder : ∀ n i g, (R n).order i g = P.auxNodeOriginalOrder gates reports hDigits hSlots n i g)
    (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestSelectedProduct F.originalWirePlacement isTreeAuxRoot F.preparedLeaf x =
      P.treeFreshAmplitude member split tracks (PreparationTreeKind.reportPerm v P.π) R (cczTreeNodeOrder depth) x := by
  intro F
  rw [P.selectedAuxRoster_product gates reports hDigits hSlots]
  let fresh (n : CCZTreeNode depth) := P.honestPlacedNodeFresh n member split tracks (PreparationTreeKind.reportPerm v P.π) (R n) x
  have hFresh (n : CCZTreeNode depth) :
      (∏ j : CCZPreparedAuxJob, forestColumn F.originalWirePlacement F.preparedLeaf
        (auxRoot (before := before) (after := after) n j) x) = fresh n := by
    have h1 := P.auxRootProduct_eq_postFour gates reports hDigits hSlots n x
    have h2 := P.preparedNodeFresh_all_original_jobs n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits) (hBasic n) (hCtrl n) (hInactive n) x
    simp only [hOrder] at h2
    exact h1.trans h2.symm
  simp only [hFresh]
  unfold treeFreshAmplitude
  have hEnum : (cczTreeNodeOrder depth).toFinset = Finset.univ := by
    ext n
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    exact cczTreeNodeOrder_mem n
  change (∏ n, fresh n) = ((cczTreeNodeOrder depth).map fresh).prod
  rw [← List.prod_toFinset fresh (cczTreeNodeOrder_nodup depth),hEnum]

private def cvqcPrivate4_cczLeafIndex (depth : ℕ) :
    Fin (14^depth) ↪ (Σ j : Fin (cczGlobalJobs depth before after).length,
      Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :=
  ⟨originalCCZRosterLeaf (before := before) (after := after),fun _ _ h =>
    Fin.ext (congrArg (fun a => a.2.val) h)⟩

private theorem cvqcPrivate4_mem_classical_filter_univ {J : Type*} [Fintype J] (p : J → Prop) (a : J) :
    a ∈ @Finset.filter _ p (fun b => Classical.propDecidable (p b)) Finset.univ ↔ p a :=
  (@Finset.mem_filter _ p (fun b => Classical.propDecidable (p b)) Finset.univ a).trans
    (by simp only [Finset.mem_univ,true_and])

private theorem cvqcPrivate4_cczLeafSet :
    @Finset.filter
        (PreparationRosterLeaf depth (cczGlobalJobs depth before after))
        (fun a => a.1 = cczGlobalLeafJob depth before after)
        (fun a => Classical.propDecidable (a.1 = cczGlobalLeafJob depth before after)) Finset.univ =
      Finset.univ.map (cvqcPrivate4_cczLeafIndex (before := before) (after := after) depth) := by
  ext a
  rw [cvqcPrivate4_mem_classical_filter_univ,Finset.mem_map]
  simp only [Finset.mem_univ,true_and]
  constructor
  · obtain ⟨j,l⟩ := a
    change j = cczGlobalLeafJob depth before after → _
    intro hj
    subst j
    let rootJob := cczGlobalLeafJob depth before after
    let hCount : 14^depth = ((cczGlobalJobs depth before after)[rootJob]).realCopies depth :=
      congrArg (fun k => k.realCopies depth) (cczGlobalLeafJob_kind depth before after).symm
    refine ⟨Fin.cast hCount.symm l,?_⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Fin.ext
    rfl
  · rintro ⟨l,rfl⟩
    rfl

private abbrev cvqcPrivate4_RosterColumns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ

/-- Separate the original CCZ input bank, each node's Four auxiliaries,
and the untouched target auxiliaries on their common original roster. -/
theorem selectedCCZInterval_partition
    (columns : cvqcPrivate4_RosterColumns v depth (cczGlobalJobs depth before after)) (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let kept (a : PreparationRosterLeaf depth (cczGlobalJobs depth before after)) :=
      FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length
    let width := (gatePreparationJobs (cczDistillationNodes depth) true).length
    forestSelectedProduct F.originalWirePlacement
      (fun a => FourRosterReplay.isPreparedLeaf a ∧ before.length ≤ a.1.val ∧ a.1.val < before.length+width) columns x =
      forestSelectedProduct F.originalWirePlacement (fun a => a.1 = cczGlobalLeafJob depth before after) columns x *
      forestSelectedProduct F.originalWirePlacement isTreeAuxRoot columns x *
      forestSelectedProduct F.originalWirePlacement kept columns x := by
  intro F kept width
  let all (a : Σ j : Fin (cczGlobalJobs depth before after).length,
        Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :=
    FourRosterReplay.isPreparedLeaf a ∧ before.length ≤ a.1.val ∧ a.1.val < before.length+width
  let magic (a : Σ j : Fin (cczGlobalJobs depth before after).length,
        Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) := a.1 = cczGlobalLeafJob depth before after
  let treeAux := isTreeAuxRoot (before := before) (after := after) (depth := depth)
  let M := @Finset.filter _ magic (fun a => Classical.propDecidable (magic a)) Finset.univ
  let A := @Finset.filter _ treeAux (fun a => Classical.propDecidable (treeAux a)) Finset.univ
  let K := @Finset.filter _ kept (fun a => Classical.propDecidable (kept a)) Finset.univ
  have hLen (n : ℕ) : (List.replicate n cczDistillationNodeJobs).flatten.length = n*271 := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,
        CCZPreparedAuxPacket.cczDistillationNodeJobs_length,Nat.add_comm]
  have hWidth : width = cczEvaluationJobs.length+271*cczDistillationNodes depth := by
    dsimp only [width,gatePreparationJobs,if_true,List.length_append]
    rw [List.length_append,hLen,Nat.mul_comm]
  have hParts : @Finset.filter _ all (fun a => Classical.propDecidable (all a)) Finset.univ = M ∪ A ∪ K := by
    ext a
    simp only [M,A,K,treeAux,cvqcPrivate4_mem_classical_filter_univ,Finset.mem_union]
    unfold all magic kept isTreeAuxRoot
    rw [hWidth]
    have hBound : 0 < cczEvaluationJobs.length := by decide
    have hIndex : a.1 = cczGlobalLeafJob depth before after ↔ a.1.val = before.length :=
      ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
    constructor
    · rintro ⟨hS,hL,hR⟩
      by_cases hZero : a.1.val = before.length
      · exact Or.inl (Or.inl (hIndex.mpr hZero))
      · by_cases hLow : a.1.val < before.length+cczEvaluationJobs.length
        · exact Or.inr ⟨hS,by omega,hLow⟩
        · exact Or.inl (Or.inr ⟨hS,by omega,by omega⟩)
    · rintro ((hMagic | hAux) | hKept)
      · have hTrue : FourRosterReplay.isPreparedLeaf a := Or.inl (by
          exact (congrArg (cczGlobalJobs depth before after).get hMagic).trans
              (cczGlobalLeafJob_kind depth before after))
        have hZero := hIndex.mp hMagic
        exact ⟨hTrue,by omega,by omega⟩
      · exact ⟨hAux.1,by omega,by have := hAux.2.2; omega⟩
      · exact ⟨hKept.1,by omega,by omega⟩
  have hMA : Disjoint M A := by
    apply Finset.disjoint_left.mpr
    intro a hm ha
    have hLow := ((cvqcPrivate4_mem_classical_filter_univ treeAux a).mp ha).2.1
    have hZero : a.1.val = before.length := congrArg Fin.val ((cvqcPrivate4_mem_classical_filter_univ magic a).mp hm)
    have hSize : 0 < cczEvaluationJobs.length := by decide
    omega
  have hMK : Disjoint (M ∪ A) K := by
    apply Finset.disjoint_left.mpr
    intro a ha hk
    have hKeep := (cvqcPrivate4_mem_classical_filter_univ kept a).mp hk
    have hNear := hKeep.2
    change before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length at hNear
    rcases Finset.mem_union.mp ha with hm | ha
    · have hZero : a.1.val = before.length := congrArg Fin.val ((cvqcPrivate4_mem_classical_filter_univ magic a).mp hm)
      omega
    · have hLow := ((cvqcPrivate4_mem_classical_filter_univ treeAux a).mp ha).2.1
      omega
  let col := fun a => forestColumn F.originalWirePlacement columns a x
  change (∏ a ∈ @Finset.filter _ all (fun a => Classical.propDecidable (all a)) Finset.univ, col a) = _
  rw [hParts,Finset.prod_union hMK,Finset.prod_union hMA]
  unfold forestSelectedProduct
  rfl

/-- All original CCZ leaf columns in a block, read in physical
three-packet coordinates, with arbitrary complex amplitudes. -/
theorem selectedCCZLeafRoster_packetProduct
    (columns : cvqcPrivate4_RosterColumns v depth (cczGlobalJobs depth before after)) (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    forestSelectedProduct F.originalWirePlacement (fun a => a.1 = cczGlobalLeafJob depth before after) columns x =
      ∏ leaf : Fin (14^depth),
        originalCCZLeafPacketColumn columns leaf (fun r => P.decoderPacketReport x (.inl (leaf,r))) := by
  intro F
  unfold forestSelectedProduct
  rw [cvqcPrivate4_cczLeafSet (before := before) (after := after) (depth := depth),Finset.prod_map]
  apply Finset.prod_congr rfl
  intro leaf _
  exact P.originalCCZLeafPacketColumn_placed gates reports hDigits hSlots columns leaf x

/-- The root's full original prepared block splits into its exact
analytic tree seed and the still-unopened future target resources. -/
theorem selectedCCZInterval_treeSeed
    (hBasic : ∀ n, PostFourBasicPads n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits))
    (hCtrl : ∀ n, nativeControlledRootPadChart n member split tracks (PreparationTreeKind.reportPerm v P.π)
      (R n) (fun a => P.originalPacketPad (.inr (n,a)) hDigits))
    (hInactive : ∀ n i x, (R n).inactive i (P.placedInactiveAux n member i x) =
      ∏ g : Fin 3, P.placedDecoratedMember n (PreparationTreeKind.reportPerm v P.π)
        (fun a => P.originalPacketPad (.inr (n,a)) hDigits) i g (!(member n i g)) ((R n).order i g) x)
    (hOrder : ∀ n i g, (R n).order i g = P.auxNodeOriginalOrder gates reports hDigits hSlots n i g)
    (x : Qubits ambient) :
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let kept (a : Σ j : Fin (cczGlobalJobs depth before after).length,
        Fin ((cczGlobalJobs depth before after)[j].realCopies depth)) :=
      FourRosterReplay.isPreparedLeaf a ∧ before.length < a.1.val ∧ a.1.val < before.length+cczEvaluationJobs.length
    let width := (gatePreparationJobs (cczDistillationNodes depth) true).length
    forestSelectedProduct F.originalWirePlacement
      (fun a => FourRosterReplay.isPreparedLeaf a ∧ before.length ≤ a.1.val ∧ a.1.val < before.length+width) F.preparedLeaf x =
      P.physicalRootSeed member split tracks (PreparationTreeKind.reportPerm v P.π) R
        (fun l r => P.originalPacketPad (.inl (l,r)) hDigits) x *
      forestSelectedProduct F.originalWirePlacement kept F.preparedLeaf x := by
  intro F kept width
  have hPartition := P.selectedCCZInterval_partition gates reports hDigits hSlots F.preparedLeaf x
  dsimp only at hPartition
  have hMagic : forestSelectedProduct F.originalWirePlacement
      (fun a => a.1 = cczGlobalLeafJob depth before after) F.preparedLeaf x = P.treeLiveAmplitude member split tracks (PreparationTreeKind.reportPerm v P.π) R
      (fun l r => P.originalPacketPad (.inl (l,r)) hDigits) [] x := by
    unfold forestSelectedProduct
    rw [cvqcPrivate4_cczLeafSet (before := before) (after := after) (depth := depth),Finset.prod_map]
    exact P.preparedForest_cczLeafBank gates reports hDigits hSlots member split tracks R x
  have hAux : forestSelectedProduct F.originalWirePlacement isTreeAuxRoot F.preparedLeaf x = P.treeFreshAmplitude member split tracks (PreparationTreeKind.reportPerm v P.π) R
      (cczTreeNodeOrder depth) x := P.selectedAuxRoster_treeFresh gates reports hDigits hSlots member split tracks R
        hBasic hCtrl hInactive hOrder x
  rw [hPartition,hMagic,hAux]
  rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


