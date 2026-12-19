-- Prove2me | Definitions.hex_13.hex_52.Def_CVQC_TargetCircuit_38c1ce795f
-- name    : CVQC_TargetCircuit_38c1ce795f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T08:30:06.965694+00:00
-- url     : https://prove2.me/theorems/1352836c-a377-5225-8cf3-6b93d6a3f454
-- title:
--   Original Forest Read Fold Low
-- statement:
--   - **Original Forest Read Fold Low.** The genuine low pad read at a literal reply and Pauli history is the sum of the actual recursive successor reads with their original strict decoded order guards.
--   - **Original Forest Read Fold.** On an actual admitted original prefix, the complete suffix is the sum of the stopped first-high read and the exact guarded continuation over visible and strict hidden successor histories.
--   - **Original Forest Read Telescope.** A genuine stopped read carries exactly the first-high mass at the specified visible and strict clear prefix.
--   - **Original Forest High Order.** The high cell of the actual original prefix for one choice of the private current order. If the prefix is absent, its read is zero.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeOriginalForestReadFoldLow](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestReadFoldLow.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestReadFold](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestReadFold.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestReadTelescope](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestReadTelescope.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestHighOrder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestHighOrder.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestCommonHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCommonHigh.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestCommonStages](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCommonStages.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestReadFamilyTelescope](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestReadFamilyTelescope.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestCommonTelescope](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCommonTelescope.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestControlAlignment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestControlAlignment.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestCommonCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCommonCentered.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestStoppedTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestStoppedTransport.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStopped](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStopped.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestCoupledCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCoupledCentered.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestReadFoldLow.lean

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

import Definitions.hex_10.hex_73.Def_CVQC_TargetCircuit_2064dd24f1
import Definitions.hex_01.hex_92.Def_CVQC_CCZ_e0dacab20d
import Definitions.hex_46.hex_87.Def_CVQC_CCZ_caf86bb626
import Definitions.hex_ac.hex_0e.Def_CVQC_TargetCircuit_740e3ff6f5


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadFoldLow


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

universe u

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate1_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate1_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate1_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate1_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate1_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate1_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate1_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate1_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate1_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate1_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate1_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate1_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} (P : Prover)
variable (R : NativeCCZRun (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) (Pprep lam C).n)

private abbrev cvqcPrivate1_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate1_Family (m : cvqcPrivate1_Roots R → CCZPublicMembers (cvqcPrivate1_D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (cvqcPrivate1_start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
private abbrev cvqcPrivate1_Visible := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate1_V lam C) P (cvqcPrivate1_start beforeCCZ lam C))
private abbrev cvqcPrivate1_Leaf := cvqcPrivate1_Roots R → Fin (14^cvqcPrivate1_D lam C) → Bool
private abbrev cvqcPrivate1_Clear := cvqcPrivate1_Roots R → MagicSource (cvqcPrivate1_D lam C) → RegisterBasis (cvqcPrivate1_V lam C) 3 → ℂ
private abbrev cvqcPrivate1_rank (j : cvqcPrivate1_Roots R) (node : CCZTreeNode (cvqcPrivate1_D lam C)) := (R.literalForestNodeEquiv (j,node)).val

variable (place : PreparedRosterAddress (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate1_Slots lam C)

variable {P R place orders slots}

private abbrev cvqcPrivate1_Actual (member : cvqcPrivate1_Roots R → CCZPublicMembers (cvqcPrivate1_D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks)
    (prior := prior) (bank := bank) (retained := retained) (offset := offset) R place orders slots member k
private abbrev cvqcPrivate1_Runtime := OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C)

variable (spec : cvqcPrivate1_Runtime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : cvqcPrivate1_Roots R → CCZPublicMembers (cvqcPrivate1_D lam C)) (j : cvqcPrivate1_Roots R) (node : CCZTreeNode (cvqcPrivate1_D lam C))
variable (A : cvqcPrivate1_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
  member (cvqcPrivate1_rank R j node))
variable (a : Path P (cvqcPrivate1_start beforeCCZ lam C+(cvqcPrivate1_rank R j node)*cvqcPrivate1_Rounds) cvqcPrivate1_Rounds) (m : cvqcPrivate1_Pick)

private abbrev cvqcPrivate1_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate1_Order := Fin 14 → Fin 3 → Bool

private abbrev cvqcPrivate1_makeCell (κ : ℕ) (a : Path P (cvqcPrivate1_start beforeCCZ lam C+κ*cvqcPrivate1_Rounds) cvqcPrivate1_Rounds)
    (m : cvqcPrivate1_Pick) (q : cvqcPrivate1_Mask (cvqcPrivate1_V lam C)) (s : cvqcPrivate1_Syn (cvqcPrivate1_V lam C) × cvqcPrivate1_Syn (cvqcPrivate1_V lam C)) (d : OriginalDecoderPauliTape (cvqcPrivate1_V lam C))
    (i : cvqcPrivate1_Inactive (cvqcPrivate1_V lam C)) (l : SyndromeRetiredBank (cvqcPrivate1_V lam C)) (b : cvqcPrivate1_Alt (cvqcPrivate1_V lam C)) :
    OriginalCCZVisibleCell (cvqcPrivate1_V lam C) P (cvqcPrivate1_start beforeCCZ lam C) κ :=
  (a,m,q,s,d,i,l,b)

def originalForestPrivateOrder (k : ℕ) : cvqcPrivate1_Order :=
  if hk : k < R.nodes then
    let (j,node) := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    fun i g => R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false
  else fun _ _ => false

theorem originalForestPrivateOrder_at (j : cvqcPrivate1_Roots R) (node : CCZTreeNode (cvqcPrivate1_D lam C)) :
    originalForestPrivateOrder (R := R) (cvqcPrivate1_rank R j node) =
      fun i g => R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false := by
  let e := R.literalForestNodeEquiv (j,node)
  have he : R.literalForestNodeEquiv.symm ⟨e.val,e.isLt⟩ = (j,node) :=
    R.literalForestNodeEquiv.symm_apply_apply (j,node)
  unfold originalForestPrivateOrder
  rw [dif_pos e.isLt]
  exact congrArg (fun (x : cvqcPrivate1_Roots R × CCZTreeNode (cvqcPrivate1_D lam C)) =>
    fun i g => R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt x.1).before x.2) i g) false) he

/-- The genuine low pad read at a literal reply and Pauli history is the
sum of the actual recursive successor reads with their original
strict decoded order guards. -/
theorem originalForestActualRead_low_sum
    (leaf : cvqcPrivate1_Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (cvqcPrivate1_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate1_V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) [Fintype H] (base : H → cvqcPrivate1_Clear R) (fallback : RegisterBasis (cvqcPrivate1_V lam C) 3 → ℂ)
    (p : cvqcPrivate1_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P (cvqcPrivate1_rank R j node))
    (hold : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (cvqcPrivate1_start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H (cvqcPrivate1_rank R j node) p)
    (q : cvqcPrivate1_Mask (cvqcPrivate1_V lam C)) (s : cvqcPrivate1_Syn (cvqcPrivate1_V lam C) × cvqcPrivate1_Syn (cvqcPrivate1_V lam C)) (d : OriginalDecoderPauliTape (cvqcPrivate1_V lam C))
    (i : cvqcPrivate1_Inactive (cvqcPrivate1_V lam C)) (l : SyndromeRetiredBank (cvqcPrivate1_V lam C)) (b : cvqcPrivate1_Alt (cvqcPrivate1_V lam C))
    (hLow : originalCCZNodeLow (cvqcPrivate1_V lam C) split q s d (R.originalCCZNodeBadIndex leaf j node)) :
    let k := cvqcPrivate1_rank R j node
    let st := cvqcPrivate1_start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let v := cvqcPrivate1_V lam C
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    let x := cvqcPrivate1_makeCell (beforeCCZ := beforeCCZ) k a m q s d i l b
    let chosen := currentMember R state.member j node m
    let Q := (R.rootAt j).layout
    let F := NativeCCZRun.originalCCZForestVisibleFieldsAt split tracks st g r cap k (j,node) state x
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let record (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tail := originalPlacedTailReports v cap F
    let current := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p hold
    let bad := R.originalCCZNodeBadIndex leaf j node
    let K := Q.originalNodeFrontierAmbientOperator node (chosen j) split tracks record tail
      (Q.originalCCZNodeRetainedOperator node (chosen j) split tracks cap F q s d state.operator bad) i l b
    let retired := R.originalCCZForestRetiredUpdate chosen j node Q split tracks state.retired (record,tail,i,l)
    ∀ A : cvqcPrivate1_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member k,
    originalForestActualPrefix spec splitState leaf initial k p = some A →
    NativeCCZRun.originalCCZForestVisibleWidth v F cap →
    (∑ y : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,x),
      (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback (originalForestPrivateOrder (R := R))
        k p x hold y) : ℂ) • originalForestActualRead spec leaf splitState initial fresh blank H base fallback (k+1) (p,x) y) =
    ∑ h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad,
      let weight := originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d (fun i => current j (node.childSource i))
        (fun labels => ∀ i, m i = orderedNativeUseMembers (useDecodedBit (labels.1 i).2.2) (originalForestPrivateOrder (R := R) k i)) h
      let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d (fun i => current j (node.childSource i)) fallback h
      let nextClear := Function.update current j (Function.update (current j) (.inr node) parent)
      (weight : ℂ) • originalForestActualReadOn (k+1) chosen
        (OriginalForestActualFamily.next? spec state.member j node A a m) K nextClear fresh retired blank := by
  intro k st g r cap v state x chosen Q F raw record tail current bad K retired A hA hWidth
  let e := R.originalCCZForestHiddenSnocAt split tracks st g r cap leaf splitState R.π H j node p x
  let Z := OriginalCCZNodeRefinement split tracks R.π cap F raw bad
  let Hp := NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H k p
  letI : Fintype Z := inferInstanceAs (Fintype (OriginalCCZNodeRefinement split tracks R.π cap F raw bad))
  let f (z : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,x)) :=
    (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback (originalForestPrivateOrder (R := R))
        k p x hold z) : ℂ) • originalForestActualRead spec leaf splitState initial fresh blank H base fallback (k+1) (p,x) z
  have hReindex : (∑ z, f z) = ∑ u : Hp × Z, f (e.symm u) :=
    Fintype.sum_equiv e f (fun u => f (e.symm u)) (fun z => congrArg f (e.symm_apply_apply z).symm)
  change (∑ z, f z) = _
  rw [hReindex,Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  let keep (b : cvqcPrivate1_Labels) := ∀ i, m i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (originalForestPrivateOrder (R := R) k i)
  have hKernel (hh : Hp) := R.originalCCZForestHiddenGuardedKernel_at split tracks st g r cap leaf splitState H base fallback
    (originalForestPrivateOrder (R := R)) j node p x hold (e.symm (hh,z)) keep (fun _ => Iff.rfl)
  have hE (hh : Hp) : e (e.symm (hh,z)) = (hh,z) := e.apply_symm_apply _
  let gated (u : Hp × Z) := if u.1 = hold ∧ NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧
      originalCCZNodeLow v split q s d bad then originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d
        (fun i => current j (node.childSource i)) keep u.2 else 0
  have hWeight (hh : Hp) : R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
      (originalForestPrivateOrder (R := R)) k p x hold (e.symm (hh,z)) =
      if hh = hold then originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d
        (fun i => current j (node.childSource i)) keep z else 0 := by
    have hKernel := hKernel hh
    dsimp only at hKernel
    change _ = gated (e (e.symm (hh,z))) at hKernel
    refine hKernel.trans ((congrArg gated (hE hh)).trans ?_)
    change (if hh = hold ∧ NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split q s d bad
      then _ else 0) = (if hh = hold then _ else 0)
    by_cases he : hh = hold
    · rw [if_pos ⟨he,hWidth,hLow⟩,if_pos he]
    · rw [if_neg (fun hs => he hs.1),if_neg he]
  rw [Finset.sum_eq_single_of_mem hold (Finset.mem_univ _) (fun hh _ hn => by
    simp only [f,hWeight,if_neg hn,Complex.ofReal_zero,zero_smul])]
  have hData := R.originalCCZForestHiddenSnocAt_data split tracks st g r cap leaf splitState H base fallback j node
    p x (e.symm (hold,z)) keep
  have hClear : R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback (k+1) (p,x)
      (e.symm (hold,z)) =
    Function.update current j (Function.update (current j) (.inr node)
      (originalCCZNodeRefinementParent split tracks R.π cap F raw q s d (fun i => current j (node.childSource i)) fallback z)) := by
    dsimp only at hData
    have hh := hData.2.2.1
    let update (u : Hp × Z) :=
      let old := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p u.1
      Function.update old j (Function.update (old j) (.inr node)
        (originalCCZNodeRefinementParent split tracks R.π cap F raw q s d
          (fun i => old j (node.childSource i)) fallback u.2))
    change _ = update (e (e.symm (hold,z))) at hh
    exact hh.trans (congrArg update (hE hold))
  have hRead := originalForestActualRead_succ_at spec leaf splitState initial fresh blank H base fallback j node p x
    (e.symm (hold,z)) A hA
  simp only [f,hWeight]
  rw [hRead,hClear]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadFold


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

universe u

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate2_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate2_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate2_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate2_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate2_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate2_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate2_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate2_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate2_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate2_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate2_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate2_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} (P : Prover)
variable (R : NativeCCZRun (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) (Pprep lam C).n)

private abbrev cvqcPrivate2_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate2_Family (m : cvqcPrivate2_Roots R → CCZPublicMembers (cvqcPrivate2_D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (cvqcPrivate2_start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
private abbrev cvqcPrivate2_Visible := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate2_V lam C) P (cvqcPrivate2_start beforeCCZ lam C))
private abbrev cvqcPrivate2_Leaf := cvqcPrivate2_Roots R → Fin (14^cvqcPrivate2_D lam C) → Bool
private abbrev cvqcPrivate2_Clear := cvqcPrivate2_Roots R → MagicSource (cvqcPrivate2_D lam C) → RegisterBasis (cvqcPrivate2_V lam C) 3 → ℂ
private abbrev cvqcPrivate2_rank (j : cvqcPrivate2_Roots R) (node : CCZTreeNode (cvqcPrivate2_D lam C)) := (R.literalForestNodeEquiv (j,node)).val

variable (place : PreparedRosterAddress (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate2_Slots lam C)

variable {P R place orders slots}

private abbrev cvqcPrivate2_Actual (member : cvqcPrivate2_Roots R → CCZPublicMembers (cvqcPrivate2_D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks)
    (prior := prior) (bank := bank) (retained := retained) (offset := offset) R place orders slots member k
private abbrev cvqcPrivate2_Runtime := OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C)

variable (spec : cvqcPrivate2_Runtime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : cvqcPrivate2_Roots R → CCZPublicMembers (cvqcPrivate2_D lam C)) (j : cvqcPrivate2_Roots R) (node : CCZTreeNode (cvqcPrivate2_D lam C))
variable (A : cvqcPrivate2_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
  member (cvqcPrivate2_rank R j node))
variable (a : Path P (cvqcPrivate2_start beforeCCZ lam C+(cvqcPrivate2_rank R j node)*cvqcPrivate2_Rounds) cvqcPrivate2_Rounds) (m : cvqcPrivate2_Pick)

private abbrev cvqcPrivate2_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate2_Order := Fin 14 → Fin 3 → Bool

private theorem cvqcPrivate2_sum_add_of_cells {A Y : Type*} [Fintype A] [AddCommMonoid Y]
    {f g h : A → Y} (cell : ∀ a, f a = g a + h a) :
    (∑ a, f a) = (∑ a, g a) + ∑ a, h a :=
  (Finset.sum_congr rfl fun a _ => cell a).trans Finset.sum_add_distrib

private theorem cvqcPrivate2_sum_smul_three_comm {A B C D Y : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [AddCommMonoid Y] [Module ℂ Y] (weight : A → ℂ) (f : A → B → C → D → Y) :
    (∑ a, weight a • ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ c, ∑ d, ∑ a, weight a • f a b c d := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]

private abbrev cvqcPrivate2_makeCell (κ : ℕ) (a : Path P (cvqcPrivate2_start beforeCCZ lam C+κ*cvqcPrivate2_Rounds) cvqcPrivate2_Rounds)
    (m : cvqcPrivate2_Pick) (q : cvqcPrivate2_Mask (cvqcPrivate2_V lam C)) (s : cvqcPrivate2_Syn (cvqcPrivate2_V lam C) × cvqcPrivate2_Syn (cvqcPrivate2_V lam C)) (d : OriginalDecoderPauliTape (cvqcPrivate2_V lam C))
    (i : cvqcPrivate2_Inactive (cvqcPrivate2_V lam C)) (l : SyndromeRetiredBank (cvqcPrivate2_V lam C)) (b : cvqcPrivate2_Alt (cvqcPrivate2_V lam C)) :
    OriginalCCZVisibleCell (cvqcPrivate2_V lam C) P (cvqcPrivate2_start beforeCCZ lam C) κ :=
  (a,m,q,s,d,i,l,b)

private theorem cvqcPrivate2_visibleCell_sum {v st k : ℕ} {Y : Type*} [AddCommMonoid Y]
    (f : OriginalCCZVisibleCell v P st k → Y) :
    (∑ x, f x) = ∑ (a : Path P (st+k*cvqcPrivate2_Rounds) cvqcPrivate2_Rounds), ∑ (m : cvqcPrivate2_Pick), ∑ (q : cvqcPrivate2_Mask v),
      ∑ (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v), ∑ (d : OriginalDecoderPauliTape v), ∑ (i : cvqcPrivate2_Inactive v),
      ∑ (l : SyndromeRetiredBank v), ∑ (b : cvqcPrivate2_Alt v), f (a,m,q,s,d,i,l,b) := by
  refine (Fintype.sum_prod_type f).trans (Finset.sum_congr rfl fun a _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,u))).trans (Finset.sum_congr rfl fun m _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,m,u))).trans (Finset.sum_congr rfl fun q _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,m,q,u))).trans (Finset.sum_congr rfl fun s _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,m,q,s,u))).trans (Finset.sum_congr rfl fun d _ => ?_)
  refine (Fintype.sum_prod_type (fun u => f (a,m,q,s,d,u))).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact Fintype.sum_prod_type (fun u => f (a,m,q,s,d,i,u))

private theorem cvqcPrivate2_sum_visible_split {v st k : ℕ} {Y : Type*} [AddCommMonoid Y]
    (native high : Path P (st+k*cvqcPrivate2_Rounds) cvqcPrivate2_Rounds → cvqcPrivate2_Pick → Y)
    (continuation : OriginalCCZVisibleCell v P st k → Y)
    (step : ∀ a m, native a m = high a m +
      ∑ q : cvqcPrivate2_Mask v, ∑ s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v, ∑ d : OriginalDecoderPauliTape v, ∑ i : cvqcPrivate2_Inactive v,
        ∑ l : SyndromeRetiredBank v, ∑ b : cvqcPrivate2_Alt v, continuation (a,m,q,s,d,i,l,b)) :
    (∑ a, ∑ m, native a m) = (∑ a, ∑ m, high a m) + ∑ x, continuation x := by
  refine Eq.trans (cvqcPrivate2_sum_add_of_cells fun a => cvqcPrivate2_sum_add_of_cells (step a)) ?_
  exact congrArg ((∑ a, ∑ m, high a m) + ·) (cvqcPrivate2_visibleCell_sum continuation).symm

/-- On an actual admitted original prefix, the complete suffix is the
sum of the stopped first-high read and the exact guarded continuation
over visible and strict hidden successor histories. -/
theorem originalForestActualRead_named_step
    (leaf : cvqcPrivate2_Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (cvqcPrivate2_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (hStart : splitState.prior.length = cvqcPrivate2_start beforeCCZ lam C)
    (hClock : cvqcPrivate2_start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate2_V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) [Fintype H] (base : H → cvqcPrivate2_Clear R) (fallback : RegisterBasis (cvqcPrivate2_V lam C) 3 → ℂ)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h)) (hFallback : nativePlainMass fallback = 1)
    (hFresh : ∀ i : cvqcPrivate2_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hBlank : ∀ i : cvqcPrivate2_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (p : cvqcPrivate2_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P (cvqcPrivate2_rank R j node))
    (h : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (cvqcPrivate2_start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H (cvqcPrivate2_rank R j node) p) :
    let k := cvqcPrivate2_rank R j node
    let st := cvqcPrivate2_start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let v := cvqcPrivate2_V lam C
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
    (∀ i : cvqcPrivate2_Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i) (R.originalCCZTreePrefix k i) (state.retired i)) →
    ∀ A : cvqcPrivate2_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) state.member k,
    originalForestActualPrefix spec splitState leaf initial k p = some A →
    originalForestActualRead spec leaf splitState initial fresh blank H base fallback k p h =
      OriginalForestActualFamily.highRead spec state.member j node A (R.rootAt j).layout state.prior
        state.operator clear fresh state.retired blank leaf +
      ∑ a : OriginalCCZVisibleCell v P st k,
        ∑ z : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,a),
          (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
            (originalForestPrivateOrder (R := R)) k p a h z) : ℂ) •
          originalForestActualRead spec leaf splitState initial fresh blank H base fallback (k+1) (p,a) z := by
  intro k st g r cap v state clear hRet A hA
  have hk : k < R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  have hLen : state.prior.length = st+k*cvqcPrivate2_Rounds := R.originalCCZForestVisibleState_prior_length split tracks st g r cap
    leaf splitState hStart k hk.le p
  have hClear := R.originalCCZForestHiddenClear_invariant split tracks st g r cap leaf splitState H base hBase fallback hFallback k hk.le p h
  have hNode := OriginalForestActualFamily.nodeRead_step spec state.member j node A hClock (R.rootAt j).layout rfl
    state.prior hLen state.operator clear fresh state.retired blank hFresh hRet hBlank leaf hClear fallback hFallback
  conv_lhs =>
    unfold originalForestActualRead
    rw [hA]
  dsimp only at hNode
  refine hNode.trans ?_
  let continuation (a : OriginalCCZVisibleCell v P st k) :=
    ∑ z : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,a),
      (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
        (originalForestPrivateOrder (R := R)) k p a h z) : ℂ) •
        originalForestActualRead spec leaf splitState initial fresh blank H base fallback (k+1) (p,a) z
  let Q := (R.rootAt j).layout
  let bad := R.originalCCZNodeBadIndex leaf j node
  let high (a : Path P (st+k*cvqcPrivate2_Rounds) cvqcPrivate2_Rounds) (m : cvqcPrivate2_Pick) :=
    ∑ q : cvqcPrivate2_Mask v, ∑ s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v, ∑ d : OriginalDecoderPauliTape v,
      OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
        state.retired blank leaf a m q s d
  refine cvqcPrivate2_sum_visible_split _ high continuation fun a m => ?_
  dsimp only [high]
  let cell (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v) (d : OriginalDecoderPauliTape v)
      (i : cvqcPrivate2_Inactive v) (l : SyndromeRetiredBank v) (b : cvqcPrivate2_Alt v) :=
    cvqcPrivate2_makeCell (beforeCCZ := beforeCCZ) k a m q s d i l b
  let chosen := currentMember R state.member j node m
  let F := NativePacketPathFields.adaptive P (Q.originalCCZSelectedNodeNext node (chosen j) split tracks (st+k*cvqcPrivate2_Rounds) g r cap)
    (st+k*cvqcPrivate2_Rounds) cvqcPrivate2_Rounds a state.prior
  have hZero (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v) (d : OriginalDecoderPauliTape v)
      (i : cvqcPrivate2_Inactive v) (l : SyndromeRetiredBank v) (b : cvqcPrivate2_Alt v)
      (hn : ¬(NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split q s d bad)) :
      continuation (cell q s d i l b) = 0 := by
    let x := cell q s d i l b
    let keep (b : cvqcPrivate2_Labels) := ∀ i, m i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (originalForestPrivateOrder (R := R) k i)
    have hz (z : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H (k+1) (p,x)) :
        R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
          (originalForestPrivateOrder (R := R)) k p x h z = 0 := by
      have hh := R.originalCCZForestHiddenGuardedKernel_at split tracks st g r cap leaf splitState H base fallback
        (originalForestPrivateOrder (R := R)) j node p x h z keep (fun _ => Iff.rfl)
      dsimp only at hh
      refine hh.trans (if_neg ?_)
      intro hz
      exact hn ⟨hz.2.1,hz.2.2⟩
    unfold continuation
    refine Finset.sum_eq_zero fun z _ => ?_
    change (↑(R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
      (originalForestPrivateOrder (R := R)) k p x h z) : ℂ) • _ = 0
    rw [hz z,Complex.ofReal_zero,zero_smul]
  by_cases hw : NativeCCZRun.originalCCZForestVisibleWidth v F cap
  · refine (if_pos hw).trans (cvqcPrivate2_sum_add_of_cells fun q => cvqcPrivate2_sum_add_of_cells fun s => cvqcPrivate2_sum_add_of_cells fun d => ?_)
    by_cases hl : originalCCZNodeLow v split q s d bad
    · refine (if_pos hl).trans ?_
      have hHigh : OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
          state.retired blank leaf a m q s d = 0 := by
        unfold OriginalForestActualFamily.highCell
        exact if_neg (fun h => h.2 hl)
      refine Eq.trans ?_ ((congrArg (· + _) hHigh).trans (zero_add _)).symm
      let B := selectedFamily R state.member j node A.family m
      let E := selectedPadEquiv R state.member j node lam C m
      let seed : R.originalCCZForestSlots lam C k chosen → Pad (Positions v) := fun _ => ⟨0,0⟩
      have hB (p : R.originalCCZForestSlots lam C k chosen → Pad (Positions v)) : B.witness p = A.family.witness (E.symm p) :=
        (congrArg B.witness (E.apply_symm_apply p).symm).trans (selectedFamily_witness R state.member j node A.family m (E.symm p))
      have hGeo : B.HasGeometry := fun p => by rw [hB]; exact A.geometry _
      have hOrder : (B.witness seed).run.orders = R.orders := by rw [hB]; exact A.order _
      have hSelected (labels : cvqcPrivate2_Labels) :=
        onNode_selected_eq_common R chosen j node B hGeo a seed hOrder labels
      have hKeep : (onNode R chosen j node B seed a).selected =
          (fun labels => ∀ i, m i = orderedNativeUseMembers (useDecodedBit (labels.1 i).2.2) (originalForestPrivateOrder (R := R) k i)) := by
        funext labels
        apply propext
        rw [originalForestPrivateOrder_at]
        simpa only [chosen,currentMember_at] using hSelected labels
      let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
      let Z := OriginalCCZNodeRefinement split tracks R.π cap F raw bad
      let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
      let tail := originalPlacedTailReports v cap F
      let child (i : Fin 14) := clear j (node.childSource i)
      let weight (selected : cvqcPrivate2_Labels → Prop) (z : Z) : ℂ :=
        originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d child selected z
      let read (z : Z) (i : cvqcPrivate2_Inactive v) (l : SyndromeRetiredBank v) (b : cvqcPrivate2_Alt v) :=
        let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d child fallback z
        let K := Q.originalNodeFrontierAmbientOperator node (chosen j) split tracks records tail
          (Q.originalCCZNodeRetainedOperator node (chosen j) split tracks cap F q s d state.operator bad) i l b
        let rr := R.originalCCZForestRetiredUpdate chosen j node Q split tracks state.retired (records,tail,i,l)
        originalForestActualReadOn (k+1) chosen (OriginalForestActualFamily.next? spec state.member j node A a m)
          K (Function.update clear j (Function.update (clear j) (.inr node) parent)) fresh rr blank
      let readSum (selected : cvqcPrivate2_Labels → Prop) := ∑ z : Z, weight selected z • ∑ i, ∑ l, ∑ b, read z i l b
      change readSum (onNode R chosen j node B seed a).selected = _
      refine (congrArg readSum hKeep).trans ((cvqcPrivate2_sum_smul_three_comm (weight _) read).trans ?_)
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
      exact (originalForestActualRead_low_sum spec j node a m leaf splitState initial fresh blank H base fallback p h q s d i l b
        hl A hA hw).symm
    · refine (if_neg hl).trans ?_
      have hHigh : NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d bad := ⟨hw,hl⟩
      have hC : (∑ i : cvqcPrivate2_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ b : cvqcPrivate2_Alt v, continuation (cell q s d i l b)) = 0 := by
        simp only [hZero q s d _ _ _ (fun h => hl h.2),Finset.sum_const_zero]
      let high := OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
        state.retired blank leaf a m q s d
      refine Eq.trans ?_ ((congrArg (high + ·) hC).trans (add_zero high)).symm
      exact (if_pos hHigh).symm
  · refine (if_neg hw).trans ?_
    have hStop (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v) (d : OriginalDecoderPauliTape v) (i : cvqcPrivate2_Inactive v)
        (l : SyndromeRetiredBank v) (b : cvqcPrivate2_Alt v) := hZero q s d i l b (fun h => hw h.1)
    have hHigh (q : cvqcPrivate2_Mask v) (s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v) (d : OriginalDecoderPauliTape v) :
        OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
          state.retired blank leaf a m q s d = 0 := by
      unfold OriginalForestActualFamily.highCell
      exact if_neg (fun h => hw h.1)
    change 0 = (∑ q : cvqcPrivate2_Mask v, ∑ s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v, ∑ d : OriginalDecoderPauliTape v,
      OriginalForestActualFamily.highCell spec state.member j node A Q state.prior state.operator clear fresh
        state.retired blank leaf a m q s d) +
      ∑ q : cvqcPrivate2_Mask v, ∑ s : cvqcPrivate2_Syn v × cvqcPrivate2_Syn v, ∑ d : OriginalDecoderPauliTape v, ∑ i : cvqcPrivate2_Inactive v,
        ∑ l : SyndromeRetiredBank v, ∑ b : cvqcPrivate2_Alt v, continuation (cell q s d i l b)
    simp only [hStop,hHigh,Finset.sum_const_zero,add_zero]


end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadTelescope


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

universe u

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate3_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate3_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate3_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate3_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate3_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate3_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate3_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate3_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate3_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate3_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate3_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate3_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} (P : Prover)
variable (R : NativeCCZRun (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (Pprep lam C).n)

private abbrev cvqcPrivate3_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate3_Family (m : cvqcPrivate3_Roots R → CCZPublicMembers (cvqcPrivate3_D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (cvqcPrivate3_start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
private abbrev cvqcPrivate3_Visible := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate3_V lam C) P (cvqcPrivate3_start beforeCCZ lam C))
private abbrev cvqcPrivate3_Leaf := cvqcPrivate3_Roots R → Fin (14^cvqcPrivate3_D lam C) → Bool
private abbrev cvqcPrivate3_Clear := cvqcPrivate3_Roots R → MagicSource (cvqcPrivate3_D lam C) → RegisterBasis (cvqcPrivate3_V lam C) 3 → ℂ
private abbrev cvqcPrivate3_rank (j : cvqcPrivate3_Roots R) (node : CCZTreeNode (cvqcPrivate3_D lam C)) := (R.literalForestNodeEquiv (j,node)).val

variable (place : PreparedRosterAddress (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate3_Slots lam C)

variable {P R place orders slots}

private abbrev cvqcPrivate3_Actual (member : cvqcPrivate3_Roots R → CCZPublicMembers (cvqcPrivate3_D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks)
    (prior := prior) (bank := bank) (retained := retained) (offset := offset) R place orders slots member k
private abbrev cvqcPrivate3_Runtime := OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C)

variable (spec : cvqcPrivate3_Runtime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : cvqcPrivate3_Roots R → CCZPublicMembers (cvqcPrivate3_D lam C)) (j : cvqcPrivate3_Roots R) (node : CCZTreeNode (cvqcPrivate3_D lam C))
variable (A : cvqcPrivate3_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
  member (cvqcPrivate3_rank R j node))
variable (a : Path P (cvqcPrivate3_start beforeCCZ lam C+(cvqcPrivate3_rank R j node)*cvqcPrivate3_Rounds) cvqcPrivate3_Rounds) (m : cvqcPrivate3_Pick)

private abbrev cvqcPrivate3_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate3_Order := Fin 14 → Fin 3 → Bool

def originalForestActualStoppedOn (member : cvqcPrivate3_Roots R → CCZPublicMembers (cvqcPrivate3_D lam C)) (j : cvqcPrivate3_Roots R) (node : CCZTreeNode (cvqcPrivate3_D lam C))
    (A : Option (cvqcPrivate3_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      member (cvqcPrivate3_rank R j node)))
    (common : Transcript) (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : cvqcPrivate3_Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate3_V lam C) ↪ Fin (Pprep lam C).n)
    (retired : cvqcPrivate3_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n) (leaf : cvqcPrivate3_Leaf R) :
    Qubits (compiledTargetCircuit lam C).outW.length → ℂ :=
  match A with
  | none => 0
  | some B => OriginalForestActualFamily.highRead spec member j node B (R.rootAt j).layout common G clear fresh retired blank leaf

/-- A genuine stopped read carries exactly the first-high mass at the
specified visible and strict clear prefix. -/
def originalForestActualStopped
    (leaf : cvqcPrivate3_Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (cvqcPrivate3_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate3_V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) (base : H → cvqcPrivate3_Clear R) (fallback : RegisterBasis (cvqcPrivate3_V lam C) 3 → ℂ)
    (k : ℕ) (p : cvqcPrivate3_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P k)
    (h : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (cvqcPrivate3_start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H k p) :
    Qubits (compiledTargetCircuit lam C).outW.length → ℂ :=
  if hk : k < R.nodes then
    let st := cvqcPrivate3_start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
    let addr := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    let hr : cvqcPrivate3_rank R addr.1 addr.2 = k := congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,hk⟩)
    let AType (n : ℕ) := cvqcPrivate3_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member n
    let A := (originalForestActualPrefix spec splitState leaf initial k p).map (cast (congrArg AType hr.symm))
    originalForestActualStoppedOn spec state.member addr.1 addr.2 A state.prior state.operator clear fresh state.retired blank leaf
  else 0

theorem originalForestActualStopped_at
    (leaf : cvqcPrivate3_Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (cvqcPrivate3_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate3_V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) (base : H → cvqcPrivate3_Clear R) (fallback : RegisterBasis (cvqcPrivate3_V lam C) 3 → ℂ)
    (j : cvqcPrivate3_Roots R) (node : CCZTreeNode (cvqcPrivate3_D lam C))
    (p : cvqcPrivate3_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P (cvqcPrivate3_rank R j node))
    (h : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (cvqcPrivate3_start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H (cvqcPrivate3_rank R j node) p) :
    let k := cvqcPrivate3_rank R j node
    let st := cvqcPrivate3_start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
    originalForestActualStopped spec leaf splitState initial fresh blank H base fallback k p h =
      originalForestActualStoppedOn spec state.member j node (originalForestActualPrefix spec splitState leaf initial k p)
        state.prior state.operator clear fresh state.retired blank leaf := by
  intro k st g r cap state clear
  have hk : k < R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  unfold originalForestActualStopped
  rw [dif_pos hk]
  dsimp only
  let A := originalForestActualPrefix spec splitState leaf initial k p
  have hAux (addr : cvqcPrivate3_Roots R × CCZTreeNode (cvqcPrivate3_D lam C))
      (hr : cvqcPrivate3_rank R addr.1 addr.2 = k) (ha : addr = (j,node)) :
      originalForestActualStoppedOn spec state.member addr.1 addr.2 (A.map (cast (congrArg
        (cvqcPrivate3_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
          (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) state.member)
        hr.symm))) state.prior state.operator clear fresh state.retired blank leaf =
      originalForestActualStoppedOn spec state.member j node A state.prior state.operator clear fresh state.retired blank leaf := by
    subst addr
    cases A <;> rfl
  exact hAux _ (congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,hk⟩))
    (R.literalForestNodeEquiv.symm_apply_apply (j,node))

/-- Telescope the genuine original forest read through every actual
visible and strict clear refinement. The stopped terms use the
original selected native readers and the final term retains the
actual uniformly keyed target boundary. -/
theorem originalForestActualRead_decompose
    (leaf : cvqcPrivate3_Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (cvqcPrivate3_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (hStart : splitState.prior.length = cvqcPrivate3_start beforeCCZ lam C)
    (hClock : cvqcPrivate3_start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate3_V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) [Fintype H] (base : H → cvqcPrivate3_Clear R) (fallback : RegisterBasis (cvqcPrivate3_V lam C) 3 → ℂ)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h)) (hFallback : nativePlainMass fallback = 1)
    (hFresh : ∀ i : cvqcPrivate3_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hBlank : ∀ i : cvqcPrivate3_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (hRet : ∀ i : cvqcPrivate3_Roots R, (R.rootAt i).layout.TreeResidueSupported (splitState.member i) (R.originalCCZTreePrefix 0 i) (splitState.retired i))
    (initialWeight : H → ℝ) (o : Qubits (compiledTargetCircuit lam C).outW.length) :
    let st := cvqcPrivate3_start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let VCell (k : ℕ) := OriginalCCZVisibleCell (cvqcPrivate3_V lam C) P st k
    let Prefix := OriginalCCZVisiblePrefix VCell
    let Hidden (k : ℕ) (p : Prefix k) := NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H k p
    let weight (k : ℕ) (p : Prefix k) (z : Hidden k p) :=
      if R.originalCCZForestHiddenCompatible split tracks st g r cap leaf splitState H (originalForestPrivateOrder (R := R)) k p z
      then R.originalCCZForestHiddenWeight split tracks st g r cap leaf splitState H base initialWeight fallback k p z else 0
    let read := originalForestActualRead spec leaf splitState initial fresh blank H base fallback
    let stopped := originalForestActualStopped spec leaf splitState initial fresh blank H base fallback
    (∑ h : H, initialWeight h * (read 0 () h o).re) =
      (∑ k ∈ Finset.range R.nodes, ∑ p : Prefix k, ∑ z : Hidden k p, weight k p z * (stopped k p z o).re) +
      ∑ p : Prefix R.nodes, ∑ z : Hidden R.nodes p, weight R.nodes p z * (read R.nodes p z o).re := by
  intro st g r cap VCell Prefix Hidden weight read stopped
  let refineAt (k : ℕ) (p : Prefix k) (a : VCell k) (_ : Unit) :=
    R.originalCCZForestHiddenGuardedKernel split tracks st g r cap leaf splitState H base fallback
      (originalForestPrivateOrder (R := R)) k p a
  let calcRead (k : ℕ) (p : Prefix k) (_ : Unit) (z : Hidden k p) (o : Qubits (compiledTargetCircuit lam C).outW.length) :=
    (read k p z o).re
  let calcHigh (k : ℕ) (p : Prefix k) (_ : Unit) (z : Hidden k p) (o : Qubits (compiledTargetCircuit lam C).outW.length) :=
    (stopped k p z o).re
  have hStep (k : ℕ) (hk : k < R.nodes) (p : Prefix k) (h : Hidden k p)
      (o : Qubits (compiledTargetCircuit lam C).outW.length) :
      calcRead k p () h o = calcHigh k p () h o + ∑ a : VCell k, ∑ b : Hidden (k+1) (p,a),
        refineAt k p a () h b * calcRead (k+1) (p,a) () b o := by
    obtain ⟨⟨j,node⟩,he⟩ := R.literalForestNodeEquiv.surjective ⟨k,hk⟩
    have hr : cvqcPrivate3_rank R j node = k := congrArg Fin.val he
    subst k
    let k := cvqcPrivate3_rank R j node
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    change (read k p h o).re = (stopped k p h o).re + ∑ a : VCell k, ∑ b : Hidden (k+1) (p,a),
      refineAt k p a () h b * (read (k+1) (p,a) b o).re
    have hStop := originalForestActualStopped_at spec leaf splitState initial fresh blank H base fallback j node p h
    dsimp only at hStop
    cases ha : originalForestActualPrefix spec splitState leaf initial k p with
    | none =>
      have hz (a : VCell k) := originalForestActualPrefix_none_succ spec splitState leaf initial k p a ha
      have h0 : read k p h = 0 := by
        simp only [read,originalForestActualRead,ha,originalForestActualReadOn]
      have h1 (a : VCell k) (b : Hidden (k+1) (p,a)) : read (k+1) (p,a) b = 0 := by
        simp only [read,originalForestActualRead,hz a,originalForestActualReadOn]
      have hS : stopped k p h = 0 := by
        unfold stopped
        rw [hStop,ha]
        rfl
      simp only [h0,hS,h1,Pi.zero_apply,Complex.zero_re,mul_zero,Finset.sum_const_zero,add_zero]
    | some A =>
      let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
      have hS : stopped k p h = OriginalForestActualFamily.highRead spec state.member j node A (R.rootAt j).layout
          state.prior state.operator clear fresh state.retired blank leaf := by
        unfold stopped
        rw [hStop,ha]
        rfl
      have ret := R.originalCCZForestVisibleState_retired split tracks st g r cap leaf splitState hRet k hk.le p
      have run := originalForestActualRead_named_step spec j node leaf splitState initial hStart hClock
        fresh blank H base fallback hBase hFallback hFresh hBlank p h ret A ha
      have eqRead := congrArg (fun f : Qubits (compiledTargetCircuit lam C).outW.length → ℂ => (f o).re) run
      simpa only [calcHigh,calcRead,refineAt,read,hS,Pi.add_apply,Complex.add_re,Finset.sum_apply,Complex.re_sum,
        Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul] using eqRead
  have hFold := originalCCZDependentReadout_decompose (fun _ : Unit => initialWeight) refineAt calcRead calcHigh R.nodes () hStep o
  dsimp only at hFold
  have hWeight (k : ℕ) (p : Prefix k) (z : Hidden k p) :
      originalCCZDependentWeight (fun _ : Unit => initialWeight) refineAt k p () z = weight k p z :=
    R.originalCCZForestHiddenGuardedWeight_eq split tracks st g r cap leaf splitState H base initialWeight fallback
      (originalForestPrivateOrder (R := R)) k p z
  simp only [calcRead,calcHigh,hWeight] at hFold
  exact hFold

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestHighOrder


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate4_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate4_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate4_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate4_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate4_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate4_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate4_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate4_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate4_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate4_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate4_Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate4_Roots R → Fin (14^d) → Bool
private abbrev cvqcPrivate4_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate4_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate4_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate4_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (Pprep lam C).n)
variable (place : PreparedRosterAddress (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate4_Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : cvqcPrivate4_Roots R → CCZPublicMembers (cvqcPrivate4_D lam C)) (j : cvqcPrivate4_Roots R) (node : CCZTreeNode (cvqcPrivate4_D lam C))
private abbrev cvqcPrivate4_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate4_clock := beforeCCZ.rounds (commonInput lam C)+cvqcPrivate4_rank R j node*cvqcPrivate4_Rounds
variable (tape : cvqcPrivate4_Pick → List Bool) (hTape : ∀ o, (tape o).length = R.roster.length)
private abbrev cvqcPrivate4_run (o : cvqcPrivate4_Pick) := R.withSecrets R.π (tape o) (hTape o)
private abbrev cvqcPrivate4_Actual (o : cvqcPrivate4_Pick) := OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  (cvqcPrivate4_run R tape hTape o) place order slots member (cvqcPrivate4_rank R j node)
variable (family : ∀ o : cvqcPrivate4_Pick, Option (cvqcPrivate4_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R place order slots member j node tape hTape o))
variable (state : Transcript) (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : cvqcPrivate4_Clear R)
variable (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate4_V lam C) ↪ Fin (Pprep lam C).n)
variable (retired : cvqcPrivate4_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n) (leaf : cvqcPrivate4_Leaf R)
variable (a : Path P (cvqcPrivate4_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate4_Rounds) (m : cvqcPrivate4_Pick)
variable (q : cvqcPrivate4_Mask (cvqcPrivate4_V lam C)) (s : cvqcPrivate4_Syn (cvqcPrivate4_V lam C) × cvqcPrivate4_Syn (cvqcPrivate4_V lam C)) (d : OriginalDecoderPauliTape (cvqcPrivate4_V lam C))

private abbrev cvqcPrivate4_chosen := currentMember R member j node m
private abbrev cvqcPrivate4_PadBefore := R.originalCCZForestSlots lam C (cvqcPrivate4_rank R j node) (cvqcPrivate4_chosen R member j node m) → Pad (Positions (cvqcPrivate4_V lam C))
private abbrev cvqcPrivate4_PadAfter := R.originalCCZForestSlots lam C (cvqcPrivate4_rank R j node+1) (cvqcPrivate4_chosen R member j node m) → Pad (Positions (cvqcPrivate4_V lam C))

/-- The high cell of the actual original prefix for one choice of the
private current order. If the prefix is absent, its read is zero. -/
def originalForestActualHighByOrder (o : cvqcPrivate4_Pick) : cvqcPrivate4_Output lam C :=
  match family o with
  | none => 0
  | some A => OriginalForestActualFamily.highCell (R := cvqcPrivate4_run R tape hTape o) (P := P) (beforeCCZ := beforeCCZ) (place := place) (orders := order) (slots := slots) spec member j node A
      (R.rootAt j).layout state G clear fresh retired blank leaf a m q s d

theorem originalForestActualHighByOrder_nonneg (o : cvqcPrivate4_Pick) (y : Qubits (compiledTargetCircuit lam C).outW.length) :
    0 ≤ (originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
      a m q s d o y).re := by
  cases h : family o with
  | none => simp only [originalForestActualHighByOrder,h,Pi.zero_apply,Complex.zero_re,le_refl]
  | some A =>
    simp only [originalForestActualHighByOrder,h]
    have hPos := OriginalForestActualFamily.highCell_nonneg (R := cvqcPrivate4_run R tape hTape o) (P := P) (beforeCCZ := beforeCCZ)
      (place := place) (orders := order) (slots := slots) spec member j node A (R.rootAt j).layout state G clear fresh retired blank leaf
      a m q s d y
    exact hPos

theorem originalForestActualHighByOrder_eq_zero_of_short (o : cvqcPrivate4_Pick)
    (hShort : P.steps.length < cvqcPrivate4_clock (beforeCCZ := beforeCCZ) R j node+154) :
    originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
      a m q s d o = 0 := by
  cases h : family o with
  | none => simp only [originalForestActualHighByOrder,h]
  | some A =>
    simp only [originalForestActualHighByOrder,h]
    have hZero := OriginalForestActualFamily.highCell_eq_zero_of_short (R := cvqcPrivate4_run R tape hTape o) (P := P) (beforeCCZ := beforeCCZ)
      (place := place) (orders := order) (slots := slots) spec member j node A (R.rootAt j).layout state G clear fresh retired blank leaf
      a m q s d hShort
    exact hZero

/-- The original stopped reader on an optional admitted prefix has
exactly the raw and Pauli contributions used by the current mean. -/
theorem originalForestActualStoppedOn_highByOrder_total (o : cvqcPrivate4_Pick) :
    (∑ y, (originalForestActualStoppedOn (R := cvqcPrivate4_run R tape hTape o) (P := P) spec member j node (family o)
      state G clear fresh retired blank leaf y).re) =
      ∑ m : cvqcPrivate4_Pick, ∑ a : Path P (cvqcPrivate4_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate4_Rounds,
        ∑ q : cvqcPrivate4_Mask (cvqcPrivate4_V lam C), ∑ s : cvqcPrivate4_Syn (cvqcPrivate4_V lam C) × cvqcPrivate4_Syn (cvqcPrivate4_V lam C), ∑ d : OriginalDecoderPauliTape (cvqcPrivate4_V lam C), ∑ y,
          (originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
            a m q s d o y).re := by
  cases h : family o with
  | none => simp only [originalForestActualStoppedOn,originalForestActualHighByOrder,h,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
  | some A =>
    simp only [originalForestActualStoppedOn,originalForestActualHighByOrder,h]
    have hSum := OriginalForestActualFamily.highRead_total (R := cvqcPrivate4_run R tape hTape o) (P := P) (beforeCCZ := beforeCCZ)
      (place := place) (orders := order) (slots := slots) spec member j node A (R.rootAt j).layout state G clear fresh retired blank leaf
    exact hSum

private theorem cvqcPrivate4_selectedOrders (o : cvqcPrivate4_Pick)
    (A : cvqcPrivate4_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) R place order slots member j node tape hTape o)
    (p : cvqcPrivate4_PadBefore R member j node m) :
    FourRosterReplay.secrets ((selectedFamily (cvqcPrivate4_run R tape hTape o) member j node A.family m).witness p).layout.tapes = tape o := by
  let T := cvqcPrivate4_run R tape hTape o
  let B := selectedFamily T member j node A.family m
  let E := selectedPadEquiv T member j node lam C m
  have hW : B.witness p = A.family.witness (E.symm p) :=
    (congrArg B.witness (E.apply_symm_apply p).symm).trans
      (selectedFamily_witness T member j node A.family m (E.symm p))
  rw [show (selectedFamily (cvqcPrivate4_run R tape hTape o) member j node A.family m).witness p = _ from hW]
  exact (A.tape _).symm.trans (A.order _)

/-- The original local first-high mass with the actual positive
continuation in each independently sampled current order. Earlier
acceptance can change which families are present. -/
def OriginalForestActualHighOrderSpec
    (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^cvqcPrivate4_V lam C) ↪ Fin (Pprep lam C).n) (bad : Fin 14) : Prop :=
  let k := cvqcPrivate4_rank R j node
  let v := cvqcPrivate4_V lam C
  let cap := Vfy.msgBound (commonInput lam C)
  let members := cvqcPrivate4_chosen R member j node m
  let Q := (R.rootAt j).layout
  let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members)
  let next := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) members)
  let outside := R.originalCCZForestPlaceOn geom (R.OriginalCCZForestOutside (lam := lam) (C := C) members j node)
  let ξ := R.originalCCZForestExterior all retired blank
  let cmd := Q.originalCCZSelectedNodeNext node (members j) split tracks (cvqcPrivate4_clock (beforeCCZ := beforeCCZ) R j node)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) cap
  let F := NativePacketPathFields.adaptive P cmd (cvqcPrivate4_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate4_Rounds a state
  (∀ o i g, (tape o).getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false = o i g) →
  (∀ o o' (i : cvqcPrivate4_Roots R) n (u : CCZPreparedAuxJob), (i,n) ≠ (j,node) →
    let t := auxJob (before := (R.rootAt i).before) (after := (R.rootAt i).after) n u
    (tape o).getD t.val false = (tape o').getD t.val false) →
  R.OriginalCCZForestClearInvariant leaf k clear → R.originalCCZNodeBadIndex leaf j node = some bad →
  (∀ i : cvqcPrivate4_Roots R, (R.rootAt i).layout.TreeResidueSupported (members i)
    (R.originalCCZTreePrefix k i) (retired i)) →
  (∀ i : cvqcPrivate4_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
  (∀ i : cvqcPrivate4_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place)) →
  (∀ (i : cvqcPrivate4_Roots R) a u, geom (.inl (i,a),u) = (R.rootAt i).layout.place (a,u)) →
  (∀ a u, geom (.inr a,u) = fresh (a,u)) →
  (∀ z : Qubits (Pprep lam C).n, ξ (ambientPacketBasis all z).2 = (∏ i : cvqcPrivate4_Roots R, retired i z) * blank z) →
  Disjoint (Set.range (Q.fullBankPlace node (members j))) (Set.range outside) →
  Set.range all = Set.range (Q.fullBankPlace node (members j)) ∪ Set.range outside →
  Set.range next = Set.range (Q.originalNodeDecoderActivePlace node (members j)) ∪ Set.range outside →
  (∀ z ∈ node.retiredNodePackets (members j), ∀ u, Q.place (z,u) ∉ Set.range next) →
  (Fintype.card cvqcPrivate4_Pick : ℝ)⁻¹ * ∑ o, ∑ y,
    (originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
      a m q s d o y).re ≤
    if originalNodeHighUnchecked v split bad q s d R.π then
      (Fintype.card cvqcPrivate4_Pick : ℝ)⁻¹ * ∑ i : cvqcPrivate4_Inactive v, ∑ l : SyndromeRetiredBank v,
        Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap F q s d all next ξ G i l
    else 0

/-- The actual independent current-order mean at a literal original
node satisfies the physical first-high budget. -/
theorem originalForestActualHighByOrder_le
    (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^cvqcPrivate4_V lam C) ↪ Fin (Pprep lam C).n) (bad : Fin 14) :
    OriginalForestActualHighOrderSpec R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf
      a m q s d geom bad := by
  delta OriginalForestActualHighOrderSpec
  intro k v cap members Q all next outside ξ cmd F hCurrent hAux hClear hBad hRet hBlank hFresh hPlace hFreshGeom hξ
    hApart hAll hNext hRetired
  by_cases hPresent : ∃ o A, family o = some A
  · obtain ⟨o₀,A₀,h₀⟩ := hPresent
    let S := cvqcPrivate4_run R tape hTape o₀
    let L := selectedFamily S member j node A₀.family m
    let z : cvqcPrivate4_PadBefore R member j node m := fun _ => ⟨0,0⟩
    let T := cvqcPrivate4_PadAfter R member j node m
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) members j node
    let W := onNode S members j node L z a
    let ψ (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
    let out := pureNodeOutside S members j node L z slots clear order fresh retired blank
    let observer (o : cvqcPrivate4_Pick)
        (A : cvqcPrivate4_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank) (retained := retained)
          (offset := offset) (split := split) (tracks := tracks) R place order slots member j node tape hTape o) :=
      OriginalForestActualFamily.nodeCell (R := cvqcPrivate4_run R tape hTape o) (P := P)
        (beforeCCZ := beforeCCZ) (place := place) (orders := order) (slots := slots) spec member j node A a m
    let readAt (o : cvqcPrivate4_Pick) (t : T) : {f : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] cvqcPrivate4_Output lam C //
        NativeAcceptedOutputLinear.Positive (P := P) f} :=
      match family o with
      | none => ⟨0,by
          intro ρ hρ
          refine ⟨fun _ => by simp,?_⟩
          simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).1⟩
      | some A => ⟨(observer o A).read t,(observer o A).positive t⟩
    let read (o : cvqcPrivate4_Pick) (t : T) := (readAt o t).val
    let actual := originalForestActualHighByOrder R place order slots spec member j node tape hTape family state G clear fresh retired blank leaf a m q s d
    have hBoundary (o : cvqcPrivate4_Pick) (A : cvqcPrivate4_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank)
        (retained := retained) (offset := offset) (split := split) (tracks := tracks) R place order slots member j node tape hTape o) :
        (selectedFamily (cvqcPrivate4_run R tape hTape o) member j node A.family m).HasGeometry := by
      let E := selectedPadEquiv (cvqcPrivate4_run R tape hTape o) member j node lam C m
      let M := selectedFamily (cvqcPrivate4_run R tape hTape o) member j node A.family m
      intro p
      have hW : M.witness p = A.family.witness (E.symm p) :=
        (congrArg M.witness (E.apply_symm_apply p).symm).trans
          (selectedFamily_witness (cvqcPrivate4_run R tape hTape o) member j node A.family m (E.symm p))
      rw [show M.witness p = _ from hW]
      exact A.geometry _
    have hL : L.HasGeometry := hBoundary o₀ A₀
    have hCodeAt (o : cvqcPrivate4_Pick)
        (A : cvqcPrivate4_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (bank := bank) (retained := retained)
          (offset := offset) (split := split) (tracks := tracks) R place order slots member j node tape hTape o)
        (p : cvqcPrivate4_PadBefore R member j node m) :
        ((selectedFamily (cvqcPrivate4_run R tape hTape o) member j node A.family m).witness p).layout.perm = flatTrapPermutation R.π := by
      let U := cvqcPrivate4_run R tape hTape o
      let E := selectedPadEquiv U member j node lam C m
      let M := selectedFamily U member j node A.family m
      have hW : M.witness p = A.family.witness (E.symm p) :=
        (congrArg M.witness (E.apply_symm_apply p).symm).trans (selectedFamily_witness U member j node A.family m (E.symm p))
      rw [show (selectedFamily (cvqcPrivate4_run R tape hTape o) member j node A.family m).witness p = _ from hW]
      exact (A.data _).view.perm.trans (congrArg flatTrapPermutation (A.geometry _).perm.symm)
    have hCode (p : cvqcPrivate4_PadBefore R member j node m) : (L.witness p).layout.perm = flatTrapPermutation S.π :=
      hCodeAt o₀ A₀ p
    have hOutside := pureNodeOutside_supported S members j node Q rfl L hL z slots clear order fresh retired blank hFresh hRet hBlank
    have hRead (o : cvqcPrivate4_Pick) (t : T) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef) :
        (∑ y, (read o t ρ y).re) ≤ ρ.trace.re :=
      ((readAt o t).property ρ hρ).2
    letI : Fintype T := Fintype.ofFinite _
    have hActual (o : cvqcPrivate4_Pick) : actual o =
        if NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d (some bad) then
          (Fintype.card T : ℂ)⁻¹ • ∑ t : T,
            Q.originalNodePauliReadout node (members j) split tracks R.π cap F q s d G (D t).1 ψ (out (D t).2) (read o t)
              (fun b => ∀ i, members j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i))
        else 0 := by
      cases hOpt : family o with
      | none => simp only [actual,originalForestActualHighByOrder,hOpt,read,readAt,originalNodePauliReadout,LinearMap.zero_apply,ite_self,
          Finset.sum_const_zero,smul_zero]
      | some A =>
        let U := cvqcPrivate4_run R tape hTape o
        let M := selectedFamily U member j node A.family m
        let K := M.reorder (tape o₀) (hTape o₀)
        have hM : M.HasGeometry := hBoundary o A
        have hCodeM (p : cvqcPrivate4_PadBefore R member j node m) : (K.witness p).layout.perm = flatTrapPermutation S.π :=
          hCodeAt o A p
        have hSame := pureNodeOutside_eq_of_outsideOrders S members j node L K slots z clear order fresh retired blank leaf geom
          (fun p i => replayBlock_place_eq L hL slots p i)
          (fun p i => replayBlock_place_eq M hM slots p i)
          hClear hCode hCodeM
          (fun p => (cvqcPrivate4_selectedOrders R place order slots member j node tape hTape m o₀ A₀ p).trans
            (cvqcPrivate4_selectedOrders R place order slots member j node tape hTape m o₀ A₀ z).symm)
          (fun p => (cvqcPrivate4_selectedOrders R place order slots member j node tape hTape m o A p).trans
            (cvqcPrivate4_selectedOrders R place order slots member j node tape hTape m o A z).symm)
          hPlace hFreshGeom hξ (fun i n u hn => by
            dsimp only
            rw [show FourRosterReplay.secrets (L.witness z).layout.tapes = tape o₀ from
              cvqcPrivate4_selectedOrders R place order slots member j node tape hTape m o₀ A₀ z]
            rw [show FourRosterReplay.secrets (K.witness z).layout.tapes = tape o from
              cvqcPrivate4_selectedOrders R place order slots member j node tape hTape m o A z]
            exact hAux o₀ o i n u hn)
        have hOut (p : R.OriginalCCZForestOutside (lam := lam) (C := C) members j node → Pad (Positions v)) :
            pureNodeOutside U members j node M z slots clear order fresh retired blank p = out p := by
          have hMove := pureNodeOutside_reorder (R := U) (member := members) j node M (tape o₀) (hTape o₀)
            z slots clear order fresh retired blank p
          exact hMove.symm.trans (hSame p).symm
        have hEq := OriginalForestActualFamily.highCell_eq_on_currentOrder (R := U) (P := P) (beforeCCZ := beforeCCZ) (place := place) (orders := order) (slots := slots) spec member j node A Q state
          G clear fresh retired blank leaf a m q s d o (hCurrent o)
        dsimp only at hEq
        simp only [actual,originalForestActualHighByOrder,hOpt,read,readAt]
        refine hEq.trans ?_
        rw [show U.originalCCZNodeBadIndex leaf j node = some bad from hBad]
        let FU := NativePacketPathFields.adaptive P
          (Q.originalCCZSelectedNodeNext node (currentMember U member j node m j) split tracks
            (cvqcPrivate4_clock (beforeCCZ := beforeCCZ) U j node) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) cap)
          (cvqcPrivate4_clock (beforeCCZ := beforeCCZ) U j node) cvqcPrivate4_Rounds a state
        have hF : FU = F := rfl
        change (if NativeCCZRun.originalCCZForestVisibleWidth v FU cap ∧ ¬originalCCZNodeLow v split q s d (some bad) then _ else 0) = _
        rw [hF]
        by_cases hh : NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d (some bad)
        · simp only [if_pos hh]
          apply congrArg ((Fintype.card T : ℂ)⁻¹ • ·)
          refine Finset.sum_congr rfl fun t _ => ?_
          erw [hOut (D t).2]
          rfl
        · simp only [if_neg hh]
    exact originalCCZForestHighCellAverage_le S members j node Q L z slots clear order fresh retired blank leaf geom F q s d G bad
      (originalNativeUseAux (W.oldKeys.1 bad)) W.oldKeys W.order read actual
      hL hClear hCode (fun p => (cvqcPrivate4_selectedOrders R place order slots member j node tape hTape m o₀ A₀ p).trans
        (cvqcPrivate4_selectedOrders R place order slots member j node tape hTape m o₀ A₀ z).symm)
      hPlace hFreshGeom hξ hOutside hApart hAll hNext hRetired hBad hRead hActual
  · have hNone (o : cvqcPrivate4_Pick) : family o = none := by
      cases h : family o with
      | none => rfl
      | some A => exact (hPresent ⟨o,A,h⟩).elim
    simp only [originalForestActualHighByOrder,hNone,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero,mul_zero]
    split
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        Q.originalNodeLiteralPlacedCharge_nonneg node (members j) split tracks cap F q s d all next ξ G i l)
    · exact le_rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonHigh


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate5_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate5_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate5_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate5_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate5_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate5_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate5_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate5_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate5_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate5_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate5_Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate5_Roots R → Fin (14^d) → Bool
private abbrev cvqcPrivate5_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate5_Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate5_V lam C) ↪ Fin ambient
private abbrev cvqcPrivate5_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (Pprep lam C).n)
variable (B : TargetAcceptedLayout (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (Pprep lam C).n lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (fresh : cvqcPrivate5_Fresh lam C (Pprep lam C).n)
variable (hFresh : ∀ i : cvqcPrivate5_Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
variable (slots : cvqcPrivate5_Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (targetOrder : TargetCCZIndex lam C × Fin 3 → Bool) (otherOrder : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (state : R.OriginalCCZForestVisibleState P) (j : cvqcPrivate5_Roots R) (node : CCZTreeNode (cvqcPrivate5_D lam C))
private abbrev cvqcPrivate5_geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
private abbrev cvqcPrivate5_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate5_clock := beforeCCZ.rounds (commonInput lam C)+cvqcPrivate5_rank R j node*cvqcPrivate5_Rounds
private abbrev cvqcPrivate5_Orders := Fin R.nodes → cvqcPrivate5_Pick
private abbrev cvqcPrivate5_E := NativeCCZRun.originalCCZForestOrderWindow (R.literalForestNodeEquiv (j,node)).isLt
private abbrev cvqcPrivate5_codeRun (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) := R.withSecrets π R.orders R.orderLength

/-- Rebuild the actual private preparation order word from the
chronological CCZ order and its independent remaining fields. -/
def originalForestCommonOrderWord (a : cvqcPrivate5_Orders R) : List Bool :=
  List.ofFn ((originalForestTargetDecodedOrderFields lam C).symm
    ((R.originalCCZForestChronologicalOrders hJobs).symm a,targetOrder,otherOrder))

include hLength in
private theorem cvqcPrivate5_wordLength (a : cvqcPrivate5_Orders R) : (originalForestCommonOrderWord R hJobs targetOrder otherOrder a).length = R.roster.length := by
  unfold originalForestCommonOrderWord
  rw [List.length_ofFn]
  exact hLength

private abbrev cvqcPrivate5_actualRun (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (a : cvqcPrivate5_Orders R) :=
  R.withSecrets π (originalForestCommonOrderWord R hJobs targetOrder otherOrder a) (cvqcPrivate5_wordLength R hJobs hLength targetOrder otherOrder a)

/-- The actual optional boundary on one common visible chart and one
original private code and complete order table. -/
abbrev OriginalForestCommonHighFamily (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (a : cvqcPrivate5_Orders R) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    (cvqcPrivate5_actualRun R hJobs hLength targetOrder otherOrder π a) B.place (fun i g => targetOrder (i,g)) slots state.member (cvqcPrivate5_rank R j node)

variable (H : cvqcPrivate5_Code (cvqcPrivate5_V lam C) → Type*) [∀ π, Fintype (H π)]
variable (family : ∀ (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)), H π → ∀ (a : cvqcPrivate5_Orders R), Option
  (OriginalForestCommonHighFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    R B hJobs hLength slots targetOrder otherOrder state j node π a))
variable (recover : (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) → H π → Fin (cvqcPrivate5_rank R j node) → cvqcPrivate5_Pick)
variable (weight : (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) → H π → ℝ)
variable (actualWeight : (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) → H π → cvqcPrivate5_Orders R → ℝ)
variable (clear : (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) → H π → cvqcPrivate5_Clear R)
variable (blank : QState (Pprep lam C).n) (leaf : cvqcPrivate5_Leaf R)

/-- The original stopped read from the common visible node, still
using the genuine native suffix on each actual admitted family. -/
def originalForestCommonStopped (y : cvqcPrivate5_Output lam C) : ℝ :=
  R.originalCCZForestHighPrefixRead j node H recover actualWeight
    (fun π h a y => (originalForestActualStoppedOn (R := cvqcPrivate5_actualRun R hJobs hLength targetOrder otherOrder π a) (P := P)
      (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
      spec state.member j node (family π h a) state.prior state.operator (clear π h) fresh state.retired blank leaf y).re) y

private def cvqcPrivate5_stoppedCell (m : cvqcPrivate5_Pick) (raw : Path P (cvqcPrivate5_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate5_Rounds)
    (q : cvqcPrivate5_Mask (cvqcPrivate5_V lam C)) (s : cvqcPrivate5_Syn (cvqcPrivate5_V lam C) × cvqcPrivate5_Syn (cvqcPrivate5_V lam C)) (d : OriginalDecoderPauliTape (cvqcPrivate5_V lam C))
    (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (h : H π) (a : cvqcPrivate5_Orders R) : cvqcPrivate5_Output lam C → ℂ :=
  match family π h a with
  | none => 0
  | some A => OriginalForestActualFamily.highCell (R := cvqcPrivate5_actualRun R hJobs hLength targetOrder otherOrder π a) (P := P)
      (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
      spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d

/-- The stopped read on the actual common visible node is nonnegative
under its inherited nonnegative original hidden weights. -/
theorem originalForestCommonStopped_nonneg (hWeight : ∀ π h a, 0 ≤ actualWeight π h a) (y : cvqcPrivate5_Output lam C) :
    0 ≤ originalForestCommonStopped R B hJobs hLength fresh slots spec targetOrder otherOrder state j node H family recover
      actualWeight clear blank leaf y := by
  unfold originalForestCommonStopped NativeCCZRun.originalCCZForestHighPrefixRead
  dsimp only
  apply mul_nonneg (by positivity)
  refine Finset.sum_nonneg fun π _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun h _ => ?_)
  split
  · apply mul_nonneg (hWeight π h a)
    cases hOpt : family π h a with
    | none => simp only [originalForestActualStoppedOn,Pi.zero_apply,Complex.zero_re,le_refl]
    | some A =>
      simp only [originalForestActualStoppedOn,OriginalForestActualFamily.highRead,Finset.sum_apply,Complex.re_sum]
      refine Finset.sum_nonneg fun raw _ => Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun q _ =>
        Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun d _ => ?_
      exact OriginalForestActualFamily.highCell_nonneg (R := cvqcPrivate5_actualRun R hJobs hLength targetOrder otherOrder π a) (P := P)
        (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
        spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d y
  · exact le_rfl

/-- The actual stopped read on a common visible original node draws
its current high mass from the shared physical reference. -/
def OriginalForestCommonStoppedMassSpec : Prop :=
  let k := cvqcPrivate5_rank R j node
  let all := R.originalCCZForestPlaceOn (cvqcPrivate5_geom R B hJobs hRoster fresh hFresh) (R.originalCCZForestSlots lam C k state.member)
  (∀ π, (∀ h, 0 ≤ weight π h) ∧ ∑ h, weight π h ≤ 1) →
  (∀ π h a, actualWeight π h a ≤ weight π h) →
  (∀ π h, (cvqcPrivate5_codeRun R π).OriginalCCZForestClearInvariant leaf k (clear π h)) →
  (∀ i : cvqcPrivate5_Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i) (R.originalCCZTreePrefix k i) (state.retired i)) →
  (∀ i : cvqcPrivate5_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
  SupportedAwayFrom (Set.range all) blank →
  (∑ y, originalForestCommonStopped R B hJobs hLength fresh slots spec targetOrder otherOrder state j node H family recover actualWeight clear blank leaf y) ≤
    if cvqcPrivate5_clock (beforeCCZ := beforeCCZ) R j node+154 ≤ P.steps.length then
      ((Fintype.card cvqcPrivate5_Pick : ℝ)⁻¹)^k * ((2/3 : ℝ)^(3^(cvqcPrivate5_V lam C))*R.originalCCZForestVisibleBudget P
        (cvqcPrivate5_geom R B hJobs hRoster fresh hFresh) k state blank)
    else 0

/-- Bound the stopped high mass of the genuine original families at
one common visible prefix, using the recovered earlier orders and
the common clear-weight envelope for each private code. -/
theorem originalForestCommonStopped_le :
    OriginalForestCommonStoppedMassSpec R B hJobs hRoster hLength fresh hFresh slots spec targetOrder otherOrder state j node H family
      recover weight actualWeight clear blank leaf := by
  delta OriginalForestCommonStoppedMassSpec
  intro k all hWeight hDom hClear hRet hBlank hBlankCut
  let K := cvqcPrivate5_E R j node
  let geom := cvqcPrivate5_geom R B hJobs hRoster fresh hFresh
  let clock := cvqcPrivate5_clock (beforeCCZ := beforeCCZ) R j node
  let cut := (R.literalForestNodeEquiv (j,node)).isLt
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let cap := Vfy.msgBound (commonInput lam C)
  let v := cvqcPrivate5_V lam C
  let actual π h a y := (originalForestActualStoppedOn (R := cvqcPrivate5_actualRun R hJobs hLength targetOrder otherOrder π a) (P := P)
    (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
    spec state.member j node (family π h a) state.prior state.operator (clear π h) fresh state.retired blank leaf y).re
  let read (m : cvqcPrivate5_Pick) (raw : Path P clock cvqcPrivate5_Rounds) (q : cvqcPrivate5_Mask v) (s : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (d : OriginalDecoderPauliTape v)
      (π : cvqcPrivate5_Code v) (h : H π) (a : cvqcPrivate5_Orders R) := ∑ y : cvqcPrivate5_Output lam C,
    (cvqcPrivate5_stoppedCell R B hJobs hLength fresh slots spec targetOrder otherOrder state j node H family clear blank leaf m raw q s d π h a y).re
  have hSum (π : cvqcPrivate5_Code v) (h : H π) (a : cvqcPrivate5_Orders R) :
      (∑ y, actual π h a y) = ∑ m : cvqcPrivate5_Pick, ∑ raw : Path P clock cvqcPrivate5_Rounds, ∑ q : cvqcPrivate5_Mask v,
        ∑ s : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v, ∑ d : OriginalDecoderPauliTape v, read m raw q s d π h a := by
    cases hs : family π h a with
    | none => simp only [actual,originalForestActualStoppedOn,read,cvqcPrivate5_stoppedCell,hs,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
    | some A =>
      simp only [actual,originalForestActualStoppedOn,read,cvqcPrivate5_stoppedCell,hs]
      have hTotal := OriginalForestActualFamily.highRead_total (R := cvqcPrivate5_actualRun R hJobs hLength targetOrder otherOrder π a)
        (P := P) (beforeCCZ := beforeCCZ) (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
        spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf
      exact hTotal
  have hRead := R.originalCCZForestHighPrefixRead_total (beforeCCZ.rounds (commonInput lam C)) j node H recover actualWeight actual read hSum
  change (∑ y, R.originalCCZForestHighPrefixRead j node H recover actualWeight actual y) ≤ _
  rw [hRead]
  cases hBad : R.originalCCZNodeBadIndex leaf j node with
  | none =>
    have hz (m : cvqcPrivate5_Pick) (raw : Path P clock cvqcPrivate5_Rounds) (q : cvqcPrivate5_Mask v) (s : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (d : OriginalDecoderPauliTape v)
        (π : cvqcPrivate5_Code v) (h : H π) (a : cvqcPrivate5_Orders R) : read m raw q s d π h a = 0 := by
      cases hs : family π h a with
      | none => simp only [read,cvqcPrivate5_stoppedCell,hs,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
      | some A =>
        simp only [read,cvqcPrivate5_stoppedCell,hs]
        have hZero := OriginalForestActualFamily.highCell_eq_zero_of_no_bad
          (R := cvqcPrivate5_actualRun R hJobs hLength targetOrder otherOrder π a) (P := P) (beforeCCZ := beforeCCZ)
          (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
          spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d hBad
        simp only [hZero,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
    simp only [NativeCCZRun.originalCCZForestHighPrefixMass,hz,mul_zero,ite_self,Finset.sum_const_zero]
    split
    · exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (R.originalCCZForestVisibleBudget_nonneg geom blank k state))
    · exact le_rfl
  | some bad =>
    have hEmpty (m : cvqcPrivate5_Pick) (raw : Path P clock cvqcPrivate5_Rounds) (q : cvqcPrivate5_Mask v) (s : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (d : OriginalDecoderPauliTape v)
        (π : cvqcPrivate5_Code v) (h : H π) (a : cvqcPrivate5_Orders R) (hShort : P.steps.length < clock+154) : read m raw q s d π h a = 0 := by
      cases hs : family π h a with
      | none => simp only [read,cvqcPrivate5_stoppedCell,hs,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
      | some A =>
        simp only [read,cvqcPrivate5_stoppedCell,hs]
        have hZero := OriginalForestActualFamily.highCell_eq_zero_of_short
          (R := cvqcPrivate5_actualRun R hJobs hLength targetOrder otherOrder π a) (P := P) (beforeCCZ := beforeCCZ)
          (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
          spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d hShort
        simp only [hZero,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
    have hNonneg (m : cvqcPrivate5_Pick) (raw : Path P clock cvqcPrivate5_Rounds) (q : cvqcPrivate5_Mask v) (s : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (d : OriginalDecoderPauliTape v)
        (π : cvqcPrivate5_Code v) (h : H π) (a : cvqcPrivate5_Orders R) : 0 ≤ read m raw q s d π h a := by
      cases hs : family π h a with
      | none => simp only [read,cvqcPrivate5_stoppedCell,hs,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero,le_refl]
      | some A =>
        simp only [read,cvqcPrivate5_stoppedCell,hs]
        refine Finset.sum_nonneg fun y _ => ?_
        have hPos := OriginalForestActualFamily.highCell_nonneg
          (R := cvqcPrivate5_actualRun R hJobs hLength targetOrder otherOrder π a) (P := P) (beforeCCZ := beforeCCZ)
          (place := B.place) (orders := fun i g => targetOrder (i,g)) (slots := slots)
          spec state.member j node A (R.rootAt j).layout state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d y
        exact hPos
    have hChart (i : cvqcPrivate5_Roots R) : (R.originalCCZReplayBlock B hJobs i).place = (R.rootAt i).layout.place :=
      (R.originalCCZReplayBlock B hJobs i).place_eq_of_roster (R.rootAt i).layout
        ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt i).jobsEq)).trans (hRoster.trans (R.rootAt i).rosterEq.symm))
    have hPoint (m : cvqcPrivate5_Pick) (raw : Path P clock cvqcPrivate5_Rounds) (q : cvqcPrivate5_Mask v) (s : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (d : OriginalDecoderPauliTape v)
        (π : cvqcPrivate5_Code v) (h : H π) (f : Fin (R.nodes-(k+1)) → cvqcPrivate5_Pick) :
        (Fintype.card cvqcPrivate5_Pick : ℝ)⁻¹ * ∑ o : cvqcPrivate5_Pick, read m raw q s d π h (K.symm (recover π h,o,f)) ≤
          if originalNodeHighUnchecked v split bad q s d π then
            (Fintype.card cvqcPrivate5_Pick : ℝ)⁻¹ * R.originalCCZForestLiteralHighCharge B hJobs hRoster fresh hFresh
              split tracks (beforeCCZ.rounds (commonInput lam C)) g r cap j node state blank m raw q s d
          else 0 := by
      let S := cvqcPrivate5_codeRun R π
      let a (o : cvqcPrivate5_Pick) := K.symm (recover π h,o,f)
      let tape (o : cvqcPrivate5_Pick) := originalForestCommonOrderWord R hJobs targetOrder otherOrder (a o)
      let lengths (o : cvqcPrivate5_Pick) := cvqcPrivate5_wordLength R hJobs hLength targetOrder otherOrder (a o)
      let members := currentMember R state.member j node m
      have hRet' (i : cvqcPrivate5_Roots R) : (R.rootAt i).layout.TreeResidueSupported (members i)
          (R.originalCCZTreePrefix k i) (state.retired i) :=
        R.originalCCZForestResidue_of_pastMembers k state.member members (currentMember_past R state.member j node m) i _ (hRet i)
      have hRetReplay (i : cvqcPrivate5_Roots R) : (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (members i)
          (R.originalCCZTreePrefix k i) (state.retired i) := by
        simpa only [TreeResidueSupported,RetiredAgree,hChart i] using hRet' i
      have hSlots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) k state.member members
        (currentMember_past R state.member j node m)
      have hBlank' : SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members))) blank := by
        rw [← hSlots]
        exact hBlankCut
      have hξ := R.originalCCZForestExterior_at B hJobs hRoster fresh hFresh k cut.le members state.retired blank hRetReplay hBlank'
      let Q := (R.rootAt j).layout
      let Q' := R.originalCCZReplayBlock B hJobs j
      have hBank : Q'.fullBankPlace node (members j) = Q.fullBankPlace node (members j) := by
        unfold fullBankPlace
        rw [hChart j]
      have hActive : Q'.originalNodeDecoderActivePlace node (members j) = Q.originalNodeDecoderActivePlace node (members j) := by
        unfold originalNodeDecoderActivePlace
        rw [hChart j]
      have ⟨hApart,hAll⟩ := R.originalCCZForestPlaceOn_cut B hJobs hRoster fresh hFresh members j node
      have ⟨hNext,hRetired⟩ := R.originalCCZForestPlaceOn_next B hJobs hRoster fresh hFresh members j node
      rw [hBank] at hApart hAll
      rw [hActive] at hNext
      rw [hChart j] at hRetired
      have hC (o : cvqcPrivate5_Pick) (i : Fin 14) (t : Fin 3) :=
        originalCCZForestDecodedOrderWord_current R hJobs j node (recover π h) o f targetOrder otherOrder i t
      have hA (o o' : cvqcPrivate5_Pick) (i : cvqcPrivate5_Roots R) (n : CCZTreeNode (cvqcPrivate5_D lam C)) (u : CCZPreparedAuxJob) (hn : (i,n) ≠ (j,node)) :=
        originalCCZForestDecodedOrderWord_aux R hJobs j node (recover π h) o o' f targetOrder otherOrder i n u hn
      have hBound := originalForestActualHighByOrder_le S B.place (fun i g => targetOrder (i,g)) slots spec state.member j node
        tape lengths (fun o => family π h (a o)) state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d geom bad
        hC hA (hClear π h) hBad hRet' hBlank (fun i => by
          rw [show (S.rootAt i).layout.place = (R.rootAt i).layout.place from rfl,← hChart i]
          exact hFresh i)
        (fun i a u => congrArg (fun e : CCZTreePacket (cvqcPrivate5_D lam C) × Fin (3*7^v) ↪ Fin (Pprep lam C).n => e (a,u)) (hChart i))
        (fun _ _ => rfl)
        hξ hApart hAll hNext hRetired
      have hCell (o : cvqcPrivate5_Pick) : read m raw q s d π h (a o) =
          ∑ y, (originalForestActualHighByOrder S B.place (fun i g => targetOrder (i,g)) slots spec state.member j node
            tape lengths (fun c => family π h (a c)) state.prior state.operator (clear π h) fresh state.retired blank leaf raw m q s d o y).re := by
        unfold read
        cases hs : family π h (a o) with
        | none => simp only [cvqcPrivate5_stoppedCell,originalForestActualHighByOrder,hs]
        | some A => simp only [cvqcPrivate5_stoppedCell,originalForestActualHighByOrder,hs]; rfl
      change _ * (∑ o : cvqcPrivate5_Pick, read m raw q s d π h (a o)) ≤ _
      simp only [hCell,NativeCCZRun.originalCCZForestLiteralHighCharge]
      exact hBound
    exact R.originalCCZForestHighPrefixMass_le B hJobs hRoster fresh hFresh split tracks (beforeCCZ.rounds (commonInput lam C))
      g r cap j node state blank bad H recover weight actualWeight read (fun π => (hWeight π).1) (fun π => (hWeight π).2)
      hDom hNonneg hEmpty hPoint

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonStages


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate6_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate6_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate6_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate6_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate6_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate6_Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate6_Roots R → Fin (14^d) → Bool
private abbrev cvqcPrivate6_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate6_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate6_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate6_Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate6_V lam C) ↪ Fin ambient

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) (Pprep lam C).n)
variable (place : PreparedRosterAddress (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate6_Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : cvqcPrivate6_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (code : Equiv.Perm (Positions (cvqcPrivate6_V lam C))) (orderWord : List Bool) (hLength : orderWord.length = R.roster.length)
private abbrev cvqcPrivate6_T := R.withSecrets code orderWord hLength
private abbrev cvqcPrivate6_start := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate6_Visible (k : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate6_V lam C) P (cvqcPrivate6_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))) k
private abbrev cvqcPrivate6_commonAt (k : ℕ) (p : cvqcPrivate6_Visible (beforeCCZ := beforeCCZ) (P := P) (lam := lam) (C := C) k) :=
  R.originalCCZForestVisibleState split tracks (cvqcPrivate6_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf initial k p
private abbrev cvqcPrivate6_actualInitial : (cvqcPrivate6_T R code orderWord hLength).OriginalCCZForestVisibleState P := initial.rebase (T := cvqcPrivate6_T R code orderWord hLength) rfl
private abbrev cvqcPrivate6_Actual (member : cvqcPrivate6_Roots R → CCZPublicMembers (cvqcPrivate6_D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    (cvqcPrivate6_T R code orderWord hLength) place order slots member k
variable (startFamily : Option (cvqcPrivate6_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (bank := bank)
  (retained := retained) (offset := offset) (split := split) (tracks := tracks) R place order slots code orderWord hLength initial.member 0))

/-- Read the genuine actual prefix family at the common visible
physical cut without identifying its recorded verifier transcript with
any other private tape's recorded transcript. -/
def originalForestActualFamily_on_common
    (k : ℕ) (p : cvqcPrivate6_Visible (beforeCCZ := beforeCCZ) (P := P) (lam := lam) (C := C) k) :
    Option (cvqcPrivate6_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (bank := bank)
      (retained := retained) (offset := offset) (split := split) (tracks := tracks) R place order slots code orderWord hLength
      (cvqcPrivate6_commonAt (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial k p).member k) :=
  let S := cvqcPrivate6_T R code orderWord hLength
  let startState := cvqcPrivate6_actualInitial R initial code orderWord hLength
  let onRun := originalForestActualPrefix (R := S) spec startState leaf startFamily k p
  let e := R.originalCCZForestVisibleState_withSecrets code orderWord hLength split tracks (cvqcPrivate6_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf initial k p
  let h := congrArg (fun t : S.OriginalCCZForestVisibleState P => t.member) e.symm
  onRun.map (cast (congrArg (fun m => cvqcPrivate6_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    R place order slots code orderWord hLength m k) h))

/-- The actual stopped read may be evaluated on the common visible
operator, residue and transcript clock with its transported clear row. -/
theorem originalForestActualStopped_on_common
    (fresh : cvqcPrivate6_Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (H : Type) (base : H → cvqcPrivate6_Clear R) (fallback : RegisterBasis (cvqcPrivate6_V lam C) 3 → ℂ)
    (j : cvqcPrivate6_Roots R) (node : CCZTreeNode (cvqcPrivate6_D lam C))
    (p : cvqcPrivate6_Visible (beforeCCZ := beforeCCZ) (P := P) (lam := lam) (C := C) (R.literalForestNodeEquiv (j,node)).val)
    (z : NativeCCZRun.OriginalCCZForestHiddenPrefix (R := cvqcPrivate6_T R code orderWord hLength) split tracks (cvqcPrivate6_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C))
      leaf (cvqcPrivate6_actualInitial R initial code orderWord hLength) code H (R.literalForestNodeEquiv (j,node)).val p) :
    let S := cvqcPrivate6_T R code orderWord hLength
    let startup := cvqcPrivate6_actualInitial R initial code orderWord hLength
    let k := (R.literalForestNodeEquiv (j,node)).val
    let state := cvqcPrivate6_commonAt (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R leaf initial k p
    let clear := NativeCCZRun.originalCCZForestHiddenClear (R := S) split tracks (cvqcPrivate6_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf startup code H base fallback k p z
    originalForestActualStopped (R := S) spec leaf startup startFamily fresh blank H base fallback k p z =
      originalForestActualStoppedOn (R := S) spec state.member j node
        (originalForestActualFamily_on_common R place order slots spec leaf initial code orderWord hLength startFamily k p)
        state.prior state.operator clear fresh state.retired blank leaf := by
  intro S startup k state clear
  have hStop := originalForestActualStopped_at (R := S) spec leaf startup startFamily fresh blank H base fallback j node p z
  dsimp only at hStop
  refine hStop.trans ?_
  let actual := S.originalCCZForestVisibleState split tracks (cvqcPrivate6_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf startup k p
  have hState : state.rebase (T := S) rfl = actual :=
    R.originalCCZForestVisibleState_withSecrets code orderWord hLength split tracks (cvqcPrivate6_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf initial k p
  let K (m : cvqcPrivate6_Roots R → CCZPublicMembers (cvqcPrivate6_D lam C)) :=
    cvqcPrivate6_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (bank := bank) (retained := retained)
      (offset := offset) (split := split) (tracks := tracks) R place order slots code orderWord hLength m k
  have hTransport (s : S.OriginalCCZForestVisibleState P) (hs : state.rebase (T := S) rfl = s) (A : Option (K s.member)) :
      originalForestActualStoppedOn (R := S) spec s.member j node A s.prior s.operator clear fresh s.retired blank leaf =
        originalForestActualStoppedOn (R := S) spec state.member j node (A.map (cast (congrArg K (congrArg
          (fun t : S.OriginalCCZForestVisibleState P => t.member) hs.symm)))) state.prior state.operator clear fresh state.retired blank leaf := by
    subst s
    cases A <;> rfl
  exact hTransport actual hState (originalForestActualPrefix (R := S) spec startup leaf startFamily k p)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadFamilyTelescope


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix ComplexOrder

noncomputable section

universe u

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate7_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate7_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate7_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate7_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate7_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate7_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate7_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate7_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate7_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate7_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate7_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate7_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} (P : Prover)
variable (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) (Pprep lam C).n)

private abbrev cvqcPrivate7_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate7_Family (m : cvqcPrivate7_Roots R → CCZPublicMembers (cvqcPrivate7_D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (cvqcPrivate7_start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
private abbrev cvqcPrivate7_Visible := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate7_V lam C) P (cvqcPrivate7_start beforeCCZ lam C))
private abbrev cvqcPrivate7_Leaf := cvqcPrivate7_Roots R → Fin (14^cvqcPrivate7_D lam C) → Bool
private abbrev cvqcPrivate7_Clear := cvqcPrivate7_Roots R → MagicSource (cvqcPrivate7_D lam C) → RegisterBasis (cvqcPrivate7_V lam C) 3 → ℂ
private abbrev cvqcPrivate7_rank (j : cvqcPrivate7_Roots R) (node : CCZTreeNode (cvqcPrivate7_D lam C)) := (R.literalForestNodeEquiv (j,node)).val

variable (place : PreparedRosterAddress (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate7_Slots lam C)

variable {P R place orders slots}

private abbrev cvqcPrivate7_Actual (member : cvqcPrivate7_Roots R → CCZPublicMembers (cvqcPrivate7_D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks)
    (prior := prior) (bank := bank) (retained := retained) (offset := offset) R place orders slots member k
private abbrev cvqcPrivate7_Runtime := OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C)

variable (spec : cvqcPrivate7_Runtime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : cvqcPrivate7_Roots R → CCZPublicMembers (cvqcPrivate7_D lam C)) (j : cvqcPrivate7_Roots R) (node : CCZTreeNode (cvqcPrivate7_D lam C))
variable (A : cvqcPrivate7_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
  member (cvqcPrivate7_rank R j node))
variable (a : Path P (cvqcPrivate7_start beforeCCZ lam C+(cvqcPrivate7_rank R j node)*cvqcPrivate7_Rounds) cvqcPrivate7_Rounds) (m : cvqcPrivate7_Pick)

private abbrev cvqcPrivate7_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate7_Order := Fin 14 → Fin 3 → Bool

private theorem cvqcPrivate7_hiddenWeight_factor {v depth ambient st gates reports cap : ℕ} {P : Prover}
    (R : NativeCCZRun v depth ambient) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (leaf : cvqcPrivate7_Roots R → Fin (14^depth) → Bool) (initial : R.OriginalCCZForestVisibleState P)
    (H : Type) (base : H → cvqcPrivate7_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (weight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ) (k : ℕ)
    (p : OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P st) k)
    (z : R.OriginalCCZForestHiddenPrefix split tracks st gates reports cap leaf initial R.π H k p) :
    R.originalCCZForestHiddenWeight split tracks st gates reports cap leaf initial H base weight fallback k p z =
      weight (R.originalCCZForestHiddenInitial split tracks st gates reports cap leaf initial H k p z) *
        R.originalCCZForestHiddenWeight split tracks st gates reports cap leaf initial H base (fun _ => 1) fallback k p z := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    simp only [NativeCCZRun.originalCCZForestHiddenWeight,NativeCCZRun.originalCCZForestHiddenInitial,mul_one]
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · simp only [NativeCCZRun.originalCCZForestHiddenWeight,NativeCCZRun.originalCCZForestHiddenInitial,dif_pos hk,ih p z.1,mul_assoc]
    · simp only [NativeCCZRun.originalCCZForestHiddenWeight,dif_neg hk,mul_zero]

private theorem cvqcPrivate7_sum_source_product {H I : Type*} [Fintype H] [Fintype I]
    (src : I → H) (weight : I → ℝ) (read : H → I → ℝ) :
    (∑ b : H, ∑ a : I, (if src a = b then weight a else 0) * read b a) = ∑ a : I, weight a * read (src a) a := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem (src a) (Finset.mem_univ _) (fun b _ h => by rw [if_neg (Ne.symm h),zero_mul]),if_pos rfl]

private theorem cvqcPrivate7_sum_type_comm {H I : Type*} [Fintype H] [Fintype I] (f : H → I → ℝ) :
    (∑ h : H, ∑ i : I, f h i) = ∑ i : I, ∑ h : H, f h i := Finset.sum_comm

private theorem cvqcPrivate7_sum_range_comm {H : Type*} [Fintype H] (n : ℕ) (f : H → ℕ → ℝ) :
    (∑ h : H, ∑ i ∈ Finset.range n, f h i) = ∑ i ∈ Finset.range n, ∑ h : H, f h i := Finset.sum_comm

/-- The actual pad-family read is real and nonnegative on every pure
original input and vanishes at missing boundaries. -/
theorem originalForestActualReadOn_positive
    (k : ℕ) (members : cvqcPrivate7_Roots R → CCZPublicMembers (cvqcPrivate7_D lam C))
    (family : Option (cvqcPrivate7_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) members k))
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : cvqcPrivate7_Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate7_V lam C) ↪ Fin (Pprep lam C).n)
    (retired : cvqcPrivate7_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (o : Qubits (compiledTargetCircuit lam C).outW.length) :
    let out := originalForestActualReadOn k members family G clear fresh retired blank o
    0 ≤ out.re ∧ out = (out.re : ℂ) := by
  intro out
  cases family with
  | none => exact ⟨le_rfl,rfl⟩
  | some A =>
    let Tape := R.originalCCZForestSlots lam C k members → Pad (Positions (cvqcPrivate7_V lam C))
    letI : Fintype Tape := Fintype.ofFinite _
    let clock := cvqcPrivate7_start beforeCCZ lam C+k*cvqcPrivate7_Rounds
    let remain := prior.rounds (commonInput lam C)-clock+(targetReadRounds lam C).length
    let input (t : Tape) := G *ᵥ R.originalCCZForestPureKet (A.family.witness t).layout A.family.originalJobs k members
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear (occupiedPadValue t) orders fresh retired blank
    let reads (t : Tape) := nativeAcceptedOutputLinear P (A.family.witness t).next (protocolOriginalForestTargetOutput (A.family.witness t))
      clock remain (A.family.witness t).prior (amplitudeDensity (input t))
    let row (t : Tape) := reads t o
    have hRow (t : Tape) : 0 ≤ (row t).re ∧ row t = ((row t).re : ℂ) :=
      (nativeAcceptedOutputLinear_positive P (A.family.witness t).next (protocolOriginalForestTargetOutput (A.family.witness t))
        clock remain (A.family.witness t).prior (amplitudeDensity (input t)) (Matrix.posSemidef_vecMulVec_self_star _)).1 o
    have hOut : out = (Fintype.card Tape : ℂ)⁻¹ * ∑ t, row t := by
      change ((Fintype.card Tape : ℂ)⁻¹ • ∑ t : Tape, reads t) o = _
      simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,row]
    have hSum : (∑ t : Tape, row t) = ((∑ t : Tape, (row t).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun t _ => (hRow t).2
    rw [hOut,hSum,← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re]
    exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => (hRow t).1),rfl⟩

/-- The exact fixed-tape telescope with a different genuine original
post-decoration family at each startup hidden sample. Each later
strict history reads exactly the family of its own startup label. -/
theorem originalForestActualRead_decompose_family
    (leaf : cvqcPrivate7_Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (H : Type) [Fintype H]
    (initial : H → Option (cvqcPrivate7_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (hStart : splitState.prior.length = cvqcPrivate7_start beforeCCZ lam C)
    (hClock : cvqcPrivate7_start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate7_V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (base : H → cvqcPrivate7_Clear R) (fallback : RegisterBasis (cvqcPrivate7_V lam C) 3 → ℂ)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h)) (hFallback : nativePlainMass fallback = 1)
    (hFresh : ∀ i : cvqcPrivate7_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hBlank : ∀ i : cvqcPrivate7_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (hRet : ∀ i : cvqcPrivate7_Roots R, (R.rootAt i).layout.TreeResidueSupported (splitState.member i) (R.originalCCZTreePrefix 0 i) (splitState.retired i))
    (initialWeight : H → ℝ) (o : Qubits (compiledTargetCircuit lam C).outW.length) :
    let st := cvqcPrivate7_start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let VCell (k : ℕ) := OriginalCCZVisibleCell (cvqcPrivate7_V lam C) P st k
    let Prefix := OriginalCCZVisiblePrefix VCell
    let Hidden (k : ℕ) (p : Prefix k) := R.OriginalCCZForestHiddenPrefix split tracks st g r cap leaf splitState R.π H k p
    let source (k : ℕ) (p : Prefix k) := R.originalCCZForestHiddenInitial split tracks st g r cap leaf splitState H k p
    let weight (k : ℕ) (p : Prefix k) (z : Hidden k p) :=
      if R.originalCCZForestHiddenCompatible split tracks st g r cap leaf splitState H (originalForestPrivateOrder (R := R)) k p z
      then R.originalCCZForestHiddenWeight split tracks st g r cap leaf splitState H base initialWeight fallback k p z else 0
    let read (b : H) := originalForestActualRead spec leaf splitState (initial b) fresh blank H base fallback
    let stopped (b : H) := originalForestActualStopped spec leaf splitState (initial b) fresh blank H base fallback
    (∑ h : H, initialWeight h * (read h 0 () h o).re) =
      (∑ k ∈ Finset.range R.nodes, ∑ p : Prefix k, ∑ z : Hidden k p,
        weight k p z * (stopped (source k p z) k p z o).re) +
      ∑ p : Prefix R.nodes, ∑ z : Hidden R.nodes p, weight R.nodes p z * (read (source R.nodes p z) R.nodes p z o).re := by
  intro st g r cap VCell Prefix Hidden source weight read stopped
  let initialAt (b h : H) := if h = b then initialWeight h else 0
  let eligible (k : ℕ) (p : Prefix k) (z : Hidden k p) :=
    R.originalCCZForestHiddenCompatible split tracks st g r cap leaf splitState H (originalForestPrivateOrder (R := R)) k p z
  let weightAt (b : H) (k : ℕ) (p : Prefix k) (z : Hidden k p) :=
    if eligible k p z then
      R.originalCCZForestHiddenWeight split tracks st g r cap leaf splitState H base (initialAt b) fallback k p z else 0
  have hWeight (b : H) (k : ℕ) (p : Prefix k) (z : Hidden k p) :
      weightAt b k p z = if source k p z = b then weight k p z else 0 := by
    have hb := cvqcPrivate7_hiddenWeight_factor R split tracks leaf splitState H base (initialAt b) fallback k p z
    have ha := cvqcPrivate7_hiddenWeight_factor R split tracks leaf splitState H base initialWeight fallback k p z
    change _ = initialAt b (source k p z) * _ at hb
    change _ = initialWeight (source k p z) * _ at ha
    by_cases hs : source k p z = b
    · have hInitial : initialAt b (source k p z) = initialWeight (source k p z) := if_pos hs
      simp only [weightAt,weight,eligible,if_pos hs,hb,ha,hInitial]
    · have hInitial : initialAt b (source k p z) = 0 := if_neg hs
      simp only [weightAt,if_neg hs,hb,hInitial,zero_mul,ite_self]
  have hFold (b : H) := originalForestActualRead_decompose spec leaf splitState (initial b) hStart hClock fresh blank H base fallback
    hBase hFallback hFresh hBlank hRet (initialAt b) o
  have hStartSum : (∑ b, ∑ h, initialAt b h * (read b 0 () h o).re) =
      ∑ h, initialWeight h * (read h 0 () h o).re :=
    cvqcPrivate7_sum_source_product id initialWeight (fun b h => (read b 0 () h o).re)
  have hStops : (∑ b, ∑ k ∈ Finset.range R.nodes, ∑ p : Prefix k, ∑ z : Hidden k p,
      weightAt b k p z * (stopped b k p z o).re) =
      ∑ k ∈ Finset.range R.nodes, ∑ p : Prefix k, ∑ z : Hidden k p,
        weight k p z * (stopped (source k p z) k p z o).re := by
    refine (cvqcPrivate7_sum_range_comm R.nodes (fun b k => ∑ p : Prefix k, ∑ z : Hidden k p,
      weightAt b k p z * (stopped b k p z o).re)).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (cvqcPrivate7_sum_type_comm (fun b (p : Prefix k) => ∑ z : Hidden k p, weightAt b k p z * (stopped b k p z o).re)).trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hWeight]
    exact cvqcPrivate7_sum_source_product (source k p) (weight k p) (fun b z => (stopped b k p z o).re)
  have hTerminal : (∑ b, ∑ p : Prefix R.nodes, ∑ z : Hidden R.nodes p, weightAt b R.nodes p z * (read b R.nodes p z o).re) =
      ∑ p : Prefix R.nodes, ∑ z : Hidden R.nodes p, weight R.nodes p z * (read (source R.nodes p z) R.nodes p z o).re := by
    refine (cvqcPrivate7_sum_type_comm (fun b (p : Prefix R.nodes) => ∑ z : Hidden R.nodes p,
      weightAt b R.nodes p z * (read b R.nodes p z o).re)).trans ?_
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hWeight]
    exact cvqcPrivate7_sum_source_product (source R.nodes p) (weight R.nodes p) (fun b z => (read b R.nodes p z o).re)
  refine hStartSum.symm.trans ((Finset.sum_congr rfl fun b _ => hFold b).trans ?_)
  exact Finset.sum_add_distrib.trans (congrArg₂ (· + ·) hStops hTerminal)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonTelescope


set_option autoImplicit false
set_option maxHeartbeats 150000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate8_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate8_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate8_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate8_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate8_Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate8_Roots R → Fin (14^d) → Bool
private abbrev cvqcPrivate8_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate8_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate8_Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate8_V lam C) ↪ Fin ambient
private abbrev cvqcPrivate8_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate8_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate8_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate8_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate8_Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → cvqcPrivate8_Pick
private abbrev cvqcPrivate8_Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool
private abbrev cvqcPrivate8_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev cvqcPrivate8_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate8_Prefix (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate8_V lam C) P (cvqcPrivate8_start beforeCCZ lam C))

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (Pprep lam C).n)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)

/-- The run at the actual original private code, CCZ orders, and target
orders on the common placed graph and forest. -/
abbrev originalForestCoupledRun (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C) :=
  R.withSecrets π (originalForestCommonOrderWord R hJobs s other a) (List.length_ofFn.trans hLength)

variable (place : PreparedRosterAddress (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (slots : cvqcPrivate8_Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : cvqcPrivate8_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (fresh : cvqcPrivate8_Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (fallback : RegisterBasis (cvqcPrivate8_V lam C) 3 → ℂ)
variable (H : cvqcPrivate8_Code (cvqcPrivate8_V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → cvqcPrivate8_Clear R) (weight : ∀ π, H π → ℝ)

/-- Each coupled startup label selects a genuine optional original
post-decoration family for every actual key. -/
abbrev OriginalForestCoupledFamilies :=
  ∀ (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C), H π → Option
    (OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      (originalForestCoupledRun R hJobs hLength other π a s) place (fun i g => s (i,g)) slots initial.member 0)

variable (family : OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R hJobs hLength other place slots initial H)

/-- The common visible startup state placed on one actual private run. -/
abbrev originalForestCoupledInitial (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C) :=
  initial.rebase (T := originalForestCoupledRun R hJobs hLength other π a s) rfl

/-- The strict original hidden histories at a visible prefix and private key. -/
abbrev originalForestCoupledHidden (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C)
    (k : ℕ) (p : cvqcPrivate8_Prefix beforeCCZ lam C P k) :=
  let T := originalForestCoupledRun R hJobs hLength other π a s
  T.OriginalCCZForestHiddenPrefix split tracks (cvqcPrivate8_start beforeCCZ lam C) (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf (originalForestCoupledInitial R hJobs hLength other initial π a s) π (H π) k p

/-- The original startup label of a strict hidden history. -/
abbrev originalForestCoupledSource (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C)
    (k : ℕ) (p : cvqcPrivate8_Prefix beforeCCZ lam C P k) (z : originalForestCoupledHidden (Vfy := Vfy) (split := split) (tracks := tracks)
      R hJobs hLength other leaf initial H π a s k p) :=
  let T := originalForestCoupledRun R hJobs hLength other π a s
  T.originalCCZForestHiddenInitial split tracks (cvqcPrivate8_start beforeCCZ lam C) (protocolFourGateSlots lam C)
    (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf (originalForestCoupledInitial R hJobs hLength other initial π a s) (H π) k p z

/-- The low history weight, restricted to compatible disclosed orders. -/
def originalForestCoupledGuardedWeight (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C)
    (k : ℕ) (p : cvqcPrivate8_Prefix beforeCCZ lam C P k) (z : originalForestCoupledHidden (Vfy := Vfy) (split := split) (tracks := tracks)
      R hJobs hLength other leaf initial H π a s k p) :=
  let T := originalForestCoupledRun R hJobs hLength other π a s
  let initial' := originalForestCoupledInitial R hJobs hLength other initial π a s
  let st := cvqcPrivate8_start beforeCCZ lam C
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let cap := Vfy.msgBound (commonInput lam C)
  if T.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' (H π)
      (originalForestPrivateOrder (R := T)) k p z then
    T.originalCCZForestHiddenWeight split tracks st g r cap leaf initial' (H π) (base π) (weight π) fallback k p z
  else 0

/-- The exact per-key read immediately after the original four-code
decoration stage, with the coupled startup weights. -/
def originalForestCoupledKeyRead (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C) (o : cvqcPrivate8_Output lam C) : ℝ :=
  ∑ h : H π, weight π h * (originalForestActualRead (R := originalForestCoupledRun R hJobs hLength other π a s) (place := place) (orders := fun i g => s (i,g)) (slots := slots) spec leaf (originalForestCoupledInitial R hJobs hLength other initial π a s)
    (family π a s h) fresh blank (H π) (base π) fallback 0 () h o).re

/-- A stopped summand of the exact per-key original chronological fold. -/
def originalForestCoupledKeyStopped (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C)
    (k : ℕ) (p : cvqcPrivate8_Prefix beforeCCZ lam C P k) (o : cvqcPrivate8_Output lam C) : ℝ :=
  ∑ z : originalForestCoupledHidden (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial H π a s k p,
    originalForestCoupledGuardedWeight (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial fallback H base weight π a s k p z *
    (originalForestActualStopped (R := originalForestCoupledRun R hJobs hLength other π a s) (place := place) (orders := fun i g => s (i,g)) (slots := slots) spec leaf (originalForestCoupledInitial R hJobs hLength other initial π a s)
      (family π a s (originalForestCoupledSource (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial H π a s k p z))
      fresh blank (H π) (base π) fallback k p z o).re

/-- A terminal summand of the exact per-key original chronological fold. -/
def originalForestCoupledKeyTerminal (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C)
    (p : cvqcPrivate8_Prefix beforeCCZ lam C P R.nodes) (o : cvqcPrivate8_Output lam C) : ℝ :=
  ∑ z : originalForestCoupledHidden (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial H π a s R.nodes p,
    originalForestCoupledGuardedWeight (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial fallback H base weight π a s R.nodes p z *
    (originalForestActualRead (R := originalForestCoupledRun R hJobs hLength other π a s) (place := place) (orders := fun i g => s (i,g)) (slots := slots) spec leaf (originalForestCoupledInitial R hJobs hLength other initial π a s)
      (family π a s (originalForestCoupledSource (Vfy := Vfy) (split := split) (tracks := tracks) R hJobs hLength other leaf initial H π a s R.nodes p z))
      fresh blank (H π) (base π) fallback R.nodes p z o).re

/-- The independent private target-order, code, and chronological
CCZ-order average. -/
def originalForestCoupledMean (f : cvqcPrivate8_Code (cvqcPrivate8_V lam C) → cvqcPrivate8_Control R → cvqcPrivate8_Target lam C → ℝ) : ℝ :=
  (Fintype.card (cvqcPrivate8_Target lam C) : ℝ)⁻¹ * ∑ s : cvqcPrivate8_Target lam C,
    (Fintype.card (cvqcPrivate8_Code (cvqcPrivate8_V lam C)) : ℝ)⁻¹ * ∑ π : cvqcPrivate8_Code (cvqcPrivate8_V lam C),
      (Fintype.card (cvqcPrivate8_Control R) : ℝ)⁻¹ * ∑ a : cvqcPrivate8_Control R, f π a s

/-- The uniform private-key mean of the coupled original startup read. -/
def originalForestCoupledRead (o : cvqcPrivate8_Output lam C) : ℂ :=
  (originalForestCoupledMean R (fun π a s =>
    originalForestCoupledKeyRead R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s o) : ℝ)

/-- The stopped original read at a fixed visible prefix, averaged over
the original independent private keys. -/
def originalForestCoupledStopped (k : ℕ) (p : cvqcPrivate8_Prefix beforeCCZ lam C P k) (o : cvqcPrivate8_Output lam C) : ℝ :=
  originalForestCoupledMean R (fun π a s =>
    originalForestCoupledKeyStopped R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s k p o)

/-- The common original terminal read before summing visible prefixes. -/
def originalForestCoupledTerminal (p : cvqcPrivate8_Prefix beforeCCZ lam C P R.nodes) (o : cvqcPrivate8_Output lam C) : ℝ :=
  originalForestCoupledMean R (fun π a s =>
    originalForestCoupledKeyTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s p o)


private theorem cvqcPrivate8_coupledMean_add (f g : cvqcPrivate8_Code (cvqcPrivate8_V lam C) → cvqcPrivate8_Control R → cvqcPrivate8_Target lam C → ℝ) :
    originalForestCoupledMean R (fun π a s => f π a s + g π a s) =
      originalForestCoupledMean R f + originalForestCoupledMean R g := by
  simp only [originalForestCoupledMean, Finset.sum_add_distrib, mul_add]

private theorem cvqcPrivate8_coupledMean_sum {ι : Type*} (t : Finset ι)
    (f : ι → cvqcPrivate8_Code (cvqcPrivate8_V lam C) → cvqcPrivate8_Control R → cvqcPrivate8_Target lam C → ℝ) :
    originalForestCoupledMean R (fun π a s => ∑ i ∈ t, f i π a s) =
      ∑ i ∈ t, originalForestCoupledMean R (f i) := by
  induction t using Finset.induction_on with
  | empty => simp [originalForestCoupledMean]
  | @insert i t hi ih => simp only [Finset.sum_insert hi, cvqcPrivate8_coupledMean_add, ih]

variable (hStart : initial.prior.length = cvqcPrivate8_start beforeCCZ lam C)
variable (hClock : cvqcPrivate8_start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
variable (hBase : ∀ π h, (R.withSecrets π R.orders R.orderLength).OriginalCCZForestClearInvariant leaf 0 (base π h))
variable (hFallback : nativePlainMass fallback = 1)
variable (hFresh : ∀ i : cvqcPrivate8_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
variable (hBlank : ∀ i : cvqcPrivate8_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
variable (hRet : ∀ i : cvqcPrivate8_Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
  (R.originalCCZTreePrefix 0 i) (initial.retired i))

include hStart hClock hBase hFallback hFresh hBlank hRet in
private theorem cvqcPrivate8_coupledKeyRead_decompose (π : cvqcPrivate8_Code (cvqcPrivate8_V lam C)) (a : cvqcPrivate8_Control R) (s : cvqcPrivate8_Target lam C) (o : cvqcPrivate8_Output lam C) :
    originalForestCoupledKeyRead R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s o =
      (∑ k ∈ Finset.range R.nodes, ∑ p : cvqcPrivate8_Prefix beforeCCZ lam C P k,
        originalForestCoupledKeyStopped R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s k p o) +
      (∑ p : cvqcPrivate8_Prefix beforeCCZ lam C P R.nodes,
        originalForestCoupledKeyTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s p o) := by
  let T := originalForestCoupledRun R hJobs hLength other π a s
  let I := originalForestCoupledInitial R hJobs hLength other initial π a s
  have hFold := originalForestActualRead_decompose_family (R := T) spec leaf I (H π)
    (family π a s) hStart hClock fresh blank (base π) fallback (hBase π) hFallback hFresh hBlank hRet (weight π) o
  simp only [originalForestCoupledKeyRead,originalForestCoupledKeyStopped,originalForestCoupledKeyTerminal,
    originalForestCoupledGuardedWeight,originalForestCoupledSource,ite_mul,zero_mul]
  simp only [ite_mul,zero_mul] at hFold
  exact hFold

include hStart hClock hBase hFallback hFresh hBlank hRet in
/-- The uniform private-key mean preserves the exact stopped and terminal
decomposition of the original chronological native read. -/
theorem originalForestCoupledRead_decompose (o : cvqcPrivate8_Output lam C) :
    originalForestCoupledRead R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family o =
      (((∑ k ∈ Finset.range R.nodes, ∑ p : cvqcPrivate8_Prefix beforeCCZ lam C P k,
        originalForestCoupledStopped R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family k p o) +
      (∑ p : cvqcPrivate8_Prefix beforeCCZ lam C P R.nodes,
        originalForestCoupledTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family p o)) : ℝ) := by
  unfold originalForestCoupledRead
  apply congrArg Complex.ofReal
  let f k (p : cvqcPrivate8_Prefix beforeCCZ lam C P k) π a s :=
    originalForestCoupledKeyStopped R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s k p o
  let g (p : cvqcPrivate8_Prefix beforeCCZ lam C P R.nodes) π a s :=
    originalForestCoupledKeyTerminal R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s p o
  have hRead : (fun π a s =>
      originalForestCoupledKeyRead R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family π a s o) =
      (fun π a s => (∑ k ∈ Finset.range R.nodes, ∑ p, f k p π a s) + ∑ p, g p π a s) := by
    funext π a s
    exact cvqcPrivate8_coupledKeyRead_decompose R hJobs hLength other place slots spec leaf initial fresh blank fallback H base weight family
      hStart hClock hBase hFallback hFresh hBlank hRet π a s o
  rw [hRead, cvqcPrivate8_coupledMean_add, cvqcPrivate8_coupledMean_sum, cvqcPrivate8_coupledMean_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  exact cvqcPrivate8_coupledMean_sum R Finset.univ (f k)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestControlAlignment


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation HonestSourceEval
open TriorthogonalCCZ NativeCCZRun CCZGlobalPreparationLayout CCZInjection
open scoped Classical

noncomputable section

private abbrev cvqcPrivate9_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate9_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate9_Order := Fin 14 → Fin 3 → Bool

/-- The actual order word decoded by the native fold instantiates the
uniform chronological order coordinate at every literal forest node. -/
theorem originalForestPrivateOrder_reassembled {lam : ℕ} {C : TargetCircuit}
    {Pprep : ℕ → TargetCircuit → Prover}
    (R : NativeCCZRun (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) (Pprep lam C).n) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (hLength : (protocolPreparationJobs lam C).length = R.roster.length) (π : Equiv.Perm (Positions (cvqcPrivate9_V lam C)))
    (control : Fin R.nodes → cvqcPrivate9_Order) (target : TargetCCZIndex lam C × Fin 3 → Bool)
    (other : OriginalForestTargetOrderOtherJobs lam C → Bool) (k : Fin R.nodes) :
    let table := (originalForestTargetDecodedOrderFields lam C).symm
      ((R.originalCCZForestChronologicalOrders hJobs).symm control,target,other)
    let word := List.ofFn table
    have hw : word.length = R.roster.length := (List.length_ofFn).trans hLength
    let T := R.withSecrets π word hw
    originalForestPrivateOrder (R := T) k.val = control k := by
  intro table word hw T
  let E := originalCCZForestOrderWindow k.isLt
  let decoded := E control
  have hCurrent (i : Fin 14) (g : Fin 3) := originalCCZForestDecodedOrderWindow_current R hJobs k.val k.isLt
    decoded.1 decoded.2.1 decoded.2.2 target other i g
  have hTape : E.symm (decoded.1,decoded.2.1,decoded.2.2) = control := E.symm_apply_apply control
  have hAt : decoded.2.1 = control k := originalCCZForestOrderWindow_current k.isLt control
  let address := R.literalForestNodeEquiv.symm k
  have hk : (T.literalForestNodeEquiv (address.1,address.2)).val = k.val :=
    congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply k)
  refine (congrArg (originalForestPrivateOrder (R := T)) hk.symm).trans
    ((originalForestPrivateOrder_at (R := T) address.1 address.2).trans ?_)
  funext i g
  have h := hCurrent i g
  dsimp only at h
  let lookup (a : Fin R.nodes → cvqcPrivate9_Order) := (List.ofFn ((originalForestTargetDecodedOrderFields lam C).symm
      ((R.originalCCZForestChronologicalOrders hJobs).symm a,target,other))).getD
      (cczUseControlJob (firstNodeJob (R.rootAt (R.literalForestNodeEquiv.symm k).1).before (R.literalForestNodeEquiv.symm k).2) i g)
      false
  change lookup (E.symm (decoded.1,decoded.2.1,decoded.2.2)) = decoded.2.1 i g at h
  change lookup control = control k i g
  exact (congrArg lookup hTape).symm.trans (h.trans (congrArg (fun o : cvqcPrivate9_Order => o i g) hAt))

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCommonCentered


set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate10_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate10_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate10_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate10_Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := cvqcPrivate10_Roots R → Fin (14^depth) → Bool
private abbrev cvqcPrivate10_Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev cvqcPrivate10_Visible (v : ℕ) (P : Prover) (start : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (fresh : cvqcPrivate10_Fresh v lam ambient C)
variable (hFresh : ∀ i : cvqcPrivate10_Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : cvqcPrivate10_Leaf R) (initial : R.OriginalCCZForestVisibleState P) (blank : QState ambient)

private abbrev cvqcPrivate10_geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
private abbrev cvqcPrivate10_visible (k : ℕ) (p : cvqcPrivate10_Visible v P start k) :=
  originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
private abbrev cvqcPrivate10_budget (k : ℕ) (p : cvqcPrivate10_Visible v P start k) :=
  R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial (cvqcPrivate10_geom R B hJobs hRoster fresh hFresh) blank k p
private abbrev cvqcPrivate10_rate : ℝ := (Fintype.card cvqcPrivate10_Pick : ℝ)⁻¹
private abbrev cvqcPrivate10_δ (v : ℕ) : ℝ := (2/3 : ℝ)^(3^v)

/-- Center the common original forest read on its physical reference.
The stopped mass is controlled at every literal node. The terminal
law uses the same reference at the completed original target cut. -/
theorem originalCCZForestCommonAccepted_centered {O : Type*} [Fintype O]
    (M : ℕ) (h : ℝ) (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hRetired : ∀ i : cvqcPrivate10_Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i))
    (hBlank : SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn (cvqcPrivate10_geom R B hJobs hRoster fresh hFresh)
      (R.originalCCZForestSlots lam C 0 initial.member))) blank)
    (stopped : (k : ℕ) → cvqcPrivate10_Visible v P start k → O → ℝ)
    (terminal : cvqcPrivate10_Visible v P start R.nodes → O → ℝ)
    (hStoppedPos : ∀ k < R.nodes, ∀ p o, 0 ≤ stopped k p o)
    (hStopped : ∀ k < R.nodes, ∀ p, (∑ o, stopped k p o) ≤
      if start+k*cvqcPrivate10_Rounds+154 ≤ P.steps.length then
        cvqcPrivate10_rate^k * (cvqcPrivate10_δ v * R.originalCCZForestVisibleBudget P (cvqcPrivate10_geom R B hJobs hRoster fresh hFresh) k
          (R.cvqcPrivate10_visible split tracks start gates reports cap leaf initial k p) blank)
      else 0)
    (hTerminal : ∀ (p : cvqcPrivate10_Visible v P start R.nodes), ∃ q : ℝ, 0 ≤ q ∧ ∃ high : O → ℝ,
      (∀ o, 0 ≤ high o ∧ terminal p o = q * target o + high o) ∧
      (∑ o, high o) ≤ if R.nodes = 0 ∨ start+R.nodes*cvqcPrivate10_Rounds ≤ P.steps.length then
        cvqcPrivate10_rate^R.nodes * (cvqcPrivate10_δ v * R.originalCCZForestVisibleBudget P (cvqcPrivate10_geom R B hJobs hRoster fresh hFresh) R.nodes
          (R.cvqcPrivate10_visible split tracks start gates reports cap leaf initial R.nodes p) blank)
      else 0)
    (hChecks : R.nodes+1 ≤ M) (Y : O → ℂ)
    (hRead : ∀ o, Y o = ((∑ k ∈ Finset.range R.nodes, ∑ p, stopped k p o) + (∑ p, terminal p o) : ℝ)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) ≤
      2 * nativeFactorizableError 0 M (3^v) h *
        R.originalCCZForestVisibleBudget P (cvqcPrivate10_geom R B hJobs hRoster fresh hFresh) 0 initial blank := by
  let charge := cvqcPrivate10_budget R B hJobs hRoster fresh hFresh split tracks start gates reports cap leaf initial blank
  have hStep := R.originalCCZForestHighPrefixBudget_step split tracks start gates reports cap leaf initial blank
    B hJobs hRoster fresh hFresh hRetired hBlank
  have hPos := R.originalCCZForestHighPrefixBudget_nonneg split tracks start gates reports cap leaf initial
    (cvqcPrivate10_geom R B hJobs hRoster fresh hFresh) blank
  have hFirst (k : ℕ) (hk : k < R.nodes) (p : cvqcPrivate10_Visible v P start k) :
      (∑ o, stopped k p o) ≤ cvqcPrivate10_δ v * charge k p := by
    have hb := hStopped k hk p
    by_cases hLen : start+k*cvqcPrivate10_Rounds+154 ≤ P.steps.length
    · have hCut : k ≤ R.nodes ∧ (k = 0 ∨ start+k*cvqcPrivate10_Rounds ≤ P.steps.length) :=
        ⟨hk.le,Or.inr ((Nat.le_add_right _ _).trans hLen)⟩
      simp only [if_pos hLen] at hb
      simpa only [charge,cvqcPrivate10_budget,originalCCZForestHighPrefixBudget,if_pos hCut,cvqcPrivate10_visible,← mul_assoc,mul_comm (cvqcPrivate10_δ v)] using hb
    · exact (hb.trans_eq (if_neg hLen)).trans (mul_nonneg (by positivity) (hPos k p))
  have hLast (p : cvqcPrivate10_Visible v P start R.nodes) : ∃ q : ℝ, 0 ≤ q ∧ ∃ high : O → ℝ,
      (∀ o, 0 ≤ high o ∧ terminal p o = q * target o + high o) ∧
      (∑ o, high o) ≤ cvqcPrivate10_δ v * charge R.nodes p := by
    obtain ⟨q,hq,high,hLaw,hMass⟩ := hTerminal p
    refine ⟨q,hq,high,hLaw,?_⟩
    by_cases hLen : R.nodes = 0 ∨ start+R.nodes*cvqcPrivate10_Rounds ≤ P.steps.length
    · have hCut : R.nodes ≤ R.nodes ∧ (R.nodes = 0 ∨ start+R.nodes*cvqcPrivate10_Rounds ≤ P.steps.length) := ⟨le_rfl,hLen⟩
      simp only [if_pos hLen] at hMass
      simpa only [charge,cvqcPrivate10_budget,originalCCZForestHighPrefixBudget,if_pos hCut,cvqcPrivate10_visible,← mul_assoc,mul_comm (cvqcPrivate10_δ v)] using hMass
    · exact (hMass.trans_eq (if_neg hLen)).trans (mul_nonneg (by positivity) (hPos R.nodes p))
  have hCentered := originalCCZForestAccepted_centered R.nodes (3^v) M h target hTarget hNorm charge stopped terminal
    hStep hStoppedPos hFirst hLast hChecks (hPos 0 ()) Y hRead
  simpa only [charge,cvqcPrivate10_budget,originalCCZForestHighPrefixBudget,Nat.zero_le,eq_self,true_or,true_and,if_true,pow_zero,one_mul,
    originalCCZForestVisibleState] using hCentered

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestStoppedTransport


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate11_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate11_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate11_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate11_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate11_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate11_Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate11_Roots R → Fin (14^d) → Bool
private abbrev cvqcPrivate11_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate11_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate11_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate11_Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate11_V lam C) ↪ Fin ambient
private abbrev cvqcPrivate11_Pick := Fin 14 → Fin 3 → Bool

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate11_V lam C) (cvqcPrivate11_D lam C) (Pprep lam C).n)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (place : PreparedRosterAddress (cvqcPrivate11_V lam C) (cvqcPrivate11_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (slots : cvqcPrivate11_Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : cvqcPrivate11_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (code : Equiv.Perm (Positions (cvqcPrivate11_V lam C)))
variable (control : Fin R.nodes → cvqcPrivate11_Pick) (target : TargetCCZIndex lam C × Fin 3 → Bool)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)

private abbrev cvqcPrivate11_word := originalForestCommonOrderWord R hJobs target other control
include hLength in
private theorem cvqcPrivate11_wordLength : (cvqcPrivate11_word R hJobs control target other).length = R.roster.length := by
  unfold cvqcPrivate11_word originalForestCommonOrderWord
  rw [List.length_ofFn]
  exact hLength
private abbrev cvqcPrivate11_coded := R.withSecrets code R.orders R.orderLength
private abbrev cvqcPrivate11_T := R.withSecrets code (cvqcPrivate11_word R hJobs control target other) (cvqcPrivate11_wordLength R hJobs hLength control target other)
private abbrev cvqcPrivate11_startup := initial.rebase (T := cvqcPrivate11_T R hJobs hLength code control target other) rfl
private abbrev cvqcPrivate11_start := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate11_Visible (k : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate11_V lam C) P (cvqcPrivate11_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))) k
private abbrev cvqcPrivate11_Hidden (S : NativeCCZRun (cvqcPrivate11_V lam C) (cvqcPrivate11_D lam C) (Pprep lam C).n) (leaf : cvqcPrivate11_Leaf S)
    (state : S.OriginalCCZForestVisibleState P) (H : Type) (k : ℕ) (p : cvqcPrivate11_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) (P := P) k) :=
  NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (cvqcPrivate11_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C))
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf state S.π H k p
private abbrev cvqcPrivate11_Actual (member : cvqcPrivate11_Roots R → CCZPublicMembers (cvqcPrivate11_D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    (cvqcPrivate11_T R hJobs hLength code control target other) place (fun i g => target (i,g)) slots member k
variable (H : Type) [Fintype H] (base : H → cvqcPrivate11_Clear R) (weight : H → ℝ)
variable (initialFamily : H → Option (cvqcPrivate11_Actual (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (bank := bank)
    (retained := retained) (offset := offset) (split := split) (tracks := tracks) R hJobs hLength place slots code control target other initial.member 0))
variable (fallback : RegisterBasis (cvqcPrivate11_V lam C) 3 → ℂ) (fresh : cvqcPrivate11_Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (j : cvqcPrivate11_Roots R) (node : CCZTreeNode (cvqcPrivate11_D lam C))
private abbrev cvqcPrivate11_rank := (R.literalForestNodeEquiv (j,node)).val
variable (p : cvqcPrivate11_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) (P := P) (cvqcPrivate11_rank R j node))

/-- At a fixed original code and full order word, the actual stopped
prefix sum transports to the common hidden alphabet, its original
startup families, and its exactly recovered earlier orders. -/
def OriginalForestStoppedPrefixTransportSpec : Prop :=
  let k := cvqcPrivate11_rank R j node
  let st := cvqcPrivate11_start (beforeCCZ := beforeCCZ) (lam := lam) (C := C)
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let cap := Vfy.msgBound (commonInput lam C)
  let A := cvqcPrivate11_coded R code
  let initialCode := initial.rebase (T := A) rfl
  let S := cvqcPrivate11_T R hJobs hLength code control target other
  let initial' := cvqcPrivate11_startup R hJobs hLength initial code control target other
  let state := R.originalCCZForestVisibleState split tracks st g r cap leaf initial k p
  let Common := cvqcPrivate11_Hidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) A leaf initialCode H k p
  let Realized := cvqcPrivate11_Hidden (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) S leaf initial' H k p
  let tape := cvqcPrivate11_word R hJobs control target other
  let tapeLen := cvqcPrivate11_wordLength R hJobs hLength control target other
  let recover (h : Common) (i : Fin k) := (NativeCCZRun.originalNodeSelectedOrderEquiv
    (NativeCCZRun.originalCCZForestHiddenLabels (R := A) split tracks st g r cap leaf initialCode H k p h i)).symm
    (NativeCCZRun.originalCCZForestDisclosedOrders st k p i)
  let localWeight (h : Common)  := A.originalCCZForestHiddenWeight split tracks st g r cap leaf initialCode H base weight fallback k p h
  let localWeight' (h : Realized) := S.originalCCZForestHiddenWeight split tracks st g r cap leaf initial' H base weight fallback k p h
  let _reindex := A.originalCCZForestHiddenReindexOnOrders tape tapeLen split tracks st g r cap leaf initialCode H k
    ((R.literalForestNodeEquiv (j,node)).isLt.le) p
  let family (h : Common) := originalForestActualFamily_on_common R place (fun i g => target (i,g)) slots spec leaf initial code tape tapeLen
    (initialFamily (NativeCCZRun.originalCCZForestHiddenInitial (R := A) split tracks st g r cap leaf initialCode H k p h)) k p
  let clear (h : Common) := NativeCCZRun.originalCCZForestHiddenClear (R := A) split tracks st g r cap leaf initialCode code H base fallback k p h
  let realized (h : Realized) := originalForestActualStopped (R := S) spec leaf initial'
    (initialFamily (NativeCCZRun.originalCCZForestHiddenInitial (R := S) split tracks st g r cap leaf initial' H k p h)) fresh blank H base fallback k p h
  let common (h : Common) := originalForestActualStoppedOn (R := S) spec state.member j node (family h)
    state.prior state.operator (clear h) fresh state.retired blank leaf
  ∀ y : Qubits (compiledTargetCircuit lam C).outW.length,
    (∑ h : Realized, if S.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' H
      (originalForestPrivateOrder (R := S)) k p h then localWeight' h * (realized h y).re else 0) =
    ∑ h : Common, if (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) = recover h
      then localWeight h * (common h y).re else 0

/-- Reindex a fixed tape's actual stopped reads onto the common
visible prefix and the exact earlier chronological order guard. -/
theorem originalForestStoppedPrefixTransport :
    OriginalForestStoppedPrefixTransportSpec R hJobs hLength place slots spec leaf initial code control target other H base weight
      initialFamily fallback fresh blank j node p := by
  delta OriginalForestStoppedPrefixTransportSpec
  intro k st g r cap A initialCode S initial' state Common Realized tape tapeLen recover localWeight localWeight' reindex family clear realized common
    y
  let left (h : Realized) := if S.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' H
    (originalForestPrivateOrder (R := S)) k p h then localWeight' h * (realized h y).re else 0
  let right (h : Common) := if (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) = recover h
    then localWeight h * (common h y).re else 0
  have hOrders : (fun i : Fin k => originalForestPrivateOrder (R := S) i.val) =
      (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) := by
    funext i
    exact originalForestPrivateOrder_reassembled R hJobs hLength code control target other ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩
  have hRow (h : Common) : left (reindex h) = right h := by
    have hVal := A.originalCCZForestHiddenValues_withOrders tape tapeLen split tracks st g r cap leaf initialCode
      H base weight fallback k (R.literalForestNodeEquiv (j,node)).isLt.le p h
    dsimp only at hVal
    have hStartup := A.originalCCZForestHiddenInitial_reindex tape tapeLen split tracks st g r cap leaf initialCode
      H k (R.literalForestNodeEquiv (j,node)).isLt.le p h
    dsimp only at hStartup
    have hCompat := NativeCCZRun.originalCCZForestHiddenCompatible_iff (R := S) split tracks st g r cap leaf initial'
      H (originalForestPrivateOrder (R := S)) k p (reindex h)
    dsimp only at hCompat
    let recoverFrom (labels : Fin k → _) (i : Fin k) :=
      (NativeCCZRun.originalNodeSelectedOrderEquiv (labels i)).symm
        (NativeCCZRun.originalCCZForestDisclosedOrders st k p i)
    have hRecover : recover h = recoverFrom
        (NativeCCZRun.originalCCZForestHiddenLabels (R := S) split tracks st g r cap leaf initial' H k p (reindex h)) :=
      congrArg recoverFrom hVal.2.2
    have hGuard : S.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' H
        (originalForestPrivateOrder (R := S)) k p (reindex h) ↔
        (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) = recover h :=
      hCompat.trans ⟨fun he => hOrders.symm.trans (he.trans hRecover.symm), fun he => hOrders.trans (he.trans hRecover)⟩
    have hStopped := originalForestActualStopped_on_common R place (fun i g => target (i,g)) slots spec leaf initial code tape tapeLen
      (initialFamily (NativeCCZRun.originalCCZForestHiddenInitial (R := S) split tracks st g r cap leaf initial' H k p (reindex h)))
      fresh blank H base fallback j node p (reindex h)
    dsimp only at hStopped
    let commonAtHistory (b : H) (q : cvqcPrivate11_Clear R) := originalForestActualStoppedOn (R := S) spec state.member j node
      (originalForestActualFamily_on_common R place (fun i g => target (i,g)) slots spec leaf initial code tape tapeLen
        (initialFamily b) k p) state.prior state.operator q fresh state.retired blank leaf
    have hStop : realized (reindex h) = common h := hStopped.trans
      (congrArg₂ commonAtHistory hStartup.symm hVal.1.symm)
    have hWeight : localWeight' (reindex h) = localWeight h := hVal.2.1.symm
    by_cases hs : S.originalCCZForestHiddenCompatible split tracks st g r cap leaf initial' H
        (originalForestPrivateOrder (R := S)) k p (reindex h)
    · have hs' : (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) = recover h := hGuard.mp hs
      simp only [left,right,if_pos hs,if_pos hs',hWeight,hStop]
    · have hs' : (fun i : Fin k => control ⟨i.val,i.isLt.trans (R.literalForestNodeEquiv (j,node)).isLt⟩) ≠ recover h := mt hGuard.mpr hs
      simp only [left,right,if_neg hs,if_neg hs']
  change (∑ h : Realized, left h) = ∑ h : Common, right h
  exact (Fintype.sum_equiv reindex right left (fun h => (hRow h).symm)).symm

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStopped


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate12_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate12_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate12_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate12_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate12_Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate12_Roots R → Fin (14^d) → Bool
private abbrev cvqcPrivate12_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate12_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate12_Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate12_V lam C) ↪ Fin ambient
private abbrev cvqcPrivate12_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate12_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate12_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate12_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate12_Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → cvqcPrivate12_Pick
private abbrev cvqcPrivate12_Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool
private abbrev cvqcPrivate12_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev cvqcPrivate12_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate12_Prefix (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate12_V lam C) P (cvqcPrivate12_start beforeCCZ lam C))

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) (Pprep lam C).n)
variable (B : TargetAcceptedLayout (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) (Pprep lam C).n lam C)
variable (hRoster : B.roster = R.roster)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)

variable (slots : cvqcPrivate12_Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : cvqcPrivate12_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (fresh : cvqcPrivate12_Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (fallback : RegisterBasis (cvqcPrivate12_V lam C) 3 → ℂ)
variable (H : cvqcPrivate12_Code (cvqcPrivate12_V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → cvqcPrivate12_Clear R) (weight : ∀ π, H π → ℝ)
variable (family : OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R hJobs hLength other B.place slots initial H)
variable (hFresh : ∀ i : cvqcPrivate12_Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))

private abbrev cvqcPrivate12_g (lam : ℕ) (C : TargetCircuit) := protocolFourGateSlots lam C
private abbrev cvqcPrivate12_r (lam : ℕ) (C : TargetCircuit) := protocolFourReportSlots lam C
private abbrev cvqcPrivate12_cap (Vfy : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := Vfy.msgBound (commonInput lam C)
private abbrev cvqcPrivate12_geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
private abbrev cvqcPrivate12_visible (k : ℕ) (p : cvqcPrivate12_Prefix beforeCCZ lam C P k) :=
  R.originalCCZForestVisibleState split tracks (cvqcPrivate12_start beforeCCZ lam C) (cvqcPrivate12_g lam C) (cvqcPrivate12_r lam C) (cvqcPrivate12_cap Vfy lam C) leaf initial k p
private abbrev cvqcPrivate12_codeRun (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) := R.withSecrets π R.orders R.orderLength
private abbrev cvqcPrivate12_initialCode (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) := initial.rebase (T := cvqcPrivate12_codeRun R π) rfl
private abbrev cvqcPrivate12_Hidden (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) (k : ℕ) (p : cvqcPrivate12_Prefix beforeCCZ lam C P k) :=
  (cvqcPrivate12_codeRun R π).OriginalCCZForestHiddenPrefix split tracks (cvqcPrivate12_start beforeCCZ lam C) (cvqcPrivate12_g lam C) (cvqcPrivate12_r lam C) (cvqcPrivate12_cap Vfy lam C)
    leaf (cvqcPrivate12_initialCode R initial π) π (H π) k p

/-- At each common visible prefix the coupled stopped read is positive
and has the physical high bound of that cut. -/
def OriginalForestCoupledStoppedSpec : Prop :=
  (∀ π, (∀ h, 0 ≤ weight π h) ∧ ∑ h, weight π h ≤ 1) →
  (∀ π h, (cvqcPrivate12_codeRun R π).OriginalCCZForestClearInvariant leaf 0 (base π h)) →
  nativePlainMass fallback = 1 →
  (∀ i : cvqcPrivate12_Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
    (R.originalCCZTreePrefix 0 i) (initial.retired i)) →
  (∀ i : cvqcPrivate12_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
  SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn (cvqcPrivate12_geom R B hRoster hJobs fresh hFresh)
    (R.originalCCZForestSlots lam C 0 initial.member))) blank →
  ∀ (k : ℕ), k < R.nodes → ∀ p : cvqcPrivate12_Prefix beforeCCZ lam C P k,
    let stopped := originalForestCoupledStopped R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family k p
    (∀ o, 0 ≤ stopped o) ∧
    (∑ o, stopped o) ≤
      if cvqcPrivate12_start beforeCCZ lam C+k*cczDistillationNodeRounds+154 ≤ P.steps.length then
        ((Fintype.card cvqcPrivate12_Pick : ℝ)⁻¹)^k * ((2/3 : ℝ)^(3^cvqcPrivate12_V lam C) *
          R.originalCCZForestVisibleBudget P (cvqcPrivate12_geom R B hRoster hJobs fresh hFresh) k
            (cvqcPrivate12_visible (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial k p) blank)
      else 0

/-- The literal first-high estimate applies to the actual coupled
histories with the uniquely recovered earlier control word. -/
theorem originalForestCoupledStopped_bound :
    OriginalForestCoupledStoppedSpec R B hRoster hJobs hLength other slots spec leaf initial fresh blank fallback H base weight family hFresh := by
  delta OriginalForestCoupledStoppedSpec
  intro hWeight hBase hFallback hRetired hBlank hBlankCut k hk
  have hAll (x : Fin R.nodes) : ∀ p : cvqcPrivate12_Prefix beforeCCZ lam C P x.val,
      let stopped := originalForestCoupledStopped R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family x.val p
      (∀ o, 0 ≤ stopped o) ∧
      (∑ o, stopped o) ≤
        if cvqcPrivate12_start beforeCCZ lam C+x.val*cczDistillationNodeRounds+154 ≤ P.steps.length then
          ((Fintype.card cvqcPrivate12_Pick : ℝ)⁻¹)^x.val * ((2/3 : ℝ)^(3^cvqcPrivate12_V lam C) *
            R.originalCCZForestVisibleBudget P (cvqcPrivate12_geom R B hRoster hJobs fresh hFresh) x.val
              (cvqcPrivate12_visible (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial x.val p) blank)
        else 0 := by
    obtain ⟨⟨j,node⟩,rfl⟩ := R.literalForestNodeEquiv.surjective x
    intro p stopped
    let st := cvqcPrivate12_start beforeCCZ lam C
    let gates := cvqcPrivate12_g lam C
    let reports := cvqcPrivate12_r lam C
    let bound := cvqcPrivate12_cap Vfy lam C
    let chart := cvqcPrivate12_geom R B hRoster hJobs fresh hFresh
    let k := (R.literalForestNodeEquiv (j,node)).val
    let cut := (R.literalForestNodeEquiv (j,node)).isLt
    let state := cvqcPrivate12_visible (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial k p
    let Z (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) := cvqcPrivate12_Hidden (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial H π k p
    let _ : ∀ π, Fintype (Z π) := fun π => inferInstanceAs (Fintype (cvqcPrivate12_Hidden (Vfy := Vfy) (split := split)
      (tracks := tracks) R leaf initial H π k p))
    let recover (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) (z : Z π) (i : Fin k) :=
      (originalNodeSelectedOrderEquiv ((cvqcPrivate12_codeRun R π).originalCCZForestHiddenLabels split tracks st gates reports bound
        leaf (cvqcPrivate12_initialCode R initial π) (H π) k p z i)).symm (originalCCZForestDisclosedOrders st k p i)
    let mass (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) (z : Z π) :=
      (cvqcPrivate12_codeRun R π).originalCCZForestHiddenWeight split tracks st gates reports bound leaf (cvqcPrivate12_initialCode R initial π)
        (H π) (base π) (weight π) fallback k p z
    let clear (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) (z : Z π) :=
      (cvqcPrivate12_codeRun R π).originalCCZForestHiddenClear split tracks st gates reports bound leaf (cvqcPrivate12_initialCode R initial π)
        π (H π) (base π) fallback k p z
    let selected (s : cvqcPrivate12_Target lam C) (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) (z : Z π) (a : cvqcPrivate12_Control R) :=
      let word := originalForestCommonOrderWord R hJobs s other a
      let len : word.length = R.roster.length := List.length_ofFn.trans hLength
      let h := (cvqcPrivate12_codeRun R π).originalCCZForestHiddenInitial split tracks st gates reports bound leaf (cvqcPrivate12_initialCode R initial π)
        (H π) k p z
      originalForestActualFamily_on_common R B.place (fun i g => s (i,g)) slots spec leaf initial π word len
        (family π a s h) k p
    let row (s : cvqcPrivate12_Target lam C) (o : cvqcPrivate12_Output lam C) :=
      originalForestCommonStopped R B hJobs hLength fresh slots spec s other state j node Z (selected s) recover (fun π z _ => mass π z)
        clear blank leaf o
    have hMass (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) : (∀ z, 0 ≤ mass π z) ∧ ∑ z, mass π z ≤ 1 :=
      (cvqcPrivate12_codeRun R π).originalCCZForestHiddenWeight_subprobability split tracks st gates reports bound leaf (cvqcPrivate12_initialCode R initial π)
        (H π) (base π) (hBase π) (weight π) (hWeight π) fallback hFallback k cut.le p
    have hClear (π : cvqcPrivate12_Code (cvqcPrivate12_V lam C)) (z : Z π) : (cvqcPrivate12_codeRun R π).OriginalCCZForestClearInvariant leaf k (clear π z) :=
      (cvqcPrivate12_codeRun R π).originalCCZForestHiddenClear_invariant split tracks st gates reports bound leaf (cvqcPrivate12_initialCode R initial π)
        (H π) (base π) (hBase π) fallback hFallback k cut.le p z
    obtain ⟨hRet,hBlankAt⟩ := R.originalCCZForestVisibleState_supported split tracks st gates reports bound leaf initial chart blank
      hRetired hBlankCut k cut.le p
    have hPos (s : cvqcPrivate12_Target lam C) (o : cvqcPrivate12_Output lam C) : 0 ≤ row s o :=
      originalForestCommonStopped_nonneg R B hJobs hLength fresh slots spec s other state j node Z (selected s)
        recover (fun π z _ => mass π z) clear blank leaf (fun π z _ => (hMass π).1 z) o
    let limit :=
      if st+k*cczDistillationNodeRounds+154 ≤ P.steps.length then
        ((Fintype.card cvqcPrivate12_Pick : ℝ)⁻¹)^k * ((2/3 : ℝ)^(3^cvqcPrivate12_V lam C) * R.originalCCZForestVisibleBudget P chart k state blank)
      else 0
    have hBound (s : cvqcPrivate12_Target lam C) : (∑ o, row s o) ≤ limit :=
      originalForestCommonStopped_le R B hJobs hRoster hLength fresh hFresh slots spec s other state j node Z
        (selected s) recover mass (fun π z _ => mass π z) clear blank leaf hMass (fun _ _ _ => le_rfl) hClear hRet hBlank hBlankAt
    have hRows (o : cvqcPrivate12_Output lam C) :
        stopped o = (Fintype.card (cvqcPrivate12_Target lam C) : ℝ)⁻¹ * ∑ s, row s o := by
      unfold stopped originalForestCoupledStopped originalForestCoupledMean
      apply congrArg ((Fintype.card (cvqcPrivate12_Target lam C) : ℝ)⁻¹ * ·)
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold row originalForestCommonStopped originalCCZForestHighPrefixRead
      dsimp only
      apply congrArg ((Fintype.card (cvqcPrivate12_Code (cvqcPrivate12_V lam C)) : ℝ)⁻¹ * ·)
      refine Finset.sum_congr rfl fun π _ => ?_
      apply congrArg ((Fintype.card (cvqcPrivate12_Control R) : ℝ)⁻¹ * ·)
      refine Finset.sum_congr rfl fun a _ => ?_
      have hw : (originalCCZForestOrderWindow cut a).1 = fun i : Fin k => a ⟨i.val,i.isLt.trans cut⟩ :=
        funext (originalCCZForestOrderWindow_past cut a)
      rw [hw]
      have hStopped := originalForestStoppedPrefixTransport R hJobs hLength B.place slots spec leaf initial π a s other
        (H π) (base π) (weight π) (family π a s) fallback fresh blank j node p o
      simp only [originalForestCoupledKeyStopped,originalForestCoupledGuardedWeight,originalForestCoupledSource,ite_mul,zero_mul]
      exact hStopped
    constructor
    · intro o
      rw [hRows]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => hPos s o)
    · change (∑ o, stopped o) ≤ limit
      simp only [hRows,← Finset.mul_sum]
      rw [Finset.sum_comm]
      calc
        _ ≤ (Fintype.card (cvqcPrivate12_Target lam C) : ℝ)⁻¹ * ∑ _s : cvqcPrivate12_Target lam C, limit :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hBound s) (by positivity)
        _ = limit := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ (show (Fintype.card (cvqcPrivate12_Target lam C) : ℝ) ≠ 0 from by positivity), one_mul]
  exact hAll ⟨k,hk⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledCentered


set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate13_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate13_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate13_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate13_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate13_Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate13_Roots R → Fin (14^d) → Bool
private abbrev cvqcPrivate13_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate13_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate13_Fresh (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) := TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate13_V lam C) ↪ Fin ambient
private abbrev cvqcPrivate13_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate13_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate13_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate13_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate13_Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → cvqcPrivate13_Pick
private abbrev cvqcPrivate13_Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool
private abbrev cvqcPrivate13_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev cvqcPrivate13_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate13_Prefix (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate13_V lam C) P (cvqcPrivate13_start beforeCCZ lam C))

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate13_V lam C) (cvqcPrivate13_D lam C) (Pprep lam C).n)
variable (B : TargetAcceptedLayout (cvqcPrivate13_V lam C) (cvqcPrivate13_D lam C) (Pprep lam C).n lam C)
variable (hRoster : B.roster = R.roster)
variable (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hLength : (protocolPreparationJobs lam C).length = R.roster.length)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)

variable (slots : cvqcPrivate13_Slots lam C)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : cvqcPrivate13_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (fresh : cvqcPrivate13_Fresh lam C (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (fallback : RegisterBasis (cvqcPrivate13_V lam C) 3 → ℂ)
variable (H : cvqcPrivate13_Code (cvqcPrivate13_V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → cvqcPrivate13_Clear R) (weight : ∀ π, H π → ℝ)
variable (family : OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R hJobs hLength other B.place slots initial H)
variable (hFresh : ∀ i : cvqcPrivate13_Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))

private abbrev cvqcPrivate13_g (lam : ℕ) (C : TargetCircuit) := protocolFourGateSlots lam C
private abbrev cvqcPrivate13_r (lam : ℕ) (C : TargetCircuit) := protocolFourReportSlots lam C
private abbrev cvqcPrivate13_cap (Vfy : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := Vfy.msgBound (commonInput lam C)
private abbrev cvqcPrivate13_geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
private abbrev cvqcPrivate13_visible (k : ℕ) (p : cvqcPrivate13_Prefix beforeCCZ lam C P k) :=
  R.originalCCZForestVisibleState split tracks (cvqcPrivate13_start beforeCCZ lam C) (cvqcPrivate13_g lam C) (cvqcPrivate13_r lam C) (cvqcPrivate13_cap Vfy lam C) leaf initial k p
private abbrev cvqcPrivate13_codeRun (π : cvqcPrivate13_Code (cvqcPrivate13_V lam C)) := R.withSecrets π R.orders R.orderLength
/-- A coupled family of genuine original startup reads incurs the
physical forest error against its common incoming reference. -/
def OriginalForestCoupledCenteredSpec (M : ℕ) (h : ℝ) : Prop :=
  let st := cvqcPrivate13_start beforeCCZ lam C
  let chart := cvqcPrivate13_geom R B hRoster hJobs fresh hFresh
  let target := (compiledTargetCircuit lam C).outputDist
  let terminal := originalForestCoupledTerminal R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family
  initial.prior.length = st →
  st + R.horizon = prior.rounds (commonInput lam C) →
  (∀ π, (∀ h, 0 ≤ weight π h) ∧ ∑ h, weight π h ≤ 1) →
  (∀ π h, (cvqcPrivate13_codeRun R π).OriginalCCZForestClearInvariant leaf 0 (base π h)) →
  nativePlainMass fallback = 1 →
  (∀ i : cvqcPrivate13_Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
    (R.originalCCZTreePrefix 0 i) (initial.retired i)) →
  (∀ i : cvqcPrivate13_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
  SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn chart
    (R.originalCCZForestSlots lam C 0 initial.member))) blank →
  (∀ p : cvqcPrivate13_Prefix beforeCCZ lam C P R.nodes, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : cvqcPrivate13_Output lam C → ℝ,
    (∀ o, 0 ≤ high o ∧ terminal p o = q * target o + high o) ∧
    (∑ o, high o) ≤ if R.nodes = 0 ∨ st+R.nodes*cczDistillationNodeRounds ≤ P.steps.length then
      ((Fintype.card cvqcPrivate13_Pick : ℝ)⁻¹)^R.nodes *
        ((2/3 : ℝ)^(3^cvqcPrivate13_V lam C) * R.originalCCZForestVisibleBudget P chart R.nodes (cvqcPrivate13_visible (Vfy := Vfy) (split := split) (tracks := tracks) R leaf initial R.nodes p) blank)
    else 0) →
  R.nodes+1 ≤ M →
  acceptedL1 (centerAccepted (fun o => (target o : ℂ))
    (originalForestCoupledRead R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family)) ≤
    2 * nativeFactorizableError 0 M (3^cvqcPrivate13_V lam C) h * R.originalCCZForestVisibleBudget P chart 0 initial blank

/-- Center the exact coupled original read, charging every stopped
branch and the genuine terminal read to the same physical reference. -/
theorem originalForestCoupledRead_centered (M : ℕ) (h : ℝ) :
    OriginalForestCoupledCenteredSpec R B hRoster hJobs hLength other slots spec leaf initial fresh blank fallback H base weight family hFresh M h := by
  delta OriginalForestCoupledCenteredSpec
  intro st chart target terminal hStart hClock hWeight hBase hFallback hRet hBlank hBlankCut hTerminal hChecks
  let Y := originalForestCoupledRead R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family
  let stopped := originalForestCoupledStopped R hJobs hLength other B.place slots spec leaf initial fresh blank fallback H base weight family
  have hHigh := originalForestCoupledStopped_bound R B hRoster hJobs hLength other slots spec leaf initial fresh blank fallback H base weight family hFresh
    hWeight hBase hFallback hRet hBlank hBlankCut
  have hFreshRoots (i : cvqcPrivate13_Roots R) : Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place) := by
    have hPlace := (R.originalCCZReplayBlock B hJobs i).place_eq_of_roster (R.rootAt i).layout
      ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt i).jobsEq)).trans (hRoster.trans (R.rootAt i).rosterEq.symm))
    rw [← hPlace]
    exact hFresh i
  have hRead (o : cvqcPrivate13_Output lam C) := originalForestCoupledRead_decompose R hJobs hLength other B.place slots spec leaf initial fresh blank fallback
    H base weight family hStart hClock hBase hFallback hFreshRoots hBlank hRet o
  exact R.originalCCZForestCommonAccepted_centered B hJobs hRoster fresh hFresh split tracks st (cvqcPrivate13_g lam C) (cvqcPrivate13_r lam C) (cvqcPrivate13_cap Vfy lam C)
    leaf initial blank M h target (compiledTargetCircuit lam C).outputDist_nonneg (compiledTargetCircuit lam C).sum_outputDist
    hRet hBlankCut stopped terminal (fun k hk p => (hHigh k hk p).1) (fun k hk p => (hHigh k hk p).2) hTerminal hChecks Y hRead

end

end QSampVerif.HNTest.NativeMeasurement

end


