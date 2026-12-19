-- Prove2me | Definitions.hex_68.hex_d4.Def_CVQC_CCZ_66e8dcb723
-- name    : CVQC_CCZ_66e8dcb723
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:10:48.769054+00:00
-- url     : https://prove2.me/theorems/68d447fe-6e85-5f0b-a6e3-93a0b5815ac5
-- title:
--   CCZ Native Original Node Placed Input
-- statement:
--   - **CCZ Native Original Node Placed Input.** The actual Four resource product and the padded arbitrary child words assemble to the input of the exact original encoder law.
--   - **CCZ Native Original Arbitrary Leaf Input.** Express an arbitrary clear selected CCZ column in the unpermuted original three-packet register.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalNodePlacedInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodePlacedInput.lean), [Lem_QSampVerif_CCZNativeOriginalArbitraryLeafInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryLeafInput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodePlacedInput.lean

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

import Definitions.hex_aa.hex_69.Def_CVQC_CCZ_d3839094d0
import Definitions.hex_e2.hex_30.Def_CVQC_CCZ_b8fa342adb
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodePlacedInput


set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The actual Four resource product and the padded arbitrary child
words assemble to the input of the exact original encoder law. -/
theorem originalNodePostFour_arbitraryCipherColumn
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (η : (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ) :
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      let E := P.originalNodeLoadedInputBasis node member split tr
      let r := (nativeUseLayerInitialEquiv v split tr _ (E x)).2
      let kid (i : Fin 14) (j : Fin 3) := P.decoderPacketReport x (node.childPacket member i j)
      let ph := ∏ i : Fin 14, ∏ j : Fin 3, sign ((child i j).z ⬝ᵥ (kid i j + (child i j).x))
      let clear := fun i j => rawZIndex π (child i j) (kid i j)
      let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        (ph * η clear (r.1,r.2.2)) * P.originalNodePostFourProduct node π K order x := by
  intro hMember x E r kid ph clear ξ
  have H := P.originalNodePostFourProduct_loadedInput node member π K order split tr child b hMember x
  dsimp only at H
  unfold originalNodeArbitraryCipherColumn originalNodeJointCipherColumn
  rw [P.originalNodePreparedJoint_apply,H,P.originalNodePreparedPassiveColumn_split]
  dsimp only [ξ,E,r,kid,ph,clear]
  ac_rfl

/-- The actual prepared Four nodes give the physical arbitrary-child
ciphertext column on the original active and passive wires. -/
theorem originalNodeFourRoots_arbitraryCipherColumn
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (η : (Fin 14 → RegisterBasis v 3) → P.OriginalNodePassiveSpectators node member → ℂ) :
    let K (a : CCZNodeAuxPacket) := P.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v P.π
    let order (i : Fin 14) (g : Fin 3) := P.auxNodeOriginalOrder gates reports hDigits hSlots node i g
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      let E := P.originalNodeLoadedInputBasis node member split tr
      let r := (nativeUseLayerInitialEquiv v split tr _ (E x)).2
      let kid (i : Fin 14) (j : Fin 3) := P.decoderPacketReport x (node.childPacket member i j)
      let ph := ∏ i : Fin 14, ∏ j : Fin 3, sign ((child i j).z ⬝ᵥ (kid i j + (child i j).x))
      let clear := fun i j => rawZIndex π (child i j) (kid i j)
      let ξ u t := P.originalNodePreparedInactiveColumn node member π K order t * η u t
      P.originalNodeArbitraryCipherColumn node member split tr π K child b ξ x =
        (ph * η clear (r.1,r.2.2)) * ∏ a : CCZPreparedAuxJob, P.auxRootColumn gates reports hDigits hSlots node a x := by
  intro K π order hMember x E r kid ph clear ξ
  rw [P.auxRootProduct_eq_postFour gates reports hDigits hSlots node x]
  exact P.originalNodePostFour_arbitraryCipherColumn node member π K order split tr child b η hMember x

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryLeafInput


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode CCZInjection PauliBinary
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Key (n : ℕ) := cvqcPrivate2_Word n × cvqcPrivate2_Word n
private abbrev cvqcPrivate2_Columns (v depth : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies depth) → cvqcPrivate2_Word (jobs[j].resourceRows v) → ℂ

/-- Express an arbitrary clear selected CCZ column in the unpermuted
original three-packet register. -/
def originalCCZClearPacketColumn (kind : PreparationTreeKind) (hk : kind = .ccz)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (column : cvqcPrivate2_Word (kind.resourceRows v) → ℂ) :
    RegisterBasis v 3 → ℂ :=
  fun a => column ((originalCCZLeafRegisterEquiv kind hk v).symm (fun j => a j ∘ π.symm))

/-- The recorded graph Pauli acts on any complex leaf column by the
actual authenticated packet X shift and Z phase. -/
theorem originalCCZClearPacketColumn_padded (kind : PreparationTreeKind) (hk : kind = .ccz)
    (v : ℕ) (π : Equiv.Perm (Positions v)) (column : cvqcPrivate2_Word (kind.resourceRows v) → ℂ)
    (p : cvqcPrivate2_Key (kind.resourceRows v)) (a : RegisterBasis v 3) :
    let pad (j : Fin 3) := kind.binaryResourcePads v p (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) j)
    (wordPadMatrix p *ᵥ column) ((originalCCZLeafRegisterEquiv kind hk v).symm a) =
      (∏ j : Fin 3, sign ((pad j).z ⬝ᵥ (a j + (pad j).x))) *
        originalCCZClearPacketColumn kind hk v π column (fun j => rawZIndex π (pad j) (a j)) := by
  subst kind
  intro pad
  let E := originalCCZLeafRegisterEquiv .ccz rfl v
  let x := E.symm a
  have hRead (w : cvqcPrivate2_Word (PreparationTreeKind.ccz.resourceRows v)) (j : Fin 3) (r : Positions v) :
      E w j r = w (PreparationTreeKind.ccz.flattenedResource v (j,r)) :=
    PreparationTreeKind.resourceReportEquiv_bits .ccz v w j r
  have hShift : E (x+p.1) = fun j => a j+(pad j).x := by
    funext j r
    rw [hRead]
    have hx := congrFun (congrFun (E.apply_symm_apply a) j) r
    change (E x) j r = a j r at hx
    rw [hRead] at hx
    change x (PreparationTreeKind.ccz.flattenedResource v (j,r)) +
      p.1 (PreparationTreeKind.ccz.flattenedResource v (j,r)) = _
    rw [hx]
    rfl
  have hPhase : p.2 ⬝ᵥ (x+p.1) = ∑ j : Fin 3, (pad j).z ⬝ᵥ (a j+(pad j).x) := by
    unfold dotProduct
    rw [← Equiv.sum_comp (PreparationTreeKind.ccz.flattenedResource v) (fun r => p.2 r * (x+p.1) r),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
    rw [← hRead (x+p.1) j r,hShift]
    rfl
  have hClear :
      (fun j => rawZIndex π (pad j) (a j) ∘ π.symm) = E (x+p.1) := by
    rw [hShift]
    funext j r
    simp only [rawZIndex,Function.comp_apply,Equiv.apply_symm_apply]
  change (wordPadMatrix p *ᵥ column) x = _
  rw [wordPadMatrix_apply,hPhase,PauliBinary.sign_sum]
  unfold originalCCZClearPacketColumn
  change _ = _ * column (E.symm (fun j => rawZIndex π (pad j) (a j) ∘ π.symm))
  rw [hClear,E.symm_apply_apply]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

/-- The clear column on one actual original leaf address, expressed in
the unpermuted packet basis used by the node's coherent input. -/
def originalCCZLeafClearColumn (columns : cvqcPrivate2_Columns v depth (cczGlobalJobs depth before after))
    (leaf : Fin (14^depth)) : RegisterBasis v 3 → ℂ :=
  let j := originalCCZRosterLeaf (before := before) (after := after) leaf
  originalCCZClearPacketColumn _ (cczGlobalLeafJob_kind depth before after) v
    (PreparationTreeKind.reportPerm v P.π) (columns j.1 j.2)

private theorem cvqcPrivate2_binaryCCZLeafPad_eq_native (kind : PreparationTreeKind) (hk : kind = .ccz) (v : ℕ)
    (bank : List (Str × List Str)) (first : ℕ) :
    kind.binaryResourcePads v (terminalDistillationLeaves bank first) = nativePreparedPacketKeys kind v bank first 0 := by
  subst kind
  let pattern := PreparationTreeKind.ccz.distillationOrientation v
  change _ = distillationReplayPacketKey pattern bank first 0
  rw [← PreparationTreeKind.binaryResourcePads_replayed .ccz v bank first 0,distillationReplayKey_leaf]

/-- The binary word pads used on the graph leaf are the actual original
packet pads at the corresponding Section 10 leaf address. -/
theorem originalCCZLeaf_binaryResourcePads (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (leaf : Fin (14^depth)) (r : Fin 3) :
    let jobs := cczGlobalJobs depth before after
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let a := originalCCZRosterLeaf (before := before) (after := after) leaf
    let hk := cczGlobalLeafJob_kind depth before after
    jobs[a.1].binaryResourcePads v (F.originalLeafPads a.1 a.2.val)
      (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) =
      P.originalPacketPad (.inl (leaf,r)) hDigits := by
  intro jobs F a hk
  let L := preparationRosterLeafPlacement v depth P.bits P.base ambient P.sourceRounds P.π
    jobs P.tapes P.keys P.tapes_length P.dataFits P.keysFit a.1
  let bank := L.distillationBank P.keys
  change jobs[a.1].binaryResourcePads v (terminalDistillationLeaves bank leaf.val)
    (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) =
    nativePreparedPacketKeys jobs[a.1] v bank leaf.val 0 (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r)
  rw [cvqcPrivate2_binaryCCZLeafPad_eq_native jobs[a.1] hk v bank leaf.val]

/-- An arbitrary graph column acquires exactly the original selected
packet masks in the bottom-level input of the Section 10 tree. -/
theorem originalCCZLeafPacketColumn_padded
    (gates reports : ℕ) (hDigits : ∀ d ∈ P.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (columns clear : cvqcPrivate2_Columns v depth (cczGlobalJobs depth before after))
    (leaf : Fin (14^depth)) (a : RegisterBasis v 3) :
    let _jobs := cczGlobalJobs depth before after
    let F := P.fourRosterReplay gates reports hDigits hSlots
    let j := originalCCZRosterLeaf (before := before) (after := after) leaf
    let reportπ := PreparationTreeKind.reportPerm v P.π
    let pad (r : Fin 3) := P.originalPacketPad (.inl (leaf,r)) hDigits
    columns j.1 j.2 = wordPadMatrix (F.originalLeafPads j.1 j.2.val) *ᵥ clear j.1 j.2 →
    originalCCZLeafPacketColumn columns leaf a =
      (∏ r : Fin 3, sign ((pad r).z ⬝ᵥ (a r+(pad r).x))) *
        P.originalCCZLeafClearColumn clear leaf (fun r => rawZIndex reportπ (pad r) (a r)) := by
  intro jobs F j reportπ pad hCol
  let hk := cczGlobalLeafJob_kind depth before after
  have hPad (r : Fin 3) :
      jobs[j.1].binaryResourcePads v (F.originalLeafPads j.1 j.2.val)
        (Fin.cast (congrArg PreparationTreeKind.logicalWires hk.symm) r) = pad r :=
    P.originalCCZLeaf_binaryResourcePads gates reports hDigits hSlots leaf r
  unfold originalCCZLeafPacketColumn
  change columns j.1 j.2 ((originalCCZLeafRegisterEquiv jobs[j.1] hk v).symm a) = _
  rw [hCol]
  have h := originalCCZClearPacketColumn_padded jobs[j.1] hk v reportπ (clear j.1 j.2)
    (F.originalLeafPads j.1 j.2.val) a
  dsimp only at h
  change _ = (∏ r : Fin 3, sign ((pad r).z ⬝ᵥ (a r+(pad r).x))) *
    originalCCZClearPacketColumn jobs[j.1] hk v reportπ (clear j.1 j.2)
      (fun r => rawZIndex reportπ (pad r) (a r))
  simpa only [hPad] using h

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


