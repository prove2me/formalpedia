-- Prove2me | Definitions.hex_aa.hex_69.Def_CVQC_CCZ_d3839094d0
-- name    : CVQC_CCZ_d3839094d0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:05:24.044949+00:00
-- url     : https://prove2.me/theorems/aa6966ff-263d-57e4-8de4-47f64a32126f
-- title:
--   CCZ Native Original Prepared Node Input
-- statement:
--   - **CCZ Native Original Prepared Node Input.** The original unopened alternatives and the prefetched syndrome and decoder packets share the loaded node's exact external register.
--   - **CCZ Native Original Node Cipher Input.** The original first-round supplied encoder and resource columns, with any coherent input on all child triples and the passive reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalPreparedNodeInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPreparedNodeInput.lean), [Lem_QSampVerif_CCZNativeOriginalNodeCipherInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeCipherInput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalPreparedNodeInput.lean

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
import Definitions.hex_31.hex_4a.Def_CVQC_CCZ_200aeb7296
import Definitions.hex_c4.hex_7f.Def_CVQC_CCZ_26c3ec5223


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalPreparedNodeInput


set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 15300

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

noncomputable section

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Ref := L.OriginalNodeLoadedReference node member

/-- The original unopened alternatives and the prefetched syndrome
and decoder packets share the loaded node's exact external register. -/
def originalNodePreparedPassiveColumn (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool) (r : L.cvqcPrivate1_Ref node member) : ℂ :=
  ((∏ j : Fin 3, ∏ c : Fin 3,
    encrypt π (K (CCZNodeAuxPacket.checkX j c)) (encodeWithTraps v (fun b (_ : Unit) => QAlgorithms.hadamard b false))
      (r.2.1 (.inl (j,c))) ()) *
    (∏ j : Fin 3, ∏ c : Fin 9,
      cipherBasis v π (K (CCZNodeAuxPacket.checkZ j c)) false (r.2.1 (.inr (.inl (j,c)))))) *
    (∏ g : Fin 11,
      encryptedHadamardResource v π (K (CCZNodeAuxPacket.decoderH g 0)) (K (CCZNodeAuxPacket.decoderH g 1))
        (r.2.1 (.inr (.inr (g,0)))) (r.2.1 (.inr (.inr (g,1))))) *
    ∏ i : Fin 14, originalNodeInactive node member π K order i (r.1 i)

/-- The original fresh outer-encoder block is the corresponding
prefix of the normalized selected Four auxiliaries. -/
theorem originalNodeEncoderColumn_postFour (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (x : Qubits ambient) :
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) L.place
    encodeRegister v 42 π (originalNodeOuterKeys K)
      (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
      (ambientPacketBasis place x).1 () = L.postFourOuter node π K x := by
  intro place
  rw [initializeThreeOuterBlocks_cipher_product]
  unfold postFourOuter
  apply Finset.prod_congr rfl
  intro j _
  let a := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm j
  have h : (ambientPacketBasis place x).1 j = L.auxPacketBasis node x (CCZNodeAuxPacket.outer a.1 a.2) := by
    funext p
    rw [ambientPacketBasis_used]
    rfl
  rw [h]
  rfl

private theorem cvqcPrivate1_originalNodePreparedPassiveColumn_at (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient) :
    let z := nativeUseLayerInitialEquiv v split tr _ (L.originalNodeLoadedInputBasis node member split tr x)
    L.originalNodePreparedPassiveColumn node member π K order z.2 =
      L.postFourSyndrome node π K x *
        (∏ g : Fin 11,
          encryptedHadamardResource v π (K (CCZNodeAuxPacket.decoderH g 0)) (K (CCZNodeAuxPacket.decoderH g 1))
            (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 0))
            (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 1))) *
          ∏ i : Fin 14, ∏ g : Fin 3, L.placedDecoratedMember node π K i g (!(member node i g)) (order i g) x := by
  intro z
  have hFresh (j : NodePostUseFresh) :
      z.2.2.1 j = L.auxPacketBasis node x (nodePostUseFreshPacket j) := by
    have h : z.2.2.1 j = (L.fullNodeBankBasis node member x).1 (.inr j) :=
      L.originalNodeLoadedInputBasis_fresh node member split tr x j
    refine h.trans ?_
    funext t
    rw [L.fullNodeBankBasis_at]
    rfl
  have hInactive (i : Fin 14) (g : Fin 3) (e : GadgetMemberEndpoint 2) :
      z.2.1 i g e = L.auxPacketBasis node x (CCZNodeAuxPacket.gadget i g ((!(member node i g),e.1),e.2)) := by
    have h : z.2.1 i g e = (L.fullNodeBankBasis node member x).1 (.inl (i,terminalInactiveSlot (member node i) (g,e))) :=
      L.originalNodeLoadedInputBasis_inactive node member split tr x i g e
    refine h.trans ?_
    funext t
    rw [L.fullNodeBankBasis_at]
    rfl
  have hAt (i : Fin 14) : originalNodeInactive node member π K order i (z.2.1 i) =
      ∏ g : Fin 3, L.placedDecoratedMember node π K i g (!(member node i g)) (order i g) x := by
    unfold originalNodeInactive placedDecoratedMember
    refine Finset.prod_congr rfl fun g _ => ?_
    let m := !(member node i g)
    let keys (e : GadgetMemberEndpoint 2) := K (CCZNodeAuxPacket.gadget i g ((m,e.1),e.2))
    let amp : (GadgetMemberEndpoint 2 → Report v) → ℂ :=
      indexedCipherColumn π keys (decoratedRoutedMember (xor m (order i g)) 0 1)
    exact congrArg amp (funext (hInactive i g))
  unfold originalNodePreparedPassiveColumn postFourSyndrome
  simp only [hFresh,nodePostUseFreshPacket,hAt]

private theorem cvqcPrivate1_bool_product_chosen_first {A : Type*} [CommMonoid A] (f : Bool → A) (b : Bool) :
    (∏ c : Bool, f c) = f b * f (!b) := by
  cases b <;> simp [mul_comm]

/-- The physical prepared node tensor at its own packet addresses, with
explicit original auxiliary pads and gadget orders. -/
noncomputable def originalNodePostFourProduct (π : Equiv.Perm (Positions v))
    (K : CCZNodeAuxPacket → Pad (Positions v)) (order : Fin 14 → Fin 3 → Bool)
    (x : Qubits ambient) : ℂ :=
  L.postFourOuter node π K x * L.postFourSyndrome node π K x * L.postFourHadamards node π K x *
    ∏ i : Fin 14, ∏ g : Fin 3, (∏ m : Bool, L.placedDecoratedMember node π K i g m (order i g) x) *
      L.placedLowerZeroPackets node π K i g x

/-- The explicit incoming prepared tensor uses only the actual packet
placement, with no dependence on original consumed key records. -/
theorem originalNodePostFourProduct_eq_of_place {before' after' : List PreparationTreeKind}
    (T : CCZGlobalPreparationLayout v depth ambient before' after') (hPlace : L.place = T.place)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool) (x : Qubits ambient) :
    L.originalNodePostFourProduct node π K order x = T.originalNodePostFourProduct node π K order x := by
  have hRead (p : CCZNodeAuxPacket) : L.auxPacketBasis node x p = T.auxPacketBasis node x p := by
    unfold auxPacketBasis decoderPacketReport
    rw [hPlace]
  unfold originalNodePostFourProduct postFourOuter postFourSyndrome postFourHadamards placedDecoratedMember
    placedLowerZeroPackets
  simp only [hRead]

/-- Split the prepared node tensor for any explicit original incoming
pad table on the actual physical packet addresses. -/
theorem originalNodePostFourProduct_loadedInput
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (order : Fin 14 → Fin 3 → Bool)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord) :
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      let z := nativeUseLayerInitialEquiv v split tr _ (L.originalNodeLoadedInputBasis node member split tr x)
      let place := CCZTreeNode.placePackets (cczEncoderPacket node) L.place
      let outer := encodeRegister v 42 π (originalNodeOuterKeys K)
        (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
        (ambientPacketBasis place x).1 ()
      let fresh (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π
        (originalNodeUsePads node member tr K child i) (b i) 0 10 (z.1 i).2
      L.originalNodePostFourProduct node π K order x =
        outer * (∏ i, fresh i) * L.originalNodePreparedPassiveColumn node member π K order z.2 := by
  intro hMember x z place outer fresh
  let hPair (h : Fin 67) := encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.hadamard h 0)) (K (CCZNodeAuxPacket.hadamard h 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 1))
  let useH (i : Fin 14) := ∏ h : Fin 4, encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.useH i h 0)) (K (CCZNodeAuxPacket.useH i h 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 1))
  let decoderH := ∏ g : Fin 11, encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.decoderH g 0)) (K (CCZNodeAuxPacket.decoderH g 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 1))
  let used (i : Fin 14) := ∏ g : Fin 3, L.placedDecoratedMember node π K i g (member node i g) (order i g) x *
    L.placedLowerZeroPackets node π K i g x
  let passive (i : Fin 14) := ∏ g : Fin 3, L.placedDecoratedMember node π K i g (!(member node i g)) (order i g) x
  have hH : L.postFourHadamards node π K x = (∏ i, useH i) * decoderH := by
    change (∏ h, hPair h) = _
    rw [← Equiv.prod_comp CCZNodeAuxPacket.hadamardRoster hPair,Fintype.prod_sum_type,Fintype.prod_prod_type]
    rfl
  have hUse (i : Fin 14) : fresh i = useH i * used i :=
    L.originalNodeLoadedResourceTail_placed node member split tr π K child b order hMember i x
  have hParts (i : Fin 14) :
      (∏ g : Fin 3, (∏ m : Bool, L.placedDecoratedMember node π K i g m (order i g) x) *
        L.placedLowerZeroPackets node π K i g x) = used i * passive i := by
    unfold used passive
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    rw [cvqcPrivate1_bool_product_chosen_first _ (member node i g)]
    ac_rfl
  have hPassive : L.originalNodePreparedPassiveColumn node member π K order z.2 =
      L.postFourSyndrome node π K x * decoderH * ∏ i, passive i :=
    L.cvqcPrivate1_originalNodePreparedPassiveColumn_at node member split tr π K order x
  have hOuter : outer = L.postFourOuter node π K x := L.originalNodeEncoderColumn_postFour node π K x
  unfold originalNodePostFourProduct
  rw [hH,hOuter,hPassive]
  simp only [hParts,hUse,Finset.prod_mul_distrib]
  ac_rfl

/-- The actual 271 normalized Four roots of a node form exactly the
original encoder, the opened use resources and the passive amplitude
on the original arbitrary-child input chart. -/
theorem originalNodeFourRoots_loadedInput
    (gates reports : ℕ) (hDigits : ∀ d ∈ L.keys, d.length ≤ 2)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord) :
    let K (a : CCZNodeAuxPacket) := L.originalPacketPad (.inr (node,a)) hDigits
    let π := PreparationTreeKind.reportPerm v L.π
    let order (i : Fin 14) (g : Fin 3) := L.auxNodeOriginalOrder gates reports hDigits hSlots node i g
    (∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (order i)) →
    ∀ x : Qubits ambient,
      let z := nativeUseLayerInitialEquiv v split tr _ (L.originalNodeLoadedInputBasis node member split tr x)
      let place := CCZTreeNode.placePackets (cczEncoderPacket node) L.place
      let outer := encodeRegister v 42 π (originalNodeOuterKeys K)
        (fun a (_ : Unit) => initializeThreeOuterBlocks (fun _ : Unit => 1) (transversalBasis a) ())
        (ambientPacketBasis place x).1 ()
      let fresh (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π
        (originalNodeUsePads node member tr K child i) (b i) 0 10 (z.1 i).2
      (∏ a : CCZPreparedAuxJob, L.auxRootColumn gates reports hDigits hSlots node a x) =
        outer * (∏ i, fresh i) * L.originalNodePreparedPassiveColumn node member π K order z.2 := by
  intro K π order hMember x z place outer fresh
  let hPair (h : Fin 67) := encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.hadamard h 0)) (K (CCZNodeAuxPacket.hadamard h 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.hadamard h 1))
  let useH (i : Fin 14) := ∏ h : Fin 4, encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.useH i h 0)) (K (CCZNodeAuxPacket.useH i h 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.useH i h 1))
  let decoderH := ∏ g : Fin 11, encryptedHadamardResource v π
    (K (CCZNodeAuxPacket.decoderH g 0)) (K (CCZNodeAuxPacket.decoderH g 1))
    (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 0)) (L.auxPacketBasis node x (CCZNodeAuxPacket.decoderH g 1))
  let used (i : Fin 14) := ∏ g : Fin 3, L.placedDecoratedMember node π K i g (member node i g) (order i g) x *
    L.placedLowerZeroPackets node π K i g x
  let passive (i : Fin 14) := ∏ g : Fin 3, L.placedDecoratedMember node π K i g (!(member node i g)) (order i g) x
  have hH : L.postFourHadamards node π K x = (∏ i, useH i) * decoderH := by
    change (∏ h, hPair h) = _
    rw [← Equiv.prod_comp CCZNodeAuxPacket.hadamardRoster hPair,Fintype.prod_sum_type,Fintype.prod_prod_type]
    rfl
  have hUse (i : Fin 14) : fresh i = useH i * used i :=
    L.originalNodeLoadedResourceTail_placed node member split tr π K child b order hMember i x
  have hParts (i : Fin 14) :
      (∏ g : Fin 3, (∏ m : Bool, L.placedDecoratedMember node π K i g m (order i g) x) *
        L.placedLowerZeroPackets node π K i g x) = used i * passive i := by
    unfold used passive
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro g _
    rw [cvqcPrivate1_bool_product_chosen_first _ (member node i g)]
    ac_rfl
  have hPassive : L.originalNodePreparedPassiveColumn node member π K order z.2 =
      L.postFourSyndrome node π K x * decoderH * ∏ i, passive i :=
    L.cvqcPrivate1_originalNodePreparedPassiveColumn_at node member split tr π K order x
  have hOuter : outer = L.postFourOuter node π K x := L.originalNodeEncoderColumn_postFour node π K x
  have hAux := L.auxRootProduct_eq_postFour gates reports hDigits hSlots node x
  change (∏ a : CCZPreparedAuxJob, L.auxRootColumn gates reports hDigits hSlots node a x) =
    L.postFourOuter node π K x * L.postFourSyndrome node π K x * L.postFourHadamards node π K x *
      ∏ i : Fin 14, ∏ g : Fin 3, (∏ m : Bool, L.placedDecoratedMember node π K i g m (order i g) x) *
        L.placedLowerZeroPackets node π K i g x at hAux
  rw [hAux,hH,hOuter,hPassive]
  simp only [hParts,hUse,Finset.prod_mul_distrib]
  ac_rfl

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodeCipherInput


set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate2_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate2_Passive := P.OriginalNodePassiveSpectators node member
private abbrev cvqcPrivate2_Spectator := P.OriginalNodeSyndromeSpectators node member
private abbrev cvqcPrivate2_Children (v : ℕ) := Fin 14 → RegisterBasis v 3
private abbrev cvqcPrivate2_ChildKeys (v : ℕ) := Fin 14 → RegisterKeys v 3
private abbrev cvqcPrivate2_CheckKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private noncomputable def cvqcPrivate2_originalNodePreparedJoint
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Passive node member → ℂ) (u : cvqcPrivate2_Children v) (r : P.cvqcPrivate2_Load node member) : ℂ :=
  let t := P.originalNodeLoadedSpectators node member r
  let A := originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)
  P.originalLoadedAncillaryAmplitude node member A r *
    (P.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K) t * η u (t.1,t.2.2))

theorem originalNodePreparedJoint_apply
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Passive node member → ℂ) (u : cvqcPrivate2_Children v) (r : P.cvqcPrivate2_Load node member) :
    P.cvqcPrivate2_originalNodePreparedJoint node member π K η u r =
      let t := P.originalNodeLoadedSpectators node member r
      let A := originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)
      P.originalLoadedAncillaryAmplitude node member A r *
        (P.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K) t * η u (r.1,r.2.2)) := rfl

/-- The original first-round supplied encoder and resource columns,
with any coherent input on all child triples and the passive reference. -/
noncomputable def originalNodeArbitraryCipherColumn
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : cvqcPrivate2_ChildKeys v) (b : Fin 14 → UseDecodedRecord)
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Passive node member → ℂ) : QState ambient :=
  P.originalNodeJointCipherColumn node member split tr π K child b (P.cvqcPrivate2_originalNodePreparedJoint node member π K η)

/-- The clear computation and child words at the start of the original
140-use chronology, including every original passive reference wire. -/
noncomputable def originalNodeClearWorkingInput
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Passive node member → ℂ) :
    NativeUseLayerBareRegister v 0 (P.cvqcPrivate2_Passive node member) → ℂ :=
  originalNodeBareWorkingColumn v η

private theorem cvqcPrivate2_originalNodeBareWorkingColumn_mulRef {R S : Type*} (v : ℕ)
    (A H : R → ℂ) (m : R → S) (η : cvqcPrivate2_Children v → S → ℂ) :
    originalNodeBareWorkingColumn v (fun u r => A r * (H r * η u (m r))) =
      fun a => A a.2 * (H a.2 * originalNodeBareWorkingColumn v η (nativeUseLayerBareMapRef v 0 m a)) := by
  funext a
  unfold originalNodeBareWorkingColumn nativeUseLayerBareMapRef
  dsimp only
  exact (mul_left_comm _ _ _).trans (congrArg (A a.2 * ·) (mul_left_comm _ _ _))

private theorem cvqcPrivate2_originalNodePreparedJoint_bare
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Passive node member → ℂ) :
    let A := originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)
    let g := P.originalNodeLoadedSpectators node member
    let passive (t : P.cvqcPrivate2_Spectator node member) : P.cvqcPrivate2_Passive node member := (t.1,t.2.2)
    let h := P.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K)
    let ξ := P.originalNodeClearWorkingInput node member η
    P.originalNodeJointLoadedBare node member (P.cvqcPrivate2_originalNodePreparedJoint node member π K η) =
      fun a =>
        let t := nativeUseLayerBareMapRef v 0 g a
        P.originalLoadedAncillaryAmplitude node member A a.2 *
          (h t.2 * ξ (nativeUseLayerBareMapRef v 0 passive t)) := by
  intro A g passive h ξ
  rw [P.originalNodeJointLoadedBare_eq_workingColumn]
  exact cvqcPrivate2_originalNodeBareWorkingColumn_mulRef v (P.originalLoadedAncillaryAmplitude node member A)
    (h ∘ g) (passive ∘ g) η

/-- The actual arbitrary encoder answer starts the consumed-key
calculation on the same clear child tensor and passive reference. -/
theorem originalNodeArbitraryCipherColumn_encoder {n : ℕ}
    [Fintype (P.cvqcPrivate2_Load node member)] [DecidableEq (P.cvqcPrivate2_Load node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : cvqcPrivate2_ChildKeys v) (b : Fin 14 → UseDecodedRecord)
    (η : cvqcPrivate2_Children v → P.cvqcPrivate2_Passive node member → ℂ)
    (F : NativePacketPathFields n) (G : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let p := originalNodeUsePads node member tr K child
    let A := originalSyndromePaddedAux π (originalNodeCheckKeys K) (clearSyndromeAncillas v)
    let g := P.originalNodeLoadedSpectators node member
    let passive (t : P.cvqcPrivate2_Spectator node member) : P.cvqcPrivate2_Passive node member := (t.1,t.2.2)
    let h := P.originalNodeLoadedDecoderAuxiliary node member π (originalNodeDecoderKeys K)
    let ξ := P.originalNodeClearWorkingInput node member η
    let bare (a : NativeUseLayerBareRegister v 0 (P.cvqcPrivate2_Load node member)) :=
      let t := nativeUseLayerBareMapRef v 0 g a
      P.originalLoadedAncillaryAmplitude node member A a.2 *
        (h t.2 * ξ (nativeUseLayerBareMapRef v 0 passive t))
    let padded := nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseLayerFutureTensor v split tr b 0 bare
    answerOperator (F.step 0) (F.msg 0) (F.raw 0) *ᵥ
        (G *ᵥ P.originalNodeArbitraryCipherColumn node member split tr π K child b η) =
      P.originalNodeEncoderOuter node member split tr F G *ᵥ padded := by
  intro p A g passive h ξ bare padded
  let χ := P.cvqcPrivate2_originalNodePreparedJoint node member π K η
  let run (φ : NativeUseLayerBareRegister v 0 (P.cvqcPrivate2_Load node member) → ℂ) :=
    P.originalNodeEncoderOuter node member split tr F G *ᵥ
      (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ nativeUseLayerFutureTensor v split tr b 0 φ)
  calc
    _ = run (P.originalNodeJointLoadedBare node member χ) :=
      P.originalNodeEncoderOuter_namedJointLoaded node member split tr π K child b F G χ
    _ = run bare := congrArg run (P.cvqcPrivate2_originalNodePreparedJoint_bare node member π K η)

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end


