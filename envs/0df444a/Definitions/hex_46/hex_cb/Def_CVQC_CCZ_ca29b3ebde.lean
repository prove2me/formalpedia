-- Prove2me | Definitions.hex_46.hex_cb.Def_CVQC_CCZ_ca29b3ebde
-- name    : CVQC_CCZ_ca29b3ebde
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:21:26.775728+00:00
-- url     : https://prove2.me/theorems/46cb22df-cda4-5a6c-9360-b93cadfd88d0
-- title:
--   CCZ Native Original One Bad Use Input Mass
-- statement:
--   - **CCZ Native Original One Bad Use Input Mass.** The original one-bad child product has exactly the incoming bad child's norm. The unchanged thirteen authenticated children are independent and normalized in their original clear charts.
--   - **CCZ Native Original Selected Node Command.** Each actual verifier instruction along a strict original node path equals the instruction on the fixed public member table. The proof uses only child input placements and member bits that have arrived.
--   - **CCZ Native Original First High Use Zero.** The first original high use location kills each compatible clear row at a trap hit. The arbitrary child and the complete coherent reference are present in the very same physical clear row.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOneBadUseInputMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadUseInputMass.lean), [Lem_QSampVerif_CCZNativeOriginalSelectedNodeCommand](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalSelectedNodeCommand.lean), [Lem_QSampVerif_CCZNativeOriginalFirstHighUseZero](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFirstHighUseZero.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadUseInputMass.lean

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

import Definitions.hex_b7.hex_a1.Def_CVQC_CCZ_5d649bde68
import Definitions.hex_d9.hex_66.Def_CVQC_CCZ_69e569e8a3
import Definitions.hex_bb.hex_84.Def_CVQC_CCZ_a9cecae2af
import Definitions.hex_51.hex_a3.Def_CVQC_CCZ_9d90f37bbf
import Definitions.hex_9d.hex_08.Def_CVQC_CCZ_f2bdc1e53f


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadUseInputMass


set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate1_Good := NativeUseOtherInvocations
private abbrev cvqcPrivate1_Children (v : ℕ) := Fin 14 → RegisterBasis v 3

/-- The original one-bad child product has exactly the incoming bad
child's norm. The unchanged thirteen authenticated children are
independent and normalized in their original clear charts. -/
theorem originalNodeOneBadChildColumn_weight {v : ℕ} (bad : Fin 14) (magic : CoordinateTriple v → ℂ) :
    nativePlainMass (fun x => originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) x ()) = nativePlainMass magic := by
  let good : RegisterBasis v 3 → ℂ := authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)
  let f (i : Fin 14) (r : RegisterBasis v 3) := if i = bad then magic r else good r
  have hTerm (x : cvqcPrivate1_Children v) : (∏ i : Fin 14, f i (x i)) =
      originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) x () := by
    rw [Fintype.prod_eq_mul_prod_compl bad]
    rw [Finset.prod_subtype ({bad}ᶜ) (fun i => by simp : ∀ i, i ∈ ({bad}ᶜ : Finset (Fin 14)) ↔ i ≠ bad)]
    simp only [f,if_pos rfl,originalNodeOneBadChildColumn,mul_one]
    apply congrArg (magic (x bad) * ·)
    exact Finset.prod_congr rfl fun i _ => if_neg i.2
  let w (i : Fin 14) (r : RegisterBasis v 3) := ‖f i r‖ ^ 2
  have hGood (i : cvqcPrivate1_Good bad) : (∑ r, w i r) = 1 := by
    simp only [w,f,if_neg i.2]
    exact authenticatedMagicColumn_weight _ _
  have hOther : (∏ i ∈ ({bad}ᶜ : Finset (Fin 14)), ∑ r : RegisterBasis v 3, w i r) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    exact hGood ⟨i,by simpa using hi⟩
  unfold nativePlainMass
  calc
    _ = ∑ x : cvqcPrivate1_Children v, ∏ i : Fin 14, w i (x i) := Finset.sum_congr rfl fun x _ => by
      dsimp only
      rw [← hTerm,norm_prod,← Finset.prod_pow]
    _ = ∏ i : Fin 14, ∑ r : RegisterBasis v 3, w i r := (Fintype.prod_sum w).symm
    _ = _ := by
      rw [Fintype.prod_eq_mul_prod_compl bad,hOther,mul_one]
      simp only [w,f,eq_self,if_true]

/-- The one-bad original local use input coefficient in the physical
encoder's flagged-coordinate chart. -/
noncomputable def originalNodeOneBadUseCoefficient (v : ℕ) (bad : Fin 14)
    (a : CoordinateTriple v) (d : NativeUseOtherData bad) (_ : Unit) : ℂ :=
  encodeTrapCoordinate v (fun l t => oneBadOuterLogicalInput bad
    (fun _ (_ : Unit) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6) l d t) a ()

/-- The exact normalized prepared original node supplies the one-bad
input of the high injection theorem, with no weight loss. -/
theorem originalNodeOneBadUseCoefficient_weight {v : ℕ} (bad : Fin 14) (magic : CoordinateTriple v → ℂ) :
    nativePlainMass (nativeUseOneBadBareInput v bad magic (originalNodeOneBadUseCoefficient v bad)) = nativePlainMass magic := by
  have h := originalNodeBareWorkingColumn_oneBad v bad magic (fun _ : Unit => (1 : ℂ))
  simp only [mul_one] at h
  change originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1)) =
    nativeUseOneBadBareInput v bad magic (originalNodeOneBadUseCoefficient v bad) at h
  rw [← h]
  have hUnit (u : cvqcPrivate1_Children v) (r : Unit) : originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) u r =
      originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) u () := by cases r; rfl
  rw [show originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) =
    (fun u (_ : Unit) => originalNodeOneBadChildColumn v bad magic (fun _ : Unit => 1) u ()) from funext fun u => funext (hUnit u),
    CCZGlobalPreparationLayout.originalNodeBareWorkingColumn_weight,originalNodeOneBadChildColumn_weight]

/-- The same original input carries an arbitrary undecomposed passive
amplitude through the one-bad physical use decomposition. -/
theorem originalNodeOneBadUseCoefficient_input {v : ℕ} {R : Type*} (bad : Fin 14)
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ) :
    originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic η) =
      nativeUseOneBadBareInput v bad magic (fun a d r => η r * originalNodeOneBadUseCoefficient v bad a d ()) := by
  rw [originalNodeBareWorkingColumn_oneBad]
  apply congrArg (nativeUseOneBadBareInput v bad magic)
  funext a d r
  unfold originalNodeOneBadUseCoefficient encodeTrapCoordinate oneBadOuterLogicalInput encodeThree
  simp only [Finset.mul_sum,mul_left_comm (η r),mul_comm (η r) ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6),mul_ite,mul_zero]

/-- The cut used by the early-use first-high bound is exactly the
original clear physical use row with the independently retained
terminal working and lower pad tables. -/
theorem originalNodeOneBadUseAcceptedTrace_eq {v : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (bad : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ)
    (G : Matrix O (NativeUseLayerRegister v split tr (14*10) R) ℂ) :
    let N := 14*10
    let L := Fin 14 → Fin 3 → Report v × Report v
    let D := Fin 14 → UseDiscardedPads (Report v × Report v)
    let ξ := originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic η)
    nativeUseOneBadInjectionAcceptedTrace v split tr π raw bad q magic (originalNodeOneBadUseCoefficient v bad) η G =
      ∑ b : Fin 14 → UseDecodedRecord,
        ∑ y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
          (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N,
          let ψ := nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ
          ((Fintype.card L : ℝ)⁻¹ * (Fintype.card D : ℝ)⁻¹) *
            ∑ l : L, ∑ d : D, nativePlainMass (G *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ)) := by
  intro N L D ξ
  unfold nativeUseOneBadInjectionAcceptedTrace
  rw [← originalNodeOneBadUseCoefficient_input]
  rfl

/-- At a first high original use read, the actual physical accepted
use trace has the checked trap zero and the uniform carried reference
charge. The flagged child is the actual arbitrary physical input. -/
theorem originalNodeOneBadUseFirstHigh_physical {v : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (bad : Fin 14)
    (q : FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10))
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ)
    (G : Matrix O (NativeUseLayerRegister v split tr (14*10) R) ℂ)
    (syn : SyndromeRegisters (Pad (Positions v))) (decoder : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn decoder = some (.inl j))
    (hMagic : nativePlainMass magic ≤ 1) :
    let N := 14*10
    let L := Fin 14 → Fin 3 → Report v × Report v
    let D := Fin 14 → UseDiscardedPads (Report v × Report v)
    let ξ := originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic η)
    (∑ b : Fin 14 → UseDecodedRecord,
        ∑ y : FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
          (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N,
          let ψ := nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ
          ((Fintype.card L : ℝ)⁻¹ * (Fintype.card D : ℝ)⁻¹) *
            ∑ l : L, ∑ d : D, nativePlainMass (G *ᵥ (nativeUseLayerTerminalPadMatrix v split tr π l d *ᵥ ψ))) ≤
      if (oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn decoder (.inl j)).map π.symm.toEmbedding ⊆
        (oneBadReadBasis (split := split) (bad := bad) (.inl j)).unchecked then
        refMass (nativeUseLayerTerminalReference v split tr η) G else 0 := by
  intro N L D ξ
  rw [← originalNodeOneBadUseAcceptedTrace_eq split tr π raw bad q magic η G]
  exact nativeUseOneBadInjection_firstHigh_ref_le v split tr π raw bad q magic (originalNodeOneBadUseCoefficient v bad) η G
    syn decoder j hFirst (by rwa [originalNodeOneBadUseCoefficient_weight])

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalSelectedNodeCommand


set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8500

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeProgramEncoding NativeFixedTranscript
open scoped Classical

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
  (P : CCZGlobalPreparationLayout v depth ambient before after)

private theorem cvqcPrivate2_useReadPlace_literalInputs
    (node : CCZTreeNode depth) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (m fixed : CCZPublicMembers depth) (i : Fin 14) (s : Fin 10)
    (hKnown : ∀ g, (cczUseControlCut g).val ≤ s.val → m node i g = fixed node i g)
    (hInputs : ∀ r, node.useInputPacket m i r = node.useInputPacket fixed i r) :
    P.useReadPlace node m split tr i s = P.useReadPlace node fixed split tr i s := by
  apply Function.Embedding.ext
  rintro ⟨r,p⟩
  change P.place (node.resolveUseAddress m i
      (resolveUsePacket (m node) (cczUseReadRole split tr i s r)),p) =
    P.place (node.resolveUseAddress fixed i
      (resolveUsePacket (fixed node) (cczUseReadRole split tr i s r)),p)
  rw [cczUseReadRole_agrees split tr (m node) (fixed node) i s hKnown]
  cases h : resolveUsePacket (fixed node) (cczUseReadRole split tr i s r) with
  | inl a => exact congrArg (fun x => P.place (x,p)) (hInputs a)
  | inr a => rfl

/-- Each actual verifier instruction along a strict original node path
equals the instruction on the fixed public member table. The proof
uses only child input placements and member bits that have arrived. -/
theorem roundEval_onOriginalSelectedPath
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth) (first : ℕ)
    (digits : ∀ w ∈ P.keys, w.length ≤ 2)
    (advance : Fin cczDistillationNodeRounds → Str → NativeCCZKeyState v → Option (NativeCCZKeyState v))
    (raw : Fin cczDistillationNodeRounds → Str) (seed : NativeCCZKeyState v) (final : RegisterKeys v 42)
    (path : P.HonestCCZNodeLiteralPath node fixed first digits advance raw seed final)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (k : Fin cczDistillationNodeRounds) :
    P.roundEval split tr node (cczStateMembers first (path.state k.castSucc).verifierState) k =
      P.roundEval split tr node fixed k := by
  rcases literalNodeRoundCases k with rfl | ⟨i,s,rfl⟩ | rfl | rfl | ⟨g,hg⟩
  · rfl
  · let m := cczStateMembers (depth := depth) first (path.state (useNodeRound i s).castSucc).verifierState
    have hRound : cczDistillationRoundAt (useNodeRound i s) = .use i s := cczDistillationRoundAt_use i s
    simp only [CCZGlobalPreparationLayout.roundEval,hRound]
    change packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node m split tr i s) =
      packetCliffordEval (cczUseReadGateWord s) (cczUseReadWord s) (P.useReadPlace node fixed split tr i s)
    rw [P.cvqcPrivate2_useReadPlace_literalInputs node split tr m fixed i s (path.known i s) (path.inputs i s)]
  · have h := path.static ⟨141,by decide⟩ (by decide)
    change nativeSyndromeEval (CCZTreeNode.placePackets (node.syndromePacket _) P.place) =
      nativeSyndromeEval (CCZTreeNode.placePackets (node.syndromePacket fixed) P.place)
    simp only [CCZTreeNode.syndromePacket,h]
  · have h := path.static ⟨142,by decide⟩ (by decide)
    change nativeOuterDecoderEval (CCZTreeNode.placePackets (node.decoderInputPacket _) P.place) =
      nativeOuterDecoderEval (CCZTreeNode.placePackets (node.decoderInputPacket fixed) P.place)
    simp only [CCZTreeNode.decoderInputPacket,CCZTreeNode.syndromePacket,h]
  · let j : Fin cczDistillationNodeRounds := ⟨143+g.val,Nat.add_lt_add_left g.isLt 143⟩
    rw [show k = j from Fin.ext hg]
    have h := path.static j (by dsimp [j]; omega)
    have hRound : cczDistillationRoundAt j = .decoderH g := cczDistillationRoundAt_hadamard g
    simp only [CCZGlobalPreparationLayout.roundEval,hRound]
    change nativeBellReadEval (pairs := 1) (CCZTreeNode.placePackets (cczDecoderBellPacket node _ g) P.place) =
      nativeBellReadEval (pairs := 1) (CCZTreeNode.placePackets (cczDecoderBellPacket node fixed g) P.place)
    simp only [cczDecoderBellPacket,h]

/-- The original node's fixed-member native instructions, used with
the same raw adaptive replies as its accepted verifier trajectory. -/
noncomputable def originalCCZSelectedNodeNext
    (node : CCZTreeNode depth) (fixed : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (start gates reports cap : ℕ)
    (history : Transcript) : Str :=
  if hk : history.length-start < cczDistillationNodeRounds then
    let k : Fin cczDistillationNodeRounds := ⟨history.length-start,hk⟩
    (evalProgram ambient gates reports (P.roundEval split tr node fixed k)
      (P.roundEval_wires split tr node fixed k).le).take cap
  else []

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFirstHighUseZero


set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 6400
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate3_N := 14*10
private abbrev cvqcPrivate3_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 cvqcPrivate3_N
private abbrev cvqcPrivate3_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 cvqcPrivate3_N

/-- The first original high use location kills each compatible clear
row at a trap hit. The arbitrary child and the complete coherent
reference are present in the very same physical clear row. -/
theorem originalNodeOneBadUseClearRow_firstHigh_zero {v : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord)
    (bad : Fin 14) (q : cvqcPrivate3_Mask v) (y : cvqcPrivate3_Outcomes v split tr π raw b)
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ)
    (syn : SyndromeRegisters (Pad (Positions v))) (d : Fin 11 → Pad (Positions v) × Pad (Positions v))
    (j : {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad})
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn d = some (.inl j))
    (hTrap : ¬ (oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn d (.inl j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inl j)).unchecked) :
    nativeUseLayerPhysicalClearRead v split tr π raw b q y
      (originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic η)) = 0 := by
  let I := CoordinateTriple v × NativeUseOtherData bad
  let coeff (a : CoordinateTriple v) (o : NativeUseOtherData bad) (r : R) :=
    η r * originalNodeOneBadUseCoefficient v bad a o ()
  let z (a : I) := nativeUseOneBadInputColumns v split tr b bad
    (nativeUseOneBadMagicColumn v split tr (b bad) bad magic a.1) a.2
  let ext (a : I) := coeff a.1 a.2
  have hg (i : Fin 14) (hi : i ≠ bad) (a : I) :
      NativeUseLocalCanonical v split tr (b i) (nativeUseLayerStage 0 i) (z a i) :=
    nativeUseOneBadInputColumns_good v split tr b bad magic a i hi
  unfold nativeUseLayerPhysicalClearRead
  rw [originalNodeOneBadUseCoefficient_input,nativeUseOneBadBareInput_loads]
  exact nativeUseLayerPlain_oneBad_firstHighInjection_zero (Ref := R) (I := I)
    v split tr π raw b bad q syn d j hFirst hTrap y z ext hg

end QSampVerif.TriorthogonalCCZ

end


