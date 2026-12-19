-- Prove2me | Definitions.hex_32.hex_93.Def_CVQC_CCZ_591866cd14
-- name    : CVQC_CCZ_591866cd14
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:59:42.869635+00:00
-- url     : https://prove2.me/theorems/329379d0-2c17-53c1-8281-a30a15550a49
-- title:
--   CCZ Native Original Decoder Good Ensemble
-- statement:
--   - **CCZ Native Original Decoder Good Ensemble.** The original clean coefficient depends on the consumed data and first gadget pads. Both retained pad banks leave its weight unchanged.
--   - **CCZ Native Original Decoder Reconstructed Low.** For one fixed complete original decoder Pauli history, its actual clear reconstructed rows yield the original authenticated magic column exactly when the effective history passes the trap checks.
--   - **CCZ Native Original Joint Children.** The entire original 84-packet working pad acts as the original signed coordinate permutation, also on jointly correlated child data.
--   - **CCZ Native Original Arbitrary Node Active Density.** The original decoder's clear row, with the active original pad and the inactive decoder coordinates traced out.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderGoodEnsemble](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderGoodEnsemble.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedLow](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedLow.lean), [Lem_QSampVerif_CCZNativeOriginalJointChildren](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalJointChildren.lean), [Lem_QSampVerif_CCZNativeOriginalArbitraryNodeActiveDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalArbitraryNodeActiveDensity.lean), [Lem_QSampVerif_CCZNativeOriginalCompleteRetirementReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCompleteRetirementReference.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderLowRetire](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderLowRetire.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderGoodEnsemble.lean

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

import Definitions.hex_19.hex_ad.Def_CVQC_CCZ_017667deef
import Definitions.hex_b9.hex_fe.Def_CVQC_CCZ_7f5201bdb0
import Definitions.hex_10.hex_d1.Def_CVQC_CCZ_d7e8704494
import Definitions.hex_04.hex_30.Def_CVQC_CCZ_c03914bed3
import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_8e.hex_65.Def_CVQC_CCZ_9795cc3f39
import Definitions.hex_b3.hex_95.Def_CVQC_CCZ_eff0d1be22
import Definitions.hex_ea.hex_a1.Def_CVQC_CCZ_1c6ce82855
import Definitions.hex_f1.hex_78.Def_CVQC_CCZ_7305a0d185


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderGoodEnsemble


set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 1100
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate1_InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev cvqcPrivate1_InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The original clean coefficient depends on the consumed data and
first gadget pads. Both retained pad banks leave its weight unchanged. -/
theorem originalDecoderCleanWeight_outside {v : ℕ} (π : Equiv.Perm (Positions v))
    (o t : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) (raw : Fin 11 → BellRecord v) :
    originalDecoderCleanWeight π o b raw = originalDecoderCleanWeight π t b raw := by
  unfold originalDecoderCleanWeight
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with hp
  · simp only [decoderFramePrefix_weight_product,originalDecoderRestoreDataKeys_selected]
    apply Finset.prod_congr rfl
    intro j _
    exact authenticatedHadamardScale_receiver_weight v π (p j).1 (p j).2 (o.2 j) (t.2 j) (raw j)
  · rfl

private theorem cvqcPrivate1_originalDecoderLiveMagicColumn_pad {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) (η : R → ℂ) :
    (packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ
      originalDecoderLiveMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) η =
        originalDecoderLiveMagicColumn π k η := by
  let ψ (b : Qubits 3) (r : R) := (CCZInjection.magicState (b 0,b 1,b 2) : ℂ) * η r
  have hEncode (p : Equiv.Perm (Positions v)) (t : RegisterKeys v 3) (a : RegisterBasis v 3) (r : R) :
      originalDecoderLiveMagicColumn p t η (a,r) = encodeRegister v 3 p t ψ a r := by
    unfold originalDecoderLiveMagicColumn authenticatedMagicColumn encodeRegister
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    exact mul_assoc _ _ _
  funext ⟨a,r⟩
  rw [matrixTensorIdentity_mulVec,packetBankPadMatrix_mulVec,hEncode]
  have h : (fun x (_ : Unit) => originalDecoderLiveMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) η (x,r)) =
      fun x (_ : Unit) => encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ x r :=
    funext fun x => funext fun _ => hEncode _ _ x r
  rw [h]
  exact applyRegisterPads_encodeRegister π k (fun b (_ : Unit) => ψ b r) a ()

attribute [local irreducible] originalDecoderActiveBasis originalDecoderRetainedPad
  originalDecoderActivePadTape originalDecoderFinalActivePadTape originalDecoderFinalOutsidePads
  originalDecoderMagicColumn originalDecoderPlainMagicColumn originalDecoderLiveMagicColumn

/-- Average the retired original decoder keys at fixed live keys. The
ciphertext outer operator is the same, and each of its discarded-report
coefficients acts on the ideal retained triple and unchanged reference. -/
theorem originalDecoderMagicColumn_inactiveAverage {v : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let E := originalDecoderActiveBasis v R
    let H (a : cvqcPrivate1_InactiveReports v) := discardedResourceResidual (G.submatrix id E.symm) a
    let ξ (r : cvqcPrivate1_InactiveKeys v) := originalDecoderMagicColumn π ((originalDecoderFinalActivePadTape π b).symm (r,k)) b η
    (Fintype.card (cvqcPrivate1_InactiveKeys v) : ℂ)⁻¹ • ∑ r : cvqcPrivate1_InactiveKeys v, G * amplitudeDensity (ξ r) * Gᴴ =
      ∑ a : cvqcPrivate1_InactiveReports v, H a * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H a)ᴴ := by
  intro E H ξ
  let ρ := amplitudeDensity (originalDecoderPlainMagicColumn (v := v) η)
  let U (r : cvqcPrivate1_InactiveKeys v) := originalDecoderRetainedPad π ((originalDecoderActivePadTape v).symm (r,k))
    (1 : Matrix R R ℂ)
  let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
  have hξ (r : cvqcPrivate1_InactiveKeys v) : amplitudeDensity (ξ r) = U r * ρ * (U r)ᴴ := by
    let old := (originalDecoderFinalActivePadTape π b).symm (r,k)
    have hFinal : originalDecoderActivePadTape v (originalDecoderFinalOutsidePads π old b) = (r,k) :=
      (originalDecoderActivePadTape_final π old b).trans (Equiv.apply_symm_apply _ _)
    have hO : originalDecoderFinalOutsidePads π old b = (originalDecoderActivePadTape v).symm (r,k) :=
      (originalDecoderActivePadTape v).injective (hFinal.trans (Equiv.apply_symm_apply _ _).symm)
    have h := originalDecoderMagicColumn_finalPad π old b η
    rw [hO] at h
    change ξ r = U r *ᵥ originalDecoderPlainMagicColumn η at h
    rw [h,syndromeDecoderDensity_mulVec]
  have hTrace : traceExtracted (ρ.submatrix E.symm E.symm) =
      amplitudeDensity (originalDecoderLiveMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) η) := by
    dsimp only [ρ]
    unfold originalDecoderPlainMagicColumn
    exact originalDecoderDecodedColumn_traceInactive (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩) η
  have hLive : P * traceExtracted (ρ.submatrix E.symm E.symm) * Pᴴ =
      amplitudeDensity (originalDecoderLiveMagicColumn π k η) := by
    rw [hTrace,← syndromeDecoderDensity_mulVec]
    exact congrArg amplitudeDensity (cvqcPrivate1_originalDecoderLiveMagicColumn_pad π k η)
  have h := originalDecoderInactivePads_outerEnsemble π k ρ G
  dsimp only at h
  simp only [hξ]
  change (Fintype.card (cvqcPrivate1_InactiveKeys v) : ℂ)⁻¹ • ∑ r : cvqcPrivate1_InactiveKeys v, G * (U r * ρ * (U r)ᴴ) * Gᴴ = _
  change _ = ∑ a : cvqcPrivate1_InactiveReports v, H a * (P * traceExtracted (ρ.submatrix E.symm E.symm) * Pᴴ) * (H a)ᴴ at h
  rwa [hLive] at h

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderReconstructedLow


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private abbrev cvqcPrivate2_Word (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- For one fixed complete original decoder Pauli history, its actual
clear reconstructed rows yield the original authenticated magic
column exactly when the effective history passes the trap checks. -/
theorem originalDecoderReconstructedRows_lowWeight_magic {v ambient : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (o : OriginalDecoderOutsidePads v) (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape q))) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape q)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let U := originalDecoderRetainedPauli (Ref := R) (originalDecoderReconstructedOutsidePauli bad syn)
    (Fintype.card (Fin 11 → cvqcPrivate2_Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded
        (originalDecoderAbsolutePauliTape q) (originalDecoderReconstructedRows π bad syn η) (G*T) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) •
          amplitudeDensity ((G*U) *ᵥ originalDecoderMagicColumn π o decoded η)
      else 0 := by
  intro raw pads e f T U
  rw [originalDecoderReconstructedRows_formula]
  exact originalDecoderLiteralClearDensity_oneBad_lowWeight_magic π cap F decoded
    (originalDecoderAbsolutePauliTape q) bad syn o η G hWidth hLow

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalJointChildren


set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode PauliBinary CCZInjection Distillation
open scoped Classical Matrix

private abbrev cvqcPrivate3_Working (v : ℕ) := Fin 14 → RegisterBasis v 6
private abbrev cvqcPrivate3_Children (v : ℕ) := Fin 14 → RegisterBasis v 3

/-- The entire original 84-packet working pad acts as the original
signed coordinate permutation, also on jointly correlated child data. -/
theorem nativeUseInitialWorkingPadMatrix_mulVec {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (φ : cvqcPrivate3_Working v → ℂ) (a : cvqcPrivate3_Working v) :
    let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
    let pull (i : Fin 14) (j : Fin 6) := rawZIndex π (k i j) (a i j)
    let phase (i : Fin 14) (j : Fin 6) := sign ((k i j).z ⬝ᵥ (a i j+(k i j).x))
    (nativeUseInitialWorkingPadMatrix π p *ᵥ φ) a = (∏ i, ∏ j, phase i j) * φ pull := by
  intro k pull phase
  let M := nativeUseInitialWorkingPadMatrix π p
  change (M *ᵥ φ) a = _
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single pull]
  · have h : M a pull = ∏ i, ∏ j, phase i j := by
      unfold M nativeUseInitialWorkingPadMatrix
      simp only [Matrix.of_apply,packetBankPadMatrix,show ∀ i, pull i = fun j => rawZIndex π (k i j) (a i j) from fun _ => rfl]
      simp only [if_true,phase,k]
    exact congrArg (· * φ pull) h
  · intro b _ hb
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hb (funext h))
    have hz : M a b = 0 := by
      unfold M nativeUseInitialWorkingPadMatrix
      simp only [Matrix.of_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact if_neg hi
    simp only [hz,zero_mul]
  · simp

private def cvqcPrivate3_outerWorkingReports {v : ℕ} (a : cvqcPrivate3_Working v) : RegisterBasis v 42 :=
  fun k =>
    let i := (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm k
    a i.2 (i.1.natAdd 3)

private theorem cvqcPrivate3_outerWorkingReports_at {v : ℕ} (a : cvqcPrivate3_Working v) (i : Fin 14) (j : Fin 3) :
    cvqcPrivate3_outerWorkingReports a (transversalAddress i j) = a i (j.natAdd 3) := by
  unfold cvqcPrivate3_outerWorkingReports transversalAddress
  rw [Equiv.symm_apply_apply]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate3_Ref := L.OriginalNodeLoadedReference node member

/-- On the original post-encoder physical placement, the actual
working pad acts on each original child and each encoded data packet
in its own coordinates. The fifteen inputs may carry one coherent
joint clear amplitude. -/
theorem originalNodeInitialWorkingPad_jointChildren
    [Fintype (L.cvqcPrivate3_Ref node member)] [DecidableEq (L.cvqcPrivate3_Ref node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (K : CCZNodeAuxPacket → Pad (Positions v))
    (child : Fin 14 → RegisterKeys v 3) (b : Fin 14 → UseDecodedRecord)
    (ψ : cvqcPrivate3_Children v → RegisterBasis v 42 → L.cvqcPrivate3_Ref node member → ℂ) (x : Qubits ambient) :
    let p := originalNodeUsePads node member tr K child
    let e := L.originalNodeLoadedInputBasis node member split tr
    let E := nativeUseLayerInitialEquiv v split tr (L.cvqcPrivate3_Ref node member)
    let z := E (e x)
    let place := CCZTreeNode.placePackets (cczEncoderPacket node) L.place
    let enc := runThreeBlockCnotKeys outerEncoderGates (originalNodeOuterKeys K)
    let data := (ambientPacketBasis place x).1
    let kids (i : Fin 14) (j : Fin 3) := L.decoderPacketReport x (node.childPacket member i j)
    let kidPull (i : Fin 14) (j : Fin 3) := rawZIndex π (child i j) (kids i j)
    let kidPhase := ∏ i : Fin 14, ∏ j : Fin 3, sign ((child i j).z ⬝ᵥ (kids i j+(child i j).x))
    let φ (a : cvqcPrivate3_Working v) (r : L.cvqcPrivate3_Ref node member) :=
      ψ (fun i j => a i (j.castAdd 3)) (cvqcPrivate3_outerWorkingReports a) r
    let ξ (a : NativeUseLayerRegister v split tr 0 (L.cvqcPrivate3_Ref node member)) :=
      φ (fun i => ((E a).1 i).1) (E a).2 * ∏ i, nativeUseClearResourceTail v split tr (b i) 0 10 ((E a).1 i).2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ξ) (e x) =
      kidPhase * applyRegisterPads π enc (ψ kidPull) data z.2 *
        ∏ i, nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z.1 i).2 := by
  intro p e E z place enc data kids kidPull kidPhase φ ξ
  let a (i : Fin 14) := (z.1 i).1
  let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
  let pull (i : Fin 14) (j : Fin 6) := rawZIndex π (k i j) (a i j)
  let phase (i : Fin 14) (j : Fin 6) := sign ((k i j).z ⬝ᵥ (a i j+(k i j).x))
  have h := nativeUseLayerOriginalPadMatrix_initial_arbitrary v split tr π p b φ (e x)
  dsimp only at h
  change (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ ξ) (e x) =
    (nativeUseInitialWorkingPadMatrix π p *ᵥ (fun u => φ u z.2)) a *
      ∏ i, nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z.1 i).2 at h
  rw [h,nativeUseInitialWorkingPadMatrix_mulVec]
  change ((∏ i, ∏ j, phase i j) * φ pull z.2) * _ = _
  have hA (i : Fin 14) (j : Fin 3) : a i (j.castAdd 3) = kids i j :=
    L.originalNodeLoadedInputBasis_child node member split tr x i j
  have hK (i : Fin 14) (j : Fin 3) : k i (j.castAdd 3) = child i j :=
    originalNodeLoadedWorkingPads_child node member tr K child i j
  have hD (i : Fin 14) (j : Fin 3) : a i (j.natAdd 3) = data (transversalAddress i j) :=
    L.originalNodeLoadedInputBasis_encoder node member split tr x i j
  have hE (i : Fin 14) (j : Fin 3) : k i (j.natAdd 3) = enc (transversalAddress i j) :=
    originalNodeLoadedWorkingPads_encoder node member tr K child i j
  have hKid : (fun i j => pull i (j.castAdd 3)) = kidPull := by
    funext i j
    simp only [pull,kidPull,hA,hK]
  let address : Fin 14 × Fin 3 ≃ Fin 42 := (Equiv.prodComm _ _).trans finProdFinEquiv
  let encoderPull (j : Fin 42) := rawZIndex π (enc j) (data j)
  let encoderPhase (j : Fin 42) := sign ((enc j).z ⬝ᵥ (data j+(enc j).x))
  have hData : cvqcPrivate3_outerWorkingReports pull = encoderPull := by
    funext j
    obtain ⟨⟨i,g⟩,rfl⟩ := address.surjective j
    change cvqcPrivate3_outerWorkingReports pull (transversalAddress i g) = encoderPull (transversalAddress i g)
    rw [cvqcPrivate3_outerWorkingReports_at]
    simp only [pull,encoderPull,hD,hE]
  have hPhase : (∏ i, ∏ j, phase i j) = kidPhase * ∏ j, encoderPhase j := by
    simp only [Fin.prod_univ_add (a := 3) (b := 3),Finset.prod_mul_distrib]
    have hl : (∏ i : Fin 14, ∏ j : Fin 3, phase i (j.castAdd 3)) = kidPhase := by
      simp only [phase,kidPhase,hA,hK]
    have hr : (∏ i : Fin 14, ∏ j : Fin 3, phase i (j.natAdd 3)) = ∏ j, encoderPhase j := by
      simp only [phase,hD,hE]
      change (∏ i, ∏ j, (encoderPhase ∘ address) (i,j)) = ∏ j, encoderPhase j
      exact (Fintype.prod_prod_type (encoderPhase ∘ address)).symm.trans (address.prod_comp encoderPhase)
    rw [hl,hr]
  rw [hPhase]
  unfold φ
  rw [hKid,hData,registerPads_explicit]
  simp only [mul_assoc,encoderPhase,encoderPull]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalArbitraryNodeActiveDensity


set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate4_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate4_BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate4_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate4_InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev cvqcPrivate4_InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

private theorem cvqcPrivate4_decoderClearDensity_conjInstances {v n : ℕ} {R O : Type*}
    (i j : Fintype (OriginalDecoderPadReference v R))
    (d e : DecidableEq (OriginalDecoderPadReference v R))
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (decoded : Fin 11 → BellLabel) (q : ℕ → NativeMeasuredWord (cvqcPrivate4_BellWidth v) × NativeMeasuredWord (cvqcPrivate4_BellWidth v))
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (U : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ) :
    (letI := i; letI := d; originalDecoderLiteralClearDensity π cap F decoded q φ (G * U)) =
      (letI := j; letI := e; originalDecoderLiteralClearDensity π cap F decoded q φ (G * U)) := by
  cases Subsingleton.elim i j
  cases Subsingleton.elim d e
  rfl

theorem decoderActiveDensity_conjInstances {v : ℕ} {R O : Type*}
    [Fintype R]
    (f g : Fintype (OriginalDecoderPadReference v R))
    (d e : DecidableEq (RegisterBasis v 3 × R))
    (T : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ)
    (a : OriginalDecoderPadReference v R → ℂ)
    (E : OriginalDecoderPadReference v R ≃ (OriginalDecoderInactiveSlot → Report v) × RegisterBasis v 3 × R)
    (live : Matrix (RegisterBasis v 3 × R) (RegisterBasis v 3 × R) ℂ)
    (G : Matrix O ((OriginalDecoderInactiveSlot → Report v) × RegisterBasis v 3 × R) ℂ)
    (r : OriginalDecoderInactiveSlot → Report v) :
    (letI := f; letI := d
     let H := discardedResourceResidual G r
     let σ := live * traceExtracted ((amplitudeDensity (T *ᵥ a)).submatrix E.symm E.symm) * liveᴴ
     H * σ * Hᴴ) =
    (letI := g; letI := e
     let H := discardedResourceResidual G r
     let σ := live * traceExtracted ((amplitudeDensity (T *ᵥ a)).submatrix E.symm E.symm) * liveᴴ
     H * σ * Hᴴ) := by
  cases Subsingleton.elim f g
  cases Subsingleton.elim d e
  rfl

/-- The original decoder's clear row, with the active original pad
and the inactive decoder coordinates traced out. -/
noncomputable def originalDecoderNativeActiveRow
    (π : Equiv.Perm (Positions v)) (decoded : Fin 11 → BellLabel) (k : RegisterKeys v 3)
    (a : P.OriginalDecoderRetainedBasis node member → ℂ) :
    Matrix (RegisterBasis v 3 × P.OriginalDecoderExternalReference node member) (RegisterBasis v 3 × P.OriginalDecoderExternalReference node member) ℂ :=
  let E := originalDecoderActiveBasis v (P.OriginalDecoderExternalReference node member)
  let D := originalDecoderReceiverFrame (R := P.OriginalDecoderExternalReference node member) (v := v) decoded
  let live := packetBankPadMatrix π k ⊗ₖ (1 : Matrix (P.OriginalDecoderExternalReference node member) (P.OriginalDecoderExternalReference node member) ℂ)
  live * traceExtracted ((amplitudeDensity (Dᴴ *ᵥ a)).submatrix E.symm E.symm) * liveᴴ

/-- The active arbitrary output of the original syndrome and decoder,
with the discarded ciphertext word and the original native live pad. -/
noncomputable def originalNodeArbitraryTailActiveDensity {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3)
    (D : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (K : cvqcPrivate4_Word v × cvqcPrivate4_Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.cvqcPrivate4_Ref node member) ℂ) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let W := P.originalDecoderFullSyndromePrepare node member
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  let BF := originalNodeFieldSuffix F 143
  let m : ℕ → ℕ := fun _ => cvqcPrivate4_BellWidth v
  let path := originalDecoderLiteralReadPath cap BF π decoded
  let w i := path.select i (path.raw i)
  let test (i : ℕ) (_ : NativeMeasuredWord (cvqcPrivate4_BellWidth v)) := path.accept i
  let Y := FutureUseOutcomes m w test 0 11
  let E := originalDecoderActiveBasis v (P.OriginalDecoderExternalReference node member)
  if 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length then
    ∑ s : cvqcPrivate4_Word v × cvqcPrivate4_Word v, ∑ z ∈ nativeOriginalSyndromeAccept v π,
      let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
      let B := J * K s * Wᴴ
      ∑ d : OriginalDecoderPauliTape v,
        let G := originalDecoderDirectOuter cap BF π decoded d B
        let H (i : cvqcPrivate4_InactiveReports v) := discardedResourceResidual (G.submatrix id E.symm) i
        ∑ y : Y,
          let a := originalDecoderLiteralClearRow π cap BF decoded (originalDecoderAbsolutePauliTape d) φ y
          let σ := P.originalDecoderNativeActiveRow node member π decoded k a
          ∑ i : cvqcPrivate4_InactiveReports v, H i * σ * (H i)ᴴ
  else 0

/-- Retiring the original inactive decoder keys in the actual node
clear expansion leaves the arbitrary coherent parent on its original
three-packet chart. The outer operator depends on the retired native
ciphertext word and every complete original response. -/
theorem originalNodeArbitraryTailClearDensity_active {n : ℕ}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (k : RegisterKeys v 3)
    (D : RegisterBasis v 42 → P.OriginalDecoderExternalReference node member → ℂ)
    (K : cvqcPrivate4_Word v × cvqcPrivate4_Word v → Matrix (Qubits n) (RegisterBasis v 42 × P.cvqcPrivate4_Ref node member) ℂ) :
    let old (i : cvqcPrivate4_InactiveKeys v) := (originalDecoderFinalActivePadTape π decoded).symm (i,k)
    (Fintype.card (cvqcPrivate4_InactiveKeys v) : ℂ)⁻¹ • ∑ i : cvqcPrivate4_InactiveKeys v,
      P.originalNodeArbitraryTailClearDensity node member π cap F decoded (old i) D K =
    P.originalNodeArbitraryTailActiveDensity node member π cap F decoded k D K := by
  intro old
  unfold originalNodeArbitraryTailActiveDensity
  let W := P.originalDecoderFullSyndromePrepare node member
  let J := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
  let BF := originalNodeFieldSuffix F 143
  by_cases hw : 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
  · simp only [originalNodeArbitraryTailClearDensity,hw,if_true]
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro d _
    let φ := P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π (z+s.1) D)
    let G := originalDecoderDirectOuter cap BF π decoded d (J * K s * Wᴴ)
    have H := originalDecoderLiteralClearDensity_inactiveAverage π cap BF decoded (originalDecoderAbsolutePauliTape d) k φ G
    dsimp only [φ,G,BF,J,W,old] at H ⊢
    refine Eq.trans ?_ (Eq.trans H ?_)
    · let mult := (Fintype.card (cvqcPrivate4_InactiveKeys v) : ℂ)⁻¹
      change mult • _ = mult • _
      apply congrArg (fun M : Matrix (Qubits n) (Qubits n) ℂ => mult • M)
      apply Finset.sum_congr rfl
      intro i _
      apply cvqcPrivate4_decoderClearDensity_conjInstances
    · apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro r _
      unfold originalDecoderNativeActiveRow
      apply decoderActiveDensity_conjInstances
  · simp only [originalNodeArbitraryTailClearDensity,hw,if_false,Finset.sum_const_zero,smul_zero]

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCompleteRetirementReference


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (L : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate5_Ref := L.OriginalDecoderRetainedBasis node member
private abbrev cvqcPrivate5_Ext := L.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate5_Input := RegisterBasis v 42 × AmbientPacketReference (L.syndromePlace node member)
private abbrev cvqcPrivate5_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate5_BellWidth (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate5_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v

attribute [local irreducible] nativeOriginalSyndromePrepare originalDecoderFullSyndromePrepare
  originalDecoderJointReference nativePreparedPacketDirectHistoryOperator refMass extendMeasuredReference

private abbrev cvqcPrivate5_Rest := L.OriginalDecoderNoLowerReference node member

/-- Retiring the original lower labels consumes exactly the normalized
reference induced by the original lower-wire basis change. -/
theorem originalDecoderLowerResidual_reference {B : Type*} [Fintype B]
    (Ω : Matrix (RegisterBasis v 3 × L.cvqcPrivate5_Rest node member) _ ℂ)
    (G : Matrix B (RegisterBasis v 3 × L.cvqcPrivate5_Ext node member) ℂ) :
    let E := L.originalDecoderActiveLowerBasis node member
    (∑ l : SyndromeRetiredBank v, refMass Ω (discardedResourceResidual (G.submatrix id E.symm) l)) =
      refMass ((liveReference (SyndromeRetiredBank v) Ω).submatrix E E) G := by
  intro E
  let A := G.submatrix id E.symm
  let T := liveReference (SyndromeRetiredBank v) Ω
  have h := discardedResourceResidual_reconstruct A Ω
  simp only [Complex.ofReal_natCast] at h
  have hTrace : (∑ l : SyndromeRetiredBank v, refMass Ω (discardedResourceResidual A l)) =
      refMass T A := by
    simpa only [refMass,T,liveReference,← Complex.re_sum,← Matrix.trace_sum]
      using congrArg (fun X => (Matrix.trace X).re) h
  exact hTrace.trans (refMass_reindex_columns G T E.symm)

set_option linter.style.haveILetI false in
/-- The literal original thirteen-round tail pulls back the same
reference after retiring both actual ciphertext packet bands. -/
theorem originalNodeAdaptiveTailRetired_reference {n : ℕ}
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ)
    (Ω : Matrix (RegisterBasis v 3 × L.cvqcPrivate5_Rest node member) (RegisterBasis v 3 × L.cvqcPrivate5_Rest node member) ℂ) :
    let V := L.originalDecoderActiveLowerBasis node member
    let Ω' := (liveReference (SyndromeRetiredBank v) Ω).submatrix V V
    let s := step 141
    let i := step 142
    let bell (j : ℕ) := step (143+j)
    let m : ℕ → ℕ := fun _ => cvqcPrivate5_BellWidth v
    letI := nativePacketPauliHistoryFintype m bell 11
    let S : Matrix (cvqcPrivate5_Syn v × L.cvqcPrivate5_Input node member) (Qubits ambient) ℂ := nativeOriginalSyndromePrepare (L.syndromePlace node member)
    let W : Matrix (OriginalDecoderBasis v (L.cvqcPrivate5_Ref node member) 0) (L.cvqcPrivate5_Input node member) ℂ :=
      L.originalDecoderFullSyndromePrepare node member
    let E := originalDecoderFinalBasis v (L.cvqcPrivate5_Ref node member)
    let D := originalDecoderActiveBasis v (L.cvqcPrivate5_Ext node member)
    let Λ := (liveReference (cvqcPrivate5_Inactive v) Ω').submatrix D D
    let J : Matrix (L.cvqcPrivate5_Input node member) (OriginalDecoderBasis v (L.cvqcPrivate5_Ref node member) 0) ℂ :=
      W.conjTranspose * originalDecoderJointReference Λ 0
    let Γ : Matrix (L.cvqcPrivate5_Input node member) (L.cvqcPrivate5_Input node member) ℂ := J * W
    let H : Matrix (Qubits ambient) (cvqcPrivate5_Syn v × L.cvqcPrivate5_Input node member) ℂ :=
      S.conjTranspose * extendMeasuredReference (36*(3*7^v)) Γ
    let T : Matrix (Qubits ambient) (Qubits ambient) ℂ := H * S
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (bell j).outW.length => originalDecoderBellSelector v cap raw
    let prep (j : ℕ) (_ : Transcript) := originalDecoderPrepareAt v (L.cvqcPrivate5_Ref node member) (Equiv.refl _) j
    let syn (raw : Qubits s.outW.length) := initial ++ [(next initial,List.ofFn raw)]
    let inv (raw : Qubits s.outW.length) (r : Qubits i.outW.length) := syn raw ++ [(next (syn raw),List.ofFn r)]
    let K (raw : Qubits s.outW.length) (q : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) :=
      nativePacketResponsePauli s (nativeOriginalSyndromeSelector v cap) (next initial) (G*Sᴴ) raw q
    let A (raw : Qubits s.outW.length) (q : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (r : Qubits i.outW.length) :=
      answerOperator i (next (syn raw)) r * K raw q * Wᴴ
    let endOp (raw : Qubits s.outW.length) (q : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (r : Qubits i.outW.length)
        (hist : NativePacketPauliHistory m bell 11) :=
      nativePreparedPacketDirectHistoryOperator m bell select next (inv raw r) prep (A raw q r) 11 hist
    (∑ raw : Qubits s.outW.length, ∑ q : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v, ∑ r : Qubits i.outW.length,
      ∑ hist : NativePacketPauliHistory m bell 11, ∑ a : cvqcPrivate5_Inactive v, ∑ l : SyndromeRetiredBank v,
        let A := discardedResourceResidual (((endOp raw q r hist).submatrix id E.symm).submatrix id D.symm) a
        refMass Ω (discardedResourceResidual (A.submatrix id V.symm) l)) =
      refMass T G := by
  intro V Ω' s i bell m S W E D Λ J Γ H T select prep syn inv K A endOp
  letI := nativePacketPauliHistoryFintype m bell 11
  let B (raw : Qubits s.outW.length) (q : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (r : Qubits i.outW.length)
      (hist : NativePacketPauliHistory m bell 11) (a : cvqcPrivate5_Inactive v) :=
    discardedResourceResidual (((endOp raw q r hist).submatrix id E.symm).submatrix id D.symm) a
  have hLocal (raw : Qubits s.outW.length) (q : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (r : Qubits i.outW.length)
      (hist : NativePacketPauliHistory m bell 11) (a : cvqcPrivate5_Inactive v) :
      (∑ l : SyndromeRetiredBank v, refMass Ω (discardedResourceResidual ((B raw q r hist a).submatrix id V.symm) l)) =
        refMass Ω' (B raw q r hist a) := L.originalDecoderLowerResidual_reference node member Ω (B raw q r hist a)
  calc
    _ = ∑ raw : Qubits s.outW.length, ∑ q : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v, ∑ r : Qubits i.outW.length,
        ∑ hist : NativePacketPauliHistory m bell 11, ∑ a : cvqcPrivate5_Inactive v, refMass Ω' (B raw q r hist a) :=
      Finset.sum_congr rfl (fun raw _ => Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun r _ =>
        Finset.sum_congr rfl (fun hist _ => Finset.sum_congr rfl (fun a _ => hLocal raw q r hist a)))))
    _ = _ := L.originalNodeAdaptiveTailInactive_reference node member cap step next initial G Ω'

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLowRetire


set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 1800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate6_Word (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev cvqcPrivate6_InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev cvqcPrivate6_InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The older keys on the original decoder output when the common final
live key is held fixed and all retired packet keys vary. -/
private noncomputable def cvqcPrivate6_old {v : ℕ} (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (r : cvqcPrivate6_InactiveKeys v) : OriginalDecoderOutsidePads v :=
  (originalDecoderFinalActivePadTape π b).symm (r,k)

private theorem cvqcPrivate6_originalDecoderWeightedInactiveAverage {v : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (raw : Fin 11 → BellRecord v) (o : OriginalDecoderOutsidePads v) :
    let E := originalDecoderActiveBasis v R
    let H (a : cvqcPrivate6_InactiveReports v) := discardedResourceResidual (G.submatrix id E.symm) a
    (Fintype.card (cvqcPrivate6_InactiveKeys v) : ℂ)⁻¹ • ∑ r : cvqcPrivate6_InactiveKeys v,
      (↑(originalDecoderCleanWeight π (cvqcPrivate6_old π b k r) b raw) : ℂ) •
        amplitudeDensity (G *ᵥ originalDecoderMagicColumn π (cvqcPrivate6_old π b k r) b η) =
      (↑(originalDecoderCleanWeight π o b raw) : ℂ) •
        ∑ a : cvqcPrivate6_InactiveReports v, H a * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H a)ᴴ := by
  intro E H
  have h (r : cvqcPrivate6_InactiveKeys v) : originalDecoderCleanWeight π (cvqcPrivate6_old π b k r) b raw =
      originalDecoderCleanWeight π o b raw := originalDecoderCleanWeight_outside π _ _ b raw
  simp only [h,syndromeDecoderDensity_mulVec,← Finset.smul_sum]
  rw [smul_comm]
  exact congrArg ((↑(originalDecoderCleanWeight π o b raw) : ℂ) • ·)
    (originalDecoderMagicColumn_inactiveAverage π b k η G)

/-- A low-weight all-good decoder component leaves the exact original
live padded magic triple under the same common ciphertext continuation. -/
theorem originalDecoderLiteralClearDensity_lowWeight_retire {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : ℕ → cvqcPrivate6_Word v × cvqcPrivate6_Word v) (k : RegisterKeys v 3) (η : R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (he : ∀ j, (MeasurementBasis.x.flipSupport (originalDecoderHistoryPads q j).1).card < 3^v)
    (hf : ∀ j, (MeasurementBasis.z.flipSupport (originalDecoderHistoryPads q j).2).card < 3^v) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let e j := (originalDecoderHistoryPads q j).1
    let f j := (originalDecoderHistoryPads q j).2
    let P (r : cvqcPrivate6_InactiveKeys v) := originalDecoderRetainedPad π (cvqcPrivate6_old π decoded k r) (1 : Matrix R R ℂ)
    let ψ := originalDecoderEncodedLogicalInput (v := v) (decodedPhaseInput η)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) ψ
    let E := originalDecoderActiveBasis v R
    let H (a : cvqcPrivate6_InactiveReports v) := discardedResourceResidual (G.submatrix id E.symm) a
    let o : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    (Fintype.card (cvqcPrivate6_InactiveKeys v) : ℂ)⁻¹ • ∑ r : cvqcPrivate6_InactiveKeys v,
      (Fintype.card (Fin 11 → cvqcPrivate6_Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded q φ (G*P r) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) •
          ∑ a : cvqcPrivate6_InactiveReports v, H a * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H a)ᴴ
      else 0 := by
  intro raw e f P ψ φ E H o
  have hLowRet (r : cvqcPrivate6_InactiveKeys v) := originalDecoderLiteralClearDensity_lowWeight_magic π cap F decoded q
    (cvqcPrivate6_old π decoded k r) η G hWidth he hf
  dsimp only at hLowRet
  simp only [P,φ,ψ,hLowRet]
  by_cases hb : bellPairHistoryPasses v 11 π e f
  · simp only [e,f,hb,if_true] at *
    exact cvqcPrivate6_originalDecoderWeightedInactiveAverage π decoded k η G raw o
  · simp only [e,f,hb,if_false,Finset.sum_const_zero,smul_zero] at *

/-- Every effective-low one-bad decoder component has exactly the
same accepted physical magic triple after averaging the retired keys.
Its raw-dependent outer Pauli remains on the actual ciphertext side. -/
theorem originalDecoderReconstructedRows_lowWeight_retire {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (q : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape q))) :
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape q)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let P (r : cvqcPrivate6_InactiveKeys v) := originalDecoderRetainedPad π (cvqcPrivate6_old π decoded k r) (1 : Matrix R R ℂ)
    let U := originalDecoderRetainedPauli (Ref := R) (originalDecoderReconstructedOutsidePauli bad syn)
    let E := originalDecoderActiveBasis v R
    let H (a : cvqcPrivate6_InactiveReports v) := discardedResourceResidual ((G*U).submatrix id E.symm) a
    let o : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    (Fintype.card (cvqcPrivate6_InactiveKeys v) : ℂ)⁻¹ • ∑ r : cvqcPrivate6_InactiveKeys v,
      (Fintype.card (Fin 11 → cvqcPrivate6_Word v) : ℂ) • originalDecoderLiteralClearDensity π cap F decoded
        (originalDecoderAbsolutePauliTape q) (originalDecoderReconstructedRows π bad syn η) (G*P r) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) •
          ∑ a : cvqcPrivate6_InactiveReports v, H a * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H a)ᴴ
      else 0 := by
  intro raw pads e f P U E H o
  have hLowRet (r : cvqcPrivate6_InactiveKeys v) := originalDecoderReconstructedRows_lowWeight_magic π cap F decoded q bad syn
    (cvqcPrivate6_old π decoded k r) η G hWidth hLow
  dsimp only at hLowRet
  simp only [P,hLowRet]
  by_cases hb : bellPairHistoryPasses v 11 π e f
  · simp only [e,f,pads,hb,if_true] at *
    exact cvqcPrivate6_originalDecoderWeightedInactiveAverage π decoded k η (G*U) raw o
  · simp only [e,f,pads,hb,if_false,Finset.sum_const_zero,smul_zero] at *

end QSampVerif.TriorthogonalCCZ

end


