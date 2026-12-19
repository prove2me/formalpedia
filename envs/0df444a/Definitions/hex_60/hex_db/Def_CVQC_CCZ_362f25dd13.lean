-- Prove2me | Definitions.hex_60.hex_db.Def_CVQC_CCZ_362f25dd13
-- name    : CVQC_CCZ_362f25dd13
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:17:09.310583+00:00
-- url     : https://prove2.me/theorems/60db56b7-b415-535a-89a2-e3eee36c5333
-- title:
--   CCZ Native Original One Bad Decoder High
-- statement:
--   - **CCZ Native Original One Bad Decoder High.** The exact original accepted reconstructed-tail trace in one fixed outer Fourier history, with both original independent retained pad books averaged inside each admitted physical refinement.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOneBadDecoderHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadDecoderHigh.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadDecoderHigh.lean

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

import Definitions.hex_d2.hex_51.Def_CVQC_CCZ_0b526b9bcf
import Definitions.hex_05.hex_d6.Def_CVQC_CCZ_e029e75e6c
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6



set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 8600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Ret := P.OriginalDecoderRetainedBasis node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member
private abbrev Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)
private abbrev N := 14*10
private abbrev Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 N
private abbrev SynWord (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev Syn (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 N

private theorem originalNodeOneBadCoeff_lowerWeight
    (c : (Fin 14 → RegisterBasis v 6) → ℂ) :
    nativePlainMass (fun z : SyndromeRetiredBank v => c (fun i j => z (i,j))) =
      ∑ l : Fin 14 → RegisterBasis v 6, ‖c l‖ ^ 2 :=
  (Equiv.curry (Fin 14) (Fin 6) (Report v)).sum_comp (fun l => ‖c l‖ ^ 2)

private theorem originalOneBadDecoderReference_nonneg {w : ℕ} {R B : Type*} [Fintype R] [Fintype B]
    (ρ : Matrix (OriginalDecoderPadReference w R) (OriginalDecoderPadReference w R) ℂ)
    (G : Matrix B (OriginalDecoderPadReference w R) ℂ) (hρ : ρ.PosSemidef) :
    0 ≤ originalDecoderReferenceMass ρ G :=
  (Complex.nonneg_iff.mp (hρ.mul_mul_conjTranspose_same G).trace_nonneg).1

/-- The exact original accepted reconstructed-tail trace in one fixed
outer Fourier history, with both original independent retained pad books
averaged inside each admitted physical refinement. -/
noncomputable def originalNodeOneBadDecoderMass {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v)
    (bad : Fin 14) (q : Mask v) (syn : Syn v) (d : OriginalDecoderPauliTape v)
    (magic : CoordinateTriple v → ℂ)
    (η : P.Passive node member → ℂ)
    (G : Matrix (Qubits n) (OriginalDecoderPadReference v (P.Ext node member)) ℂ) : ℝ :=
    let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
    let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
    let ξ := P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)
    let D (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
      P.originalNodeArbitraryDecoderData node member split tr
        (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
    let φ (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
      P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π
        (s+(nativeOriginalSyndromeMaskEquiv v syn).1) (D b y))
    (∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : Outcomes v split tr π raw b,
      (Fintype.card (Lower v) : ℝ)⁻¹ * ∑ l : Lower v,
        (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ * ∑ o : OriginalDecoderOutsidePads v,
          ∑ decoded : Fin 11 → BellLabel, originalDecoderRetainedTrace π cap F decoded d (φ s b y)
            (originalDecoderWithExternalReference G (U l)) o)

/-- At a first high original Bell cut the complete one-bad accepted
clear refinement sum keeps the same physical reference charge and is
zero on permutations whose actual effective fault hits a checked trap. -/
theorem originalNodeOneBadDecoderFirstHigh_fixedTape {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v)
    (bad : Fin 14) (q : Mask v) (syn : Syn v) (d : OriginalDecoderPauliTape v) (j : Fin 11 × Fin 2)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (magic : CoordinateTriple v → ℂ)
    (η : P.Passive node member → ℂ) (G : Matrix (Qubits n) (OriginalDecoderPadReference v (P.Ext node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hMagic : nativePlainMass magic ≤ 1)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some (.inr j)) :
    let L := P.originalDecoderLowerBasis node member
    let E := P.originalNodeParentReferenceEquiv node member split tr
    let η₀ (r : P.Rest node member) := η (E r).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η₀)).submatrix L L
    let μ := originalDecoderReferenceMass
      (liveReference (OriginalDecoderOutsideData → Report v) (liveReference (RegisterBasis v 11) Ω)) G
    P.originalNodeOneBadDecoderMass node member split tr π cap F raw bad q syn d magic η G ≤
      if (oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
        (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) (.inr j)).map π.symm.toEmbedding ⊆
        (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked then μ else 0 := by
  intro L E η₀ Ω μ
  unfold originalNodeOneBadDecoderMass
  dsimp only
  let test := (oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
    (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) (.inr j)).map π.symm.toEmbedding ⊆
    (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
  have hUse (i : NativeUseOtherInvocations bad) : nativeUseLayerLocallyLow v i 0 N q :=
    firstOneBadHighRead_decoder_locallyLow v split bad i i.2 q syn _ j hFirst
  let c (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
    originalNodeOneBadBellScalar split tr π raw b bad q y magic s syn
  let f (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b)
      (z : SyndromeRetiredBank v) := c s b y (fun i j => z (i,j))
  let U (l : Lower v) := P.originalDecoderExternalLowerPad node member π l
  let T := nativeUseLayerTerminalEquiv v split tr (P.Passive node member)
  let ξ := P.originalNodeClearWorkingInput node member (originalNodeOneBadChildColumn v bad magic η)
  let D (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
    P.originalNodeArbitraryDecoderData node member split tr
      (fun w r => nativeUseLayerPhysicalClearRead v split tr π raw b q y ξ (T.symm (w,r)))
  let φ (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
    P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π
      (s+(nativeOriginalSyndromeMaskEquiv v syn).1) (D b y))
  let r (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :=
    (Fintype.card (Lower v) : ℝ)⁻¹ * ∑ l : Lower v,
      (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ * ∑ o : OriginalDecoderOutsidePads v,
        ∑ decoded : Fin 11 → BellLabel, originalDecoderRetainedTrace π cap F decoded d (φ s b y)
          (originalDecoderWithExternalReference G (U l)) o
  have hCell (s : SynWord v) (hs : s ∈ nativeOriginalSyndromeAccept v π)
      (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :
      r s b y ≤ if test then nativePlainMass (f s b y) * μ else 0 := by
    have hRows := P.originalNodeOneBadBellInput_rows node member split tr π raw b bad q y hUse aux magic η s syn hs
    dsimp only at hRows
    let η' (a : P.Ext node member) := f s b y (L a).1 * η₀ (L a).2
    have hη (a : P.Ext node member) :
        c s b y (P.originalUseDecoderLowerBank node member a) *
          η (P.originalNodeDecoderPassiveSpectators node member split tr a) = η' a := by
      let p := L a
      have h := P.originalNodeLowerCoefficient_passive node member split tr (c s b y) η p.1 p.2
      dsimp only at h
      have he : L.symm (p.1,p.2) = a := L.symm_apply_apply a
      rw [he] at h
      exact h
    have hφ : φ s b y = originalDecoderReconstructedRows π bad syn η' := by
      refine hRows.trans ?_
      apply congrArg (originalDecoderReconstructedRows π bad syn)
      funext a
      rw [← hη]
      simp only [c,originalNodeOneBadBellScalar,mul_assoc]
    unfold r
    rw [hφ]
    exact P.originalDecoderLowerRetained_allLabels_uniformBound node member π cap F d split bad
      (nativeUseLayerTapeTable v q) syn (f s b y) η₀ G hWidth j
  have hPos : 0 ≤ μ := by
    have hΩ : Ω.PosSemidef := (liveReference_pos _ (Matrix.posSemidef_vecMulVec_self_star η₀)).submatrix L
    have hρ := liveReference_pos (L := OriginalDecoderOutsideData → Report v) _ (liveReference_pos (L := RegisterBasis v 11) _ hΩ)
    exact originalOneBadDecoderReference_nonneg _ G hρ
  change (∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b, ∑ y, r s b y) ≤ if test then μ else 0
  by_cases ht : test
  · rw [if_pos ht]
    calc
      _ ≤ ∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b, ∑ y, nativePlainMass (f s b y) * μ := by
        exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ => by
          simpa only [if_pos ht] using hCell s hs b y
      _ = (∑ s ∈ nativeOriginalSyndromeAccept v π, ∑ b, ∑ y, nativePlainMass (f s b y)) * μ := by
        simp only [Finset.sum_mul]
      _ ≤ μ := by
        have h := originalNodeOneBadBellScalar_total_le v split tr π raw bad q magic syn hUse hMagic
        have he (s : SynWord v) (b : Fin 14 → UseDecodedRecord) (y : Outcomes v split tr π raw b) :
            nativePlainMass (f s b y) = _ := originalNodeOneBadCoeff_lowerWeight (c s b y)
        simp only [he,f,c]
        exact (mul_le_mul_of_nonneg_right h hPos).trans_eq (one_mul _)
  · rw [if_neg ht]
    calc
      _ ≤ ∑ _ ∈ nativeOriginalSyndromeAccept v π, ∑ b : Fin 14 → UseDecodedRecord,
          ∑ _ : Outcomes v split tr π raw b, (0 : ℝ) := by
        exact Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun y _ => by
          simpa only [if_neg ht] using hCell s hs b y
      _ = _ := by simp only [Finset.sum_const_zero]

/-- Averaging the original code permutation at its first high
decoder read gives the actual authentication factor. The full raw
replies and Fourier tape are fixed during this permutation average. -/
theorem originalNodeOneBadDecoderFirstHigh_permAverage {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (cap : ℕ) (F : NativePacketPathFields n)
    (raw : Fin 14 → UseRawRecord v)
    (bad : Fin 14) (q : Mask v) (syn : Syn v) (d : OriginalDecoderPauliTape v) (j : Fin 11 × Fin 2)
    (aux : Equiv.Perm (Positions v) → UseAuxiliaryPads (Pad (Positions v)))
    (magic : Equiv.Perm (Positions v) → CoordinateTriple v → ℂ)
    (η : P.Passive node member → ℂ) (G : Matrix (Qubits n) (OriginalDecoderPadReference v (P.Ext node member)) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hMagic : ∀ π, nativePlainMass (magic π) ≤ 1)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some (.inr j)) :
    let L := P.originalDecoderLowerBasis node member
    let E := P.originalNodeParentReferenceEquiv node member split tr
    let η₀ (r : P.Rest node member) := η (E r).2
    let Ω := (liveReference (SyndromeRetiredBank v) (amplitudeDensity η₀)).submatrix L L
    let μ := originalDecoderReferenceMass
      (liveReference (OriginalDecoderOutsideData → Report v) (liveReference (RegisterBasis v 11) Ω)) G
    (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ *
      (∑ π : Equiv.Perm (Positions v),
        P.originalNodeOneBadDecoderMass node member split tr π cap F raw bad q syn d (magic π) η G) ≤
      μ * (2/3 : ℝ)^(3^v) := by
  intro L E η₀ Ω μ
  let S := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) syn
    (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) (.inr j)
  let B : Finset (Positions v) := (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
  let mass (π : Equiv.Perm (Positions v)) :=
    P.originalNodeOneBadDecoderMass node member split tr π cap F raw bad q syn d (magic π) η G
  have hHigh : 3^v ≤ S.card :=
    (firstOneBadHighRead_some v split bad (nativeUseLayerTapeTable v q) syn
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) (.inr j) hFirst).1
  have hCard : B.card = 2 * 7^v := by
    simp [B,MeasurementBasis.unchecked,
      Finset.card_erase_of_mem (Finset.mem_univ ((oneBadReadBasis (split := split) (bad := bad) (.inr j)).trapSlot))]
  have hPos : 0 ≤ μ := by
    have hΩ : Ω.PosSemidef := (liveReference_pos _ (Matrix.posSemidef_vecMulVec_self_star η₀)).submatrix L
    have hρ := liveReference_pos (L := OriginalDecoderOutsideData → Report v) _ (liveReference_pos (L := RegisterBasis v 11) _ hΩ)
    exact originalOneBadDecoderReference_nonneg _ G hρ
  change (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * (∑ π, mass π) ≤ _
  rw [← Equiv.sum_comp (Equiv.symmEquiv (Positions v) (Positions v))]
  apply highWeightMeasurement_mass_le (7^v) (3^v) (by simp) S B hHigh hCard μ hPos
  intro π
  simpa only [Equiv.symmEquiv,Equiv.coe_fn_mk,Equiv.symm_symm] using
    P.originalNodeOneBadDecoderFirstHigh_fixedTape node member split tr π.symm cap F raw
      bad q syn d j (aux π.symm) (magic π.symm) η G hWidth (hMagic π.symm) hFirst

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


