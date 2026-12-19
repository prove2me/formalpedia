-- Prove2me | Definitions.hex_44.hex_65.Def_CVQC_CCZ_1ab2a2ec3c
-- name    : CVQC_CCZ_1ab2a2ec3c
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:51:00.347118+00:00
-- url     : https://prove2.me/theorems/44651ae3-21b0-5060-af00-13ec9eaa6200
-- title:
--   CCZ Native Original Decoder Clear Budget
-- statement:
--   - **CCZ Native Original Decoder Clear Budget.** Unpacking and reordering an original physical Bell word preserves all its bits.
--   - **CCZ Native Original Decoder Frame Retire.** The decoded Bell frame in the clear original receiver coordinates. The other data packets and the external reference are unchanged.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderClearBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderClearBudget.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderFrameRetire](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderFrameRetire.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderClearBudget.lean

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

import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_b9.hex_fe.Def_CVQC_CCZ_7f5201bdb0
import Definitions.hex_10.hex_d1.Def_CVQC_CCZ_d7e8704494


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderClearBudget


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate1_Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate1_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate1_Width v)

/-- Unpacking and reordering an original physical Bell word preserves all its bits. -/
theorem originalDecoderClearBell_injective {v : ℕ} (π : Equiv.Perm (Positions v)) :
    Function.Injective (originalDecoderClearBell (v := v) π) := by
  intro a b h
  apply (packBellWords v 1).symm.injective
  funext j
  rw [show j = 0 from Subsingleton.elim j 0]
  let l := (packBellWords v 1).symm a 0
  let r := (packBellWords v 1).symm b 0
  have h' : (l.1 ∘ π,l.2 ∘ π) = (r.1 ∘ π,r.2 ∘ π) := h
  change l = r
  apply Prod.ext
  · funext i
    have e := congrFun (congrArg Prod.fst h') (π.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using e
  · funext i
    have e := congrFun (congrArg Prod.snd h') (π.symm i)
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using e

/-- Summing every raw Bell outcome preserves the exact marginal on
the arbitrary jointly held reference. -/
theorem originalDecoderBell_marginal {v : ℕ} {Ref : Type*}
    (φ : (Fin 11 → BellRecord v) → Ref → ℂ) :
    (∑ w : Fin 11 → BellRecord v, amplitudeDensity (measureRawPairs v 11 φ w)) =
      traceExtracted (amplitudeDensity (fun x : (Fin 11 → BellRecord v) × Ref => φ x.1 x.2)) := by
  let W := bellReadMatrix v 11 (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
  have hW : Wᴴ*W=1 := (bellReadMatrix_unitary v 11 (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)).1
  ext r s
  simp only [Matrix.sum_apply,amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply,traceExtracted,Matrix.of_apply]
  let x := fun a => φ a r
  let y := fun a => φ a s
  have h (a : Fin 11 → BellRecord v) (b : Ref) : (W *ᵥ (fun i => φ i b)) a = measureRawPairs v 11 φ a b :=
    bellReadMatrix_clean v 11 φ a b
  simp only [← h]
  change (W *ᵥ x) ⬝ᵥ star (W *ᵥ y) = x ⬝ᵥ star y
  rw [dotProduct_comm,Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,hW,Matrix.vecMul_one,dotProduct_comm]

/-- The original accepted decoder clear rows at each fixed Pauli
history spend at most the incoming joint reference marginal. This
holds for arbitrary coherent data, pads and strict decoded labels. -/
theorem originalDecoderLiteralClearDensity_le_marginal {v ambient : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (q : ℕ → cvqcPrivate1_Word v × cvqcPrivate1_Word v)
    (φ : (Fin 11 → BellRecord v) → Ref → ℂ) :
    originalDecoderLiteralClearDensity π cap F decoded q φ (1 : Matrix Ref Ref ℂ) ≤
      traceExtracted (amplitudeDensity (fun x : (Fin 11 → BellRecord v) × Ref => φ x.1 x.2)) := by
  let m : ℕ → ℕ := fun _ => cvqcPrivate1_Width v
  let path := originalDecoderLiteralReadPath cap F π decoded
  let w k := path.select k (path.raw k)
  let accept (k : ℕ) (_ : cvqcPrivate1_Word v) := path.accept k
  let Y := FutureUseOutcomes m w accept 0 11
  let E := terminalReadOutcomesEquiv w accept 0 11
  let report (y : Y) (j : Fin 11) :=
    originalDecoderClearBell π (nativePacketAbsoluteOutcomes w accept 11 y j+(q j).1)
  have hReport : Function.Injective report := by
    intro y z h
    apply E.symm.injective
    funext j
    apply Subtype.ext
    have e := originalDecoderClearBell_injective π (congrFun h j)
    have equ := add_right_cancel e
    have hAt (x : Y) : nativePacketAbsoluteOutcomes w accept 11 x j = (E.symm x j).val := by
      have hWord := nativePacketAbsoluteOutcomes_fin w accept 11 x j
      exact (congrArg (nativePacketAbsoluteOutcomes w accept 11 x) (Nat.zero_add j.val).symm).trans hWord
    rw [hAt y,hAt z] at equ
    exact equ
  let ξ (x : OriginalDecoderBasis v Ref 0) := φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  let row (y : Y) := (loadedSuffixPlain m (OriginalDecoderBasis v Ref) (originalDecoderPrepareAt v Ref π) w accept
    0 11 (futureUseMasksEquiv m 0 11 (fun i => q i.val)) y ξ) ∘ (originalDecoderFinalBasis v Ref).symm
  have hRow (y : Y) : row y = measureRawPairs v 11 φ (report y) := by
    funext r
    exact originalDecoderLoadedSuffixPlain_eq_measureRawPairs π w accept q y ξ ((originalDecoderFinalBasis v Ref).symm r)
  change (∑ y : Y, amplitudeDensity ((1 : Matrix Ref Ref ℂ) *ᵥ row y)) ≤ _
  simp only [Matrix.one_mulVec,hRow]
  rw [← originalDecoderBell_marginal φ]
  let e : Y ↪ (Fin 11 → BellRecord v) := ⟨report,hReport⟩
  change (∑ y : Y, amplitudeDensity (measureRawPairs v 11 φ (e y))) ≤ _
  rw [← Finset.sum_map (f := fun w => amplitudeDensity (measureRawPairs v 11 φ w)) Finset.univ e]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
  intro u _ _
  exact Matrix.PosSemidef.nonneg (Matrix.posSemidef_vecMulVec_self_star _)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderFrameRetire


set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 1600
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode Distillation NativeFixedTranscript PauliBinary
open scoped Classical Matrix Kronecker

/-- The decoded Bell frame in the clear original receiver coordinates.
The other data packets and the external reference are unchanged. -/
noncomputable def originalDecoderReceiverFrame {v : ℕ} {R : Type*} [DecidableEq R]
    (b : Fin 11 → BellLabel) : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
  originalDecoderRetainedPad (Equiv.refl _) (fun _ => ⟨0,0⟩,fun j => ⟨dataMask (b j).1,dataMask (b j).2⟩) 1

private def cvqcPrivate2_receiverLabel (b : Fin 11 → BellLabel) (j : OriginalDecoderRetainedPacket) : BellLabel :=
  match j with
  | .inl _ => (false,false)
  | .inr i => b i

/-- For arbitrary retained decoder data, updating the original receiver
pad leaves precisely the inverse clear frame on that same receiver bank.
The remaining factor is a global physical Pauli sign. -/
theorem originalDecoderRetainedPad_frame {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (o : OriginalDecoderOutsidePads v) (b : Fin 11 → BellLabel) :
    ∃ c : ZMod 2,
      originalDecoderRetainedPad π o (1 : Matrix R R ℂ) = sign c •
        (originalDecoderRetainedPad π (originalDecoderFinalOutsidePads π o b) (1 : Matrix R R ℂ) *
          (originalDecoderReceiverFrame (R := R) b)ᴴ) := by
  let K := originalDecoderRetainedKeyEquiv v o
  let f := cvqcPrivate2_receiverLabel b
  let A := originalDecoderRetainedReportEquiv v R
  let C := packetBankPadMatrix (v := v) (Equiv.refl _) (fun j => ⟨dataMask (f j).1,dataMask (f j).2⟩)
  let K' := fun j => absorbLogicalFrame π (K j) (f j).1 (f j).2
  let c : ZMod 2 := ∑ j, (K j).z ⬝ᵥ logicalPhysicalMask π (f j).1
  have hZero : dataMask false = (0 : Report v) := by
    funext x
    simp [dataMask]
  have hZeroRotated : dataMask false ∘ π.symm = (0 : Report v) := by
    rw [hZero]
    rfl
  have hK : originalDecoderRetainedKeyEquiv v (originalDecoderFinalOutsidePads π o b) = K' := by
    funext j
    cases j with
    | inl j =>
      change o.1 j = absorbLogicalFrame π (o.1 j) false false
      simp only [absorbLogicalFrame,logicalPhysicalMask,hZeroRotated,add_zero]
    | inr j => rfl
  have hC : originalDecoderReceiverFrame (R := R) b = (C ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A := by
    have hFrameKeys : originalDecoderRetainedKeyEquiv v
        (fun _ => ⟨0,0⟩,fun j => ⟨dataMask (b j).1,dataMask (b j).2⟩) =
          fun j => ⟨dataMask (f j).1,dataMask (f j).2⟩ := by
      funext j
      cases j with
      | inl j =>
        change (⟨0,0⟩ : Pad (Positions v)) = ⟨dataMask false,dataMask false⟩
        rw [hZero]
      | inr j => rfl
    unfold originalDecoderReceiverFrame
    rw [originalDecoderRetainedPad_packetBank,hFrameKeys]
  refine ⟨c,?_⟩
  rw [hC,originalDecoderRetainedPad_packetBank,originalDecoderRetainedPad_packetBank,hK]
  change (packetBankPadMatrix π K ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A = sign c •
    ((packetBankPadMatrix π K' ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A *
      ((C ⊗ₖ (1 : Matrix R R ℂ)).submatrix A A)ᴴ)
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  have h := packetBankPadMatrix_absorbLogicalFrame π K f
  change packetBankPadMatrix π K = sign c • (packetBankPadMatrix π K' * Cᴴ) at h
  rw [h]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

attribute [local irreducible] originalDecoderRetainedPad originalDecoderReceiverFrame
  originalDecoderFinalOutsidePads originalDecoderFinalActivePadTape originalDecoderActivePadTape originalDecoderActiveBasis

/-- The original retired receiver keys may be averaged for an arbitrary
coherent clear decoder component. The clear branch includes the inverse
Bell frame and the original ciphertext Kraus operator is unchanged. -/
theorem originalDecoderArbitraryColumn_inactiveAverage {v : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (b : Fin 11 → BellLabel)
    (k : RegisterKeys v 3) (ψ : OriginalDecoderPadReference v R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ) :
    let M := OriginalDecoderInactiveSlot → Pad (Positions v)
    let A := originalDecoderActiveBasis v R
    let F := originalDecoderReceiverFrame (R := R) b
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let U (r : M) := originalDecoderRetainedPad π ((originalDecoderFinalActivePadTape π b).symm (r,k))
      (1 : Matrix R R ℂ)
    let ρ := amplitudeDensity (Fᴴ *ᵥ ψ)
    let σ := P * traceExtracted (ρ.submatrix A.symm A.symm) * Pᴴ
    let H (a : OriginalDecoderInactiveSlot → Report v) := discardedResourceResidual (G.submatrix id A.symm) a
    (Fintype.card M : ℂ)⁻¹ • ∑ r : M, amplitudeDensity ((G*U r) *ᵥ ψ) =
      ∑ a : OriginalDecoderInactiveSlot → Report v, H a * σ * (H a)ᴴ := by
  intro M A F P U ρ σ H
  let Q (r : M) := originalDecoderRetainedPad π ((originalDecoderActivePadTape v).symm (r,k)) (1 : Matrix R R ℂ)
  have h (r : M) : amplitudeDensity ((G*U r) *ᵥ ψ) = G * (Q r * ρ * (Q r)ᴴ) * Gᴴ := by
    let o := (originalDecoderFinalActivePadTape π b).symm (r,k)
    obtain ⟨c,hFrame⟩ := originalDecoderRetainedPad_frame (R := R) π o b
    have hFinal : originalDecoderActivePadTape v (originalDecoderFinalOutsidePads π o b) = (r,k) :=
      (originalDecoderActivePadTape_final π o b).trans (Equiv.apply_symm_apply _ _)
    have hO : originalDecoderFinalOutsidePads π o b = (originalDecoderActivePadTape v).symm (r,k) :=
      (originalDecoderActivePadTape v).injective (hFinal.trans (Equiv.apply_symm_apply _ _).symm)
    rw [hO] at hFrame
    change U r = sign c • (Q r * Fᴴ) at hFrame
    rw [hFrame,Matrix.mul_smul,Matrix.smul_mulVec,amplitudeDensity_sign]
    simp only [← Matrix.mulVec_mulVec,syndromeDecoderDensity_mulVec,ρ]
  simp only [h]
  exact originalDecoderInactivePads_outerEnsemble π k ρ G

end QSampVerif.TriorthogonalCCZ

end


