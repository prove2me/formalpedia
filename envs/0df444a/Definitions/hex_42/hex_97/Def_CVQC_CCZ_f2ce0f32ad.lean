-- Prove2me | Definitions.hex_42.hex_97.Def_CVQC_CCZ_f2ce0f32ad
-- name    : CVQC_CCZ_f2ce0f32ad
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:29:36.344781+00:00
-- url     : https://prove2.me/theorems/42971043-3670-5337-85b2-6cbb27c66db4
-- title:
--   CCZ Native Original Decoder Reference
-- statement:
--   - **CCZ Native Original Decoder Reference.** The actual original decoder response coefficients, retaining the complete adaptive reply record, conserve normalized reference mass across all eleven original Bell rounds.
--   - **CCZ Native Original Decoder Joint Reference.** Every original Bell preparation leaves the arbitrary external matrix in its original coordinates.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderReference.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderJointReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderJointReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderReference.lean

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

import Definitions.hex_fb.hex_45.Def_CVQC_CCZ_270b2e02ec
import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderReference


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate1_Width (v : ℕ) := 1*(3*7^v+3*7^v)

/-- The actual original decoder response coefficients, retaining the
complete adaptive reply record, conserve normalized reference mass
across all eleven original Bell rounds. -/
theorem originalDecoderDirectHistory_uniform_reference {v n : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (OriginalDecoderBasis v Ref 0) ℂ) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate1_Width v
    letI := nativePacketPauliHistoryFintype m step 11
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (step j).outW.length => originalDecoderBellSelector v cap raw
    let W (j : ℕ) (_ : Transcript) := originalDecoderPrepareAt v Ref (Equiv.refl _) j
    (∑ hist : NativePacketPauliHistory m step 11,
      refMass (nativePacketUniformReference (OriginalDecoderBasis v Ref 11))
        (nativePreparedPacketDirectHistoryOperator m step select next initial W G 11 hist)) =
      refMass (nativePacketUniformReference (OriginalDecoderBasis v Ref 0)) G := by
  intro m select W
  apply nativePreparedPacketDirectHistory_reference_on m step select next initial W G
    (fun j => nativePacketUniformReference (OriginalDecoderBasis v Ref j)) 11
  intro j hj tr
  apply Eq.symm
  apply nativePreparedPacketReference_uniform
  · exact originalDecoderPrepareAt_isometry v Ref (Equiv.refl _) j hj
  · exact Fintype.card_congr ((originalDecoderBasisSplit v Ref j hj).trans
      ((packBellWords v 1).prodCongr (Equiv.refl _)))

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderJointReference


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate2_Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate2_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate2_Width v)
private abbrev cvqcPrivate2_Bank (v k : ℕ) := OriginalDecoderRemaining k → BellRecord v

private noncomputable def cvqcPrivate2_decoderOutsideMatrix {v : ℕ} {Ref : Type*}
    (Ω : Matrix Ref Ref ℂ) (k : ℕ) : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ :=
  (1 : Matrix (cvqcPrivate2_Bank v k) (cvqcPrivate2_Bank v k) ℂ) ⊗ₖ Ω

/-- Every original Bell preparation leaves the arbitrary external
matrix in its original coordinates. -/
theorem originalDecoderPrepareAt_intertwinesReference {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (Ω : Matrix Ref Ref ℂ) (k : ℕ) (hk : k < 11) :
    let W := originalDecoderPrepareAt v Ref π k
    ((1 : Matrix (cvqcPrivate2_Word v) (cvqcPrivate2_Word v) ℂ) ⊗ₖ cvqcPrivate2_decoderOutsideMatrix Ω (k+1)) * W =
      W * cvqcPrivate2_decoderOutsideMatrix Ω k := by
  intro W
  apply Matrix.mulVec_injective
  funext ξ ⟨w,a,r⟩
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,identity_kronecker_mulVec_fiber]
  unfold cvqcPrivate2_decoderOutsideMatrix
  rw [identity_kronecker_mulVec_fiber]
  let E := originalDecoderBasisSplit v Ref k hk
  let P := originalDecoderSplitMatrix v Ref k hk
  change (Ω *ᵥ fun z => (W *ᵥ ξ) (w,a,z)) r =
    (W *ᵥ (cvqcPrivate2_decoderOutsideMatrix Ω k *ᵥ ξ)) (w,a,r)
  let raw (j : Fin 1) :=
    let t := (packBellWords v 1).symm w j
    (t.1 ∘ π,t.2 ∘ π)
  have hW (ζ : OriginalDecoderBasis v Ref k → ℂ) (z : Ref) :
      (W *ᵥ ζ) (w,a,z) = measureRawPairs v 1 (fun x s => (P *ᵥ ζ) (x,(a,s))) raw z := by
    change (originalDecoderPrepareAt v Ref π k *ᵥ ζ) (w,a,z) = _
    rw [originalDecoderPrepareAt,dif_pos hk]
    exact preparePhysicalBellRead_apply v 1 π P ζ w (a,z)
  simp only [hW]
  let ψ (x : Fin 1 → BellRecord v) (z : Ref) := ξ (E.symm (x,(a,z)))
  have hInner (x : Fin 1 → BellRecord v) (z : Ref) :
      (P *ᵥ (cvqcPrivate2_decoderOutsideMatrix Ω k *ᵥ ξ)) (x,(a,z)) = (Ω *ᵥ ψ x) z := by
    rw [originalDecoderSplitMatrix_apply]
    change (cvqcPrivate2_decoderOutsideMatrix Ω k *ᵥ ξ) ((E.symm (x,(a,z))).1,z) = _
    unfold cvqcPrivate2_decoderOutsideMatrix
    rw [identity_kronecker_mulVec_fiber]
    rfl
  have hOuter (x : Fin 1 → BellRecord v) (z : Ref) : (P *ᵥ ξ) (x,(a,z)) = ψ x z :=
    originalDecoderSplitMatrix_apply k hk ξ (x,(a,z))
  simp only [hInner,hOuter]
  exact (measureRawPairs_mulVec_spectator v 1 Ω ψ raw r).symm

/-- The original unmeasured packet bank is maximally mixed, while the
external reference is arbitrary and can be entangled with the prover. -/
noncomputable def originalDecoderJointReference {v : ℕ} {Ref : Type*}
    (Ω : Matrix Ref Ref ℂ) (k : ℕ) : Matrix (OriginalDecoderBasis v Ref k) (OriginalDecoderBasis v Ref k) ℂ :=
  (Fintype.card (cvqcPrivate2_Bank v k) : ℂ)⁻¹ • cvqcPrivate2_decoderOutsideMatrix Ω k

/-- At the end of the original decoder the Bell bank is empty, so
the joint reference is precisely the original retained reference in
the final physical chart. -/
theorem originalDecoderJointReference_terminal {v : ℕ} {Ref : Type*} (Ω : Matrix Ref Ref ℂ) :
    originalDecoderJointReference (v := v) Ω 11 =
      Ω.submatrix (originalDecoderFinalBasis v Ref) (originalDecoderFinalBasis v Ref) := by
  let _ : Unique (cvqcPrivate2_Bank v 11) :=
    ⟨⟨fun i => (Nat.not_le_of_lt i.val.isLt i.property).elim⟩,
      fun a => funext fun i => (Nat.not_le_of_lt i.val.isLt i.property).elim⟩
  ext x y
  have he : x.1 = y.1 := Subsingleton.elim _ _
  simp only [originalDecoderJointReference,cvqcPrivate2_decoderOutsideMatrix,Fintype.card_unique,Nat.cast_one,
    inv_one,one_smul,Matrix.kroneckerMap_apply,Matrix.one_apply,if_pos he,one_mul,Matrix.submatrix_apply]
  rfl

theorem originalDecoderJointReference_transport {v : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (π : Equiv.Perm (Positions v)) (Ω : Matrix Ref Ref ℂ) (k : ℕ) (hk : k < 11) :
    nativePreparedPacketReference (originalDecoderPrepareAt v Ref π k) (originalDecoderJointReference Ω (k+1)) =
      originalDecoderJointReference Ω k := by
  let W := originalDecoderPrepareAt v Ref π k
  let E := (originalDecoderBasisSplit v Unit k hk).trans ((packBellWords v 1).prodCongr (Equiv.refl _))
  have hCard : Fintype.card (cvqcPrivate2_Bank v k) = Fintype.card (cvqcPrivate2_Word v) * Fintype.card (cvqcPrivate2_Bank v (k+1)) := by
    have h := Fintype.card_congr E
    simpa only [OriginalDecoderBasis,Fintype.card_prod,Fintype.card_unit,mul_one] using h
  have hW : Wᴴ * W = 1 := originalDecoderPrepareAt_isometry v Ref π k hk
  have hΓ := originalDecoderPrepareAt_intertwinesReference π Ω k hk
  dsimp only at hΓ
  unfold nativePreparedPacketReference originalDecoderJointReference
  dsimp only
  change Wᴴ * (((Fintype.card (cvqcPrivate2_Word v) : ℂ)⁻¹ • (1 : Matrix (cvqcPrivate2_Word v) (cvqcPrivate2_Word v) ℂ)) ⊗ₖ
    ((Fintype.card (cvqcPrivate2_Bank v (k+1)) : ℂ)⁻¹ • cvqcPrivate2_decoderOutsideMatrix Ω (k+1))) * W = _
  rw [Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,hΓ,← Matrix.mul_assoc,hW,Matrix.one_mul,hCard,Nat.cast_mul,mul_inv_rev, mul_comm]

/-- The exact original adaptive decoder conserves the joint reference
mass across the entire eleven-round native raw and Pauli history. -/
theorem originalDecoderDirectHistory_joint_reference {v n : ℕ} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (Ω : Matrix Ref Ref ℂ) (cap : ℕ) (step : ℕ → RoundStep n) (next : Transcript → Str) (initial : Transcript)
    (G : Matrix (Qubits n) (OriginalDecoderBasis v Ref 0) ℂ) :
    let m : ℕ → ℕ := fun _ => cvqcPrivate2_Width v
    letI := nativePacketPauliHistoryFintype m step 11
    let select (j : ℕ) (_ : Transcript) := fun raw : Qubits (step j).outW.length => originalDecoderBellSelector v cap raw
    let W (j : ℕ) (_ : Transcript) := originalDecoderPrepareAt v Ref (Equiv.refl _) j
    (∑ hist : NativePacketPauliHistory m step 11,
      refMass (originalDecoderJointReference Ω 11)
        (nativePreparedPacketDirectHistoryOperator m step select next initial W G 11 hist)) =
      refMass (originalDecoderJointReference Ω 0) G := by
  intro m select W
  apply nativePreparedPacketDirectHistory_reference_on m step select next initial W G
    (fun j => originalDecoderJointReference Ω j) 11
  intro j hj tr
  exact (originalDecoderJointReference_transport (Equiv.refl _) Ω j hj).symm

end QSampVerif.TriorthogonalCCZ

end


