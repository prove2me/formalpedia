-- Prove2me | Definitions.hex_d4.hex_38.Def_CVQC_CCZ_47baa1a343
-- name    : CVQC_CCZ_47baa1a343
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:06:51.138956+00:00
-- url     : https://prove2.me/theorems/d4382c03-a9ca-5fd0-9212-80c2f4b3450e
-- title:
--   CCZ Native Original Decoder Input Mass
-- statement:
--   - **CCZ Native Original Decoder Input Mass.** The jointly encoded clear Bell input on the original measured and retained chart.
--   - **CCZ Native Original Decoder Passive Factor.** The exact reconstructed original Bell bank acts on its own old data and fresh supply. An arbitrary multiplier on the untouched reference passes through each reconstructed row.
--   - **CCZ Native Original Fixed Use Record.** A diagonal reference projection pulls back through the original product chart.
--   - **CCZ Native Original Node Use Reference.** Fixing an already recorded basis label and placing its corresponding diagonal factor preserves the exact carried reference density.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderInputMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderInputMass.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderPassiveFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderPassiveFactor.lean), [Lem_QSampVerif_CCZNativeOriginalFixedUseRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFixedUseRecord.lean), [Lem_QSampVerif_CCZNativeOriginalNodeUseReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalNodeUseReference.lean), [Lem_QSampVerif_CCZNativeOriginalOneBadDecoderRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadDecoderRows.lean), [Lem_QSampVerif_CCZNativeOriginalReconstructedTrap](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalReconstructedTrap.lean), [Lem_QSampVerif_CCZNativeOriginalCleanLowerAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanLowerAverage.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderOutputReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderOutputReference.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderRefinementBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderRefinementBudget.lean), [Lem_QSampVerif_CCZNativeOriginalFixedUseRetirement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalFixedUseRetirement.lean), [Lem_QSampVerif_CCZNativeOriginalReconstructedDecoderBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalReconstructedDecoderBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderInputMass.lean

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

import Definitions.hex_bf.hex_5f.Def_CVQC_CCZ_8f6f81e274
import Definitions.hex_b4.hex_1f.Def_CVQC_CCZ_cbf915dc58
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_31.hex_f6.Def_CVQC_CCZ_dbbb91a4df
import Definitions.hex_04.hex_30.Def_CVQC_CCZ_c03914bed3
import Definitions.hex_d0.hex_1b.Def_CVQC_CCZ_c436a63082
import Definitions.hex_10.hex_d1.Def_CVQC_CCZ_d7e8704494
import Definitions.hex_4d.hex_4a.Def_CVQC_CCZ_ab4b698dc2
import Definitions.hex_fe.hex_71.Def_CVQC_CCZ_ac59585a1c
import Definitions.hex_c2.hex_16.Def_CVQC_CCZ_c44bf5d2fa
import Definitions.hex_49.hex_10.Def_CVQC_CCZ_86be581496
import Definitions.hex_14.hex_d4.Def_CVQC_CCZ_583f826f1b
import Definitions.hex_32.hex_93.Def_CVQC_CCZ_591866cd14
import Definitions.hex_f1.hex_78.Def_CVQC_CCZ_7305a0d185
import Definitions.hex_1a.hex_37.Def_CVQC_CCZ_9771fe3311
import Definitions.hex_ff.hex_52.Def_CVQC_CCZ_29ffe0f8bf


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderInputMass


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary
open scoped Classical Matrix

private abbrev cvqcPrivate1_ReadBank (v : ℕ) := Fin 11 → BellRecord v

private noncomputable def cvqcPrivate1_decoderInputMassBasis (v : ℕ) (R : Type*) :
    cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R ≃ RegisterBasis v 42 × cvqcPrivate1_ReadBank v × R where
  toFun x := let E := selectedRegister originalDecoderDataSlots (Report v)
    (E.symm (fun j => (x.1 j).1,x.2.1),fun j => ((x.1 j).2,x.2.2.1 j),x.2.2.2)
  invFun x := let E := selectedRegister originalDecoderDataSlots (Report v)
    (fun j => ((E x.1).1 j,(x.2.1 j).1),(E x.1).2,fun j => (x.2.1 j).2,x.2.2)
  left_inv x := by
    rcases x with ⟨a,q,h,r⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
  right_inv x := by
    rcases x with ⟨a,h,r⟩
    dsimp only
    rw [Equiv.symm_apply_apply]

private theorem cvqcPrivate1_clearHadamardPair_weight (v : ℕ) :
    (∑ a : BellRecord v, ‖encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2‖ ^ 2) = 1 := by
  have h (a : BellRecord v) : encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ a.1 a.2 =
      hadamardOutputResource v (Equiv.refl _) ⟨0,0⟩ a.1 a.2 := by
    rw [encryptedHadamardResource_outputOnly]
    simp [rawZIndex]
  simp only [h]
  exact hadamardOutputResource_weight v (Equiv.refl _) ⟨0,0⟩

private noncomputable def cvqcPrivate1_decoderClearData {v : ℕ} {R : Type*} (ψ : Qubits 42 → R → ℂ) :=
  encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ

private noncomputable def cvqcPrivate1_decoderClearFresh (v : ℕ) (x : cvqcPrivate1_ReadBank v) :=
  ∏ j, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (x j).1 (x j).2

/-- The jointly encoded clear Bell input on the original measured and retained chart. -/
noncomputable def originalDecoderCleanBellInput {v : ℕ} {R : Type*} (ψ : Qubits 42 → R → ℂ)
    (x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R) :=
  encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (originalDecoderEncodedLogicalInput (v := v) ψ) x.1 x.2

private theorem cvqcPrivate1_decoderInputEncoded_entry {v : ℕ} {R : Type*}
    (ψ : Qubits 42 → R → ℂ) (x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R) :
    let z := cvqcPrivate1_decoderInputMassBasis v R x
    originalDecoderCleanBellInput ψ x = cvqcPrivate1_decoderClearData (v := v) ψ z.1 z.2.2 * cvqcPrivate1_decoderClearFresh v z.2.1 :=
  (congrFun (originalDecoderPackedInput_encoded (v := v) ψ) (x.1 ∘ Subtype.val,x.2)).symm

private theorem cvqcPrivate1_decoderInputProduct_sum {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (a : A → R → ℝ) (b : B → ℝ) (hB : ∑ x, b x = 1) :
    (∑ x : A × B × R, a x.1 x.2.2 * b x.2.1) = ∑ r, ∑ p, a p r := by
  rw [Fintype.sum_prod_type]
  have h (p : A) : (∑ x : B × R, a p x.2 * b x.1) = ∑ r, a p r := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => by
      change (∑ x : B, a p r * b x) = a p r
      rw [← Finset.mul_sum,hB,mul_one]
  rw [Finset.sum_comm (s := (Finset.univ : Finset R))]
  exact Finset.sum_congr rfl (fun p _ => h p)

private theorem cvqcPrivate1_clearHadamardBank_weight (v : ℕ) :
    (∑ x : cvqcPrivate1_ReadBank v, ∏ j, ‖encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (x j).1 (x j).2‖ ^ 2) = 1 := by
  rw [← Fintype.prod_sum (fun _ : Fin 11 => fun x : BellRecord v =>
    ‖encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ x.1 x.2‖ ^ 2)]
  simp only [cvqcPrivate1_clearHadamardPair_weight,Finset.prod_const_one]

private theorem cvqcPrivate1_decoderPhysicalInput_weight {X A B R : Type*} [Fintype X] [Fintype A] [Fintype B] [Fintype R]
    (E : X ≃ A × B × R) (φ : X → ℂ) (p : A → R → ℂ) (q : B → ℂ)
    (hφ : ∀ x, φ x = p (E x).1 (E x).2.2 * q (E x).2.1) (hQ : ∑ b, ‖q b‖ ^ 2 = 1) :
    (∑ x, ‖φ x‖ ^ 2) = ∑ r : R, ∑ a : A, ‖p a r‖ ^ 2 := by
  let f (x : A × B × R) := ‖p x.1 x.2.2‖ ^ 2 * ‖q x.2.1‖ ^ 2
  have h (x : X) : ‖φ x‖ ^ 2 = f (E x) := by rw [hφ,norm_mul,mul_pow]
  exact (Finset.sum_congr rfl (fun x _ => h x)).trans
    ((E.sum_comp f).trans (cvqcPrivate1_decoderInputProduct_sum (fun a r => ‖p a r‖ ^ 2) (fun b => ‖q b‖ ^ 2) hQ))

private theorem cvqcPrivate1_clearHadamardBank_amplitude_weight (v : ℕ) :
    (∑ x : cvqcPrivate1_ReadBank v, ‖cvqcPrivate1_decoderClearFresh v x‖ ^ 2) = 1 := by
  simpa only [cvqcPrivate1_decoderClearFresh,norm_prod,Finset.prod_pow] using cvqcPrivate1_clearHadamardBank_weight v

/-- An arbitrary original addressed CNOT word preserves the clear
weight at each jointly held reference value. -/
theorem runAddressedCnotCipher_weight {v n : ℕ} {R : Type*}
    (gs : List (Fin 2 ↪ Fin n)) (ψ : RegisterBasis v n → R → ℂ) (r : R) :
    (∑ a : RegisterBasis v n, ‖runAddressedCnotCipher id gs ψ a r‖ ^ 2) = ∑ a, ‖ψ a r‖ ^ 2 := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    change (∑ a : RegisterBasis v n, ‖runAddressedCnotCipher id gs (physicalCNOTAt g ψ) a r‖ ^ 2) = _
    rw [ih]
    exact Equiv.sum_comp (nativeCNOTAtEquiv g) (fun a => ‖ψ a r‖ ^ 2)

/-- The original clear inverse-CNOT program and its eleven fresh H
pairs preserve the total arbitrary joint clear input weight. -/
theorem originalDecoderClearPacked_weight {v : ℕ} {R : Type*} [Fintype R]
    (ψ : RegisterBasis v 42 → R → ℂ) :
    (∑ x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R,
      ‖originalDecoderClearPacked ψ (x.1 ∘ Subtype.val,x.2)‖ ^ 2) = ∑ r : R, ∑ a : RegisterBasis v 42, ‖ψ a r‖ ^ 2 := by
  calc
    _ = ∑ r : R, ∑ a : RegisterBasis v 42, ‖runThreeBlockCnot outerDecoderGates ψ a r‖ ^ 2 :=
      cvqcPrivate1_decoderPhysicalInput_weight (cvqcPrivate1_decoderInputMassBasis v R)
        (fun x => originalDecoderClearPacked ψ (x.1 ∘ Subtype.val,x.2)) (runThreeBlockCnot outerDecoderGates ψ)
        (cvqcPrivate1_decoderClearFresh v) (fun _ => rfl) (cvqcPrivate1_clearHadamardBank_amplitude_weight v)
    _ = _ := Finset.sum_congr rfl fun r _ => by
      rw [runThreeBlockCnot_eq_word,runAddressedCnotCipher_weight]

private theorem cvqcPrivate1_cleanDecoderEncodedInput_weight {v : ℕ} {R : Type*} [Fintype R]
    (ψ : Qubits 42 → R → ℂ) :
    (∑ x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R, ‖originalDecoderCleanBellInput ψ x‖ ^ 2) =
      ∑ r : R, ∑ a : RegisterBasis v 42, ‖cvqcPrivate1_decoderClearData ψ a r‖ ^ 2 :=
  cvqcPrivate1_decoderPhysicalInput_weight (cvqcPrivate1_decoderInputMassBasis v R) (originalDecoderCleanBellInput ψ) (cvqcPrivate1_decoderClearData ψ)
    (cvqcPrivate1_decoderClearFresh v) (cvqcPrivate1_decoderInputEncoded_entry ψ) (cvqcPrivate1_clearHadamardBank_amplitude_weight v)

/-- The original clean Bell input includes normalized data and eleven
normalized H pairs, with the complete arbitrary reference preserved. -/
theorem originalDecoderCleanBellInput_weight {v : ℕ} {R : Type*} [Fintype R] (η : R → ℂ) :
    (∑ x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R,
      ‖originalDecoderCleanBellInput (decodedPhaseInput η) x‖ ^ 2) = ∑ r : R, ‖η r‖ ^ 2 := by
  rw [cvqcPrivate1_cleanDecoderEncodedInput_weight]
  apply Finset.sum_congr rfl
  intro r _
  exact (encodeRegister_total_weight v 42 (Equiv.refl _) _ (decodedPhaseInput η) r).trans (decodedPhaseInput_weight η r)

private theorem cvqcPrivate1_bellPairBankDataFault_weight {v : ℕ} {R : Type*} [Fintype R]
    (d : Fin 11 → Pad (Positions v)) (ψ : cvqcPrivate1_ReadBank v → R → ℂ) :
    (∑ w : cvqcPrivate1_ReadBank v × R, ‖bellPairBankDataFault v 11 d ψ w.1 w.2‖ ^ 2) =
      ∑ w : cvqcPrivate1_ReadBank v × R, ‖ψ w.1 w.2‖ ^ 2 := by
  let T (w : cvqcPrivate1_ReadBank v) (i : Fin 11) := ((w i).1 + (d i).x,(w i).2)
  have hT : Function.Involutive T := by
    intro w
    funext i
    refine Prod.ext ?_ rfl
    change ((w i).1 + (d i).x) + (d i).x = (w i).1
    funext u
    exact (by decide : ∀ a b : ZMod 2, (a+b)+b=a) ((w i).1 u) ((d i).x u)
  let E := (hT.toPerm T).prodCongr (Equiv.refl R)
  have hSign (a : ZMod 2) : ‖PauliBinary.sign a‖ = 1 := by
    have h : a = 0 ∨ a = 1 := by decide +revert
    rcases h with rfl | rfl <;> simp
  calc
    _ = ∑ w : cvqcPrivate1_ReadBank v × R, ‖ψ (E w).1 (E w).2‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [bellPairBankDataFault, norm_mul,norm_prod,hSign,Finset.prod_const_one,one_mul]
      rfl
    _ = _ := E.sum_comp (fun w => ‖ψ w.1 w.2‖ ^ 2)

/-- Reconstructing the literal original one-bad decoder places the
normalized phase and H bank columns on the original Bell carrier.
The exact joint outside amplitude keeps its norm through this step. -/
theorem originalDecoderReconstructedRows_weight {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (η : R → ℂ) :
    (∑ x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R,
      ‖originalDecoderReconstructedRows π bad syn η x.1 x.2‖ ^ 2) = ∑ r : R, ‖η r‖ ^ 2 := by
  let q := originalDecoderReconstructedOutsidePauli bad syn
  let p (i : OriginalDecoderOutsideData) : Pad (Positions v) := ⟨(q i).x ∘ π,(q i).z ∘ π⟩
  let C := originalDecoderRetainedPauli (Ref := R) p
  let d := clearDecoderDataFault π (decoderMeasuredControlPads bad syn)
  let ψ := decodedPhaseInput η
  let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (originalDecoderEncodedLogicalInput (v := v) ψ)
  have hC : Cᴴ * C = 1 := mul_eq_one_comm.mp (originalDecoderRetainedPauli_mul_adjoint p)
  rw [originalDecoderReconstructedRows_formula]
  change (∑ x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R,
    ‖(C *ᵥ bellPairBankDataFault v 11 d φ x.1) x.2‖ ^ 2) = _
  calc
    _ = ∑ x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R, ‖bellPairBankDataFault v 11 d φ x.1 x.2‖ ^ 2 := by
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro w _
      let a := bellPairBankDataFault v 11 d φ w
      change nativePlainMass (C *ᵥ a) = nativePlainMass a
      exact nativePlainMass_isometry C hC a
    _ = ∑ x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R, ‖φ x.1 x.2‖ ^ 2 :=
      cvqcPrivate1_bellPairBankDataFault_weight d φ
    _ = _ := by
      change (∑ x : cvqcPrivate1_ReadBank v × OriginalDecoderPadReference v R, ‖originalDecoderCleanBellInput ψ x‖ ^ 2) = _
      rw [cvqcPrivate1_cleanDecoderEncodedInput_weight]
      apply Finset.sum_congr rfl
      intro r _
      exact (encodeRegister_total_weight v 42 (Equiv.refl _) _ ψ r).trans (decodedPhaseInput_weight η r)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPassiveFactor


set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 6200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate2_W (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

private def cvqcPrivate2_decoderRetainedMapRef {v : ℕ} {R S : Type*} (e : R → S)
    (x : OriginalDecoderPadReference v R) : OriginalDecoderPadReference v S :=
  (x.1,x.2.1,e x.2.2)

private theorem cvqcPrivate2_originalDecoderEncodedLogicalInput_factorReference {v : ℕ} {R S : Type*}
    (e : R → S) (c : R → ℂ) (ψ : Qubits 42 → S → ℂ)
    (b : Fin 11 → BellLabel) (x : OriginalDecoderPadReference v R) :
    originalDecoderEncodedLogicalInput (fun a r => ψ a (e r)*c r) b x =
      originalDecoderEncodedLogicalInput ψ b (cvqcPrivate2_decoderRetainedMapRef e x) * c x.2.2 := by
  unfold originalDecoderEncodedLogicalInput focusSelectedRegister cvqcPrivate2_decoderRetainedMapRef
  simp only [← mul_assoc,← Finset.sum_mul]
  ring

/-- The exact reconstructed original Bell bank acts on its own old
data and fresh supply. An arbitrary multiplier on the untouched
reference passes through each reconstructed row. -/
theorem originalDecoderReconstructedRows_factorReference {v : ℕ} {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (e : R → S) (η : S → ℂ) (c : R → ℂ)
    (b : Fin 11 → BellRecord v) (x : OriginalDecoderPadReference v R) :
    originalDecoderReconstructedRows π bad syn (fun r => η (e r)*c r) b x =
      originalDecoderReconstructedRows π bad syn η b (cvqcPrivate2_decoderRetainedMapRef e x) * c x.2.2 := by
  rw [originalDecoderReconstructedRows_formula,originalDecoderReconstructedRows_formula]
  dsimp only
  have hD : decodedPhaseInput (fun r => η (e r)*c r) =
      fun a r => decodedPhaseInput η a (e r)*c r :=
    funext fun a => funext fun r => decodedPhaseInput_factorReference e η c a r
  rw [hD]
  rw [originalDecoderRetainedPauli_apply,originalDecoderRetainedPauli_apply]
  simp only [bellPairBankDataFault,encodeBellPairs,cvqcPrivate2_decoderRetainedMapRef,
    cvqcPrivate2_originalDecoderEncodedLogicalInput_factorReference,← mul_assoc,← Finset.sum_mul]

/-- The actual accepted decoder clear outcome preserves the same
arbitrary untouched reference multiplier, for each exact decoded
history and Fourier tape. -/
theorem originalDecoderLiteralClearRow_factorReference {v ambient : ℕ} {R S : Type*}
    [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (q : ℕ → cvqcPrivate2_W v × cvqcPrivate2_W v)
    (e : R → S) (c : R → ℂ) (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v S → ℂ) :
    let path := originalDecoderLiteralReadPath cap F π decoded
    let raw i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate2_W v) := path.accept i
    ∀ (y : FutureUseOutcomes (fun _ => 1*(3*7^v+3*7^v)) raw test 0 11) (x : OriginalDecoderPadReference v R),
      originalDecoderLiteralClearRow π cap F decoded q (fun w r => φ w (cvqcPrivate2_decoderRetainedMapRef e r)*c r.2.2) y x =
        originalDecoderLiteralClearRow π cap F decoded q φ y (cvqcPrivate2_decoderRetainedMapRef e x) * c x.2.2 := by
  intro path raw test y x
  simp only [originalDecoderLiteralClearRow,measureRawPairs,← mul_assoc,← Finset.sum_mul]

/-- A literal accepted reconstructed decoder row is a product of its
local row on the actual decoded packets and its carried passive state. -/
theorem originalDecoderReconstructedLiteralClearRow_tensor {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v))) (η : R → ℂ) :
    let path := originalDecoderLiteralReadPath cap F π decoded
    let raw i := path.select i (path.raw i)
    let test (i : ℕ) (_ : cvqcPrivate2_W v) := path.accept i
    ∀ (y : FutureUseOutcomes (fun _ => 1*(3*7^v+3*7^v)) raw test 0 11) (x : OriginalDecoderPadReference v R),
      originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d)
          (originalDecoderReconstructedRows π bad syn η) y x =
        originalDecoderLiteralClearRow π cap F decoded (originalDecoderAbsolutePauliTape d)
          (originalDecoderReconstructedRows π bad syn (fun _ : Unit => 1)) y (x.1,x.2.1,()) * η x.2.2 := by
  intro path raw test y x
  let ψ := originalDecoderReconstructedRows π bad syn (fun _ : Unit => 1)
  have h : originalDecoderReconstructedRows π bad syn η =
      fun w r => ψ w (cvqcPrivate2_decoderRetainedMapRef (fun _ : R => ()) r) * η r.2.2 := by
    funext w r
    simpa only [one_mul,ψ] using
      originalDecoderReconstructedRows_factorReference π bad syn (fun _ : R => ()) (fun _ : Unit => 1) η w r
  rw [h]
  exact originalDecoderLiteralClearRow_factorReference π cap F decoded (originalDecoderAbsolutePauliTape d)
    (fun _ : R => ()) η ψ y x

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFixedUseRecord


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode Distillation CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate3_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate3_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate3_Load := P.OriginalNodeLoadedReference node member
private abbrev cvqcPrivate3_Raw (v : ℕ) := Fin 14 → UseBankReports v
private abbrev cvqcPrivate3_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate3_BellBasis (v : ℕ) := RegisterBasis v 11 × RegisterBasis v 11

/-- A diagonal reference projection pulls back through the original product chart. -/
theorem identity_kronecker_diagonal_submatrix {A B C : Type*}
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (E : C ≃ A × B) (f : B → ℂ) :
    ((1 : Matrix A A ℂ) ⊗ₖ Matrix.diagonal f).submatrix E E =
      Matrix.diagonal (fun x => f (E x).2) := by
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,Matrix.diagonal_apply]
  have h : (E x).1 = (E y).1 ∧ (E x).2 = (E y).2 ↔ x = y :=
    Prod.ext_iff.symm.trans E.injective.eq_iff
  by_cases h₁ : (E x).1 = (E y).1 <;> by_cases h₂ : (E x).2 = (E y).2 <;>
    simp only [← h,h₁,h₂,if_true,if_false,true_and,false_and,one_mul,zero_mul,mul_zero]

/-- The fixed original complete use report is represented by its exact
physical fibre in the still-live external decoder chart. -/
noncomputable def originalNodeDecoderFixedUseRecord
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate3_Raw v) :
    Matrix (P.cvqcPrivate3_Ext node member) (P.cvqcPrivate3_Ext node member) ℂ :=
  let E := P.originalNodeParentReferenceEquiv node member split tr
  let L := P.originalDecoderLowerBasis node member
  Matrix.diagonal fun x => if (E (L x).2).1 = raw then 1 else 0

theorem originalNodeDecoderFixedUseRecord_ambient
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate3_Raw v) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let S := ambientPacketBasis (P.syndromePlace node member)
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
    ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
      (((1 : Matrix (cvqcPrivate3_BellBasis v) (cvqcPrivate3_BellBasis v) ℂ) ⊗ₖ Ω).submatrix J J)).submatrix S S =
      Matrix.diagonal (fun x => if (E x).2 = raw then 1 else 0) := by
  intro E S J Ω
  let L := P.originalDecoderLowerBasis node member
  let D := P.originalNodeParentReferenceEquiv node member split tr
  let f (z : P.cvqcPrivate3_Ext node member) := if (D (L z).2).1 = raw then (1 : ℂ) else 0
  change ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
    (((1 : Matrix (cvqcPrivate3_BellBasis v) (cvqcPrivate3_BellBasis v) ℂ) ⊗ₖ Matrix.diagonal f).submatrix J J)).submatrix S S = _
  rw [identity_kronecker_diagonal_submatrix,identity_kronecker_diagonal_submatrix]
  apply congrArg Matrix.diagonal
  funext x
  have h := congrArg Prod.fst (P.originalNodeParentReferenceEquiv_at node member split tr (S x).2)
  dsimp only at h
  rw [← P.originalNodeUseTerminalBasis_rawFiber node member split tr x] at h
  change (if (D (L (J (S x).2).2).2).1 = raw then (1 : ℂ) else 0) = _
  rw [h]

/-- Lifting the original 140-use terminal operator already fixes the
same actual raw report directions seen by the rest of the node. -/
theorem originalNodeUseTerminalOuter_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate3_Raw v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.cvqcPrivate3_Load node member)) ℂ) :
    let S := ambientPacketBasis (P.syndromePlace node member)
    let J := P.originalNodeSyndromeDecoderExternalBasis node member
    let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
    let V := ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
      (((1 : Matrix (cvqcPrivate3_BellBasis v) (cvqcPrivate3_BellBasis v) ℂ) ⊗ₖ Ω).submatrix J J)).submatrix S S
    P.originalNodeUseTerminalOuter node member split tr raw G * V =
      P.originalNodeUseTerminalOuter node member split tr raw G := by
  intro S J Ω V
  rw [show V = Matrix.diagonal (fun x =>
    if (P.originalNodeUseTerminalBasis node member split tr x).2 = raw then (1 : ℂ) else 0) from
      P.originalNodeDecoderFixedUseRecord_ambient node member split tr raw]
  ext a x
  rw [Matrix.mul_diagonal]
  unfold originalNodeUseTerminalOuter
  simp only [Matrix.of_apply]
  split <;> simp_all only [mul_one,mul_zero]


/-- The same completed 140-use physical record remains fixed through
the actual original syndrome command and all eleven decoder replies. -/
theorem originalNodeCiphertextTail_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate3_Raw v)
    (G : Matrix (Qubits n) (NativeUseLayerRegister v split tr (14*10) (P.cvqcPrivate3_Load node member)) ℂ)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n) (decoded : Fin 11 → BellLabel)
    (s : cvqcPrivate3_Word v × cvqcPrivate3_Word v) (d : OriginalDecoderPauliTape v) :
    let S := nativeOriginalSyndromePrepare (P.syndromePlace node member)
    let G' := P.originalNodeUseTerminalOuter node member split tr raw G
    let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
    let U : Matrix (P.OriginalDecoderRetainedBasis node member) (P.OriginalDecoderRetainedBasis node member) ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω)
    let W := P.originalDecoderFullSyndromePrepare node member
    let B := answerOperator (F.step 142) (F.msg 142) (F.raw 142)
    let K := nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
      (G'*Sᴴ) (F.raw 141) s
    let Q := originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d ((B*K)*Wᴴ)
    Q * U = Q := by
  intro S G' Ω U W B K Q
  let J := P.originalNodeSyndromeDecoderExternalBasis node member
  let A := ambientPacketBasis (P.syndromePlace node member)
  let V := ((1 : Matrix (RegisterBasis v 78) (RegisterBasis v 78) ℂ) ⊗ₖ
    (((1 : Matrix (cvqcPrivate3_BellBasis v) (cvqcPrivate3_BellBasis v) ℂ) ⊗ₖ Ω).submatrix J J)).submatrix A A
  have hV : G' * V = G' := P.originalNodeUseTerminalOuter_fixedUseRecord node member split tr raw G
  have h := P.originalNodeCiphertextTail_rightExternal node member Ω π cap F decoded s d G'
  dsimp only at h
  change originalDecoderDirectOuter cap (originalNodeFieldSuffix F 143) π decoded d
      ((B * nativePacketResponsePauli (F.step 141) (nativeOriginalSyndromeSelector v cap) (F.msg 141)
        ((G'*V)*Sᴴ) (F.raw 141) s) * Wᴴ) = Q * U at h
  rw [hV] at h
  exact h.symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalNodeUseReference


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate4_Raw (v : ℕ) := Fin 14 → CCZGlobalPreparationLayout.UseBankReports v

/-- Fixing an already recorded basis label and placing its corresponding
diagonal factor preserves the exact carried reference density. -/
theorem fixedReportLift_mul {L A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (b : R) (G : Matrix L A ℂ) (Ω : Matrix A A ℂ) :
    let K : Matrix L (A × R) ℂ := Matrix.of fun x y => if y.2 = b then G x y.1 else 0
    let ρ : Matrix (A × R) (A × R) ℂ :=
      Ω ⊗ₖ Matrix.of fun p q => if p = b ∧ q = b then (1 : ℂ) else 0
    K * ρ * Kᴴ = G * Ω * Gᴴ := by
  intro K ρ
  have h (x : L) (y : A × R) : (K*ρ) x y = if y.2=b then (G*Ω) x y.1 else 0 := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,K,ρ,Matrix.of_apply,Matrix.kroneckerMap_apply]
    by_cases hy : y.2 = b
    · simp only [hy,and_true,if_true]
      apply Finset.sum_congr rfl
      intro a _
      simp only [ite_mul,mul_ite,zero_mul,mul_zero,mul_one,
        ← ite_and, and_self,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    · simp only [hy,and_false,if_false,mul_zero,Finset.sum_const_zero]
  ext x y
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,h]
  apply Finset.sum_congr rfl
  intro a _
  simp only [K,Matrix.of_apply,apply_ite star,star_zero,ite_mul,mul_ite,zero_mul,mul_zero,
    ← ite_and,and_self,Finset.sum_ite_eq',Finset.mem_univ,if_true]

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate4_Terminal (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseLayerRegister v split tr (14*10) (P.OriginalNodeLoadedReference node member)

/-- Inserting the fixed original raw record to enter the physical
syndrome chart has exactly unit reference cost. The carried reference
matrix remains arbitrary and correlated with the live and lower bank. -/
theorem originalNodeUseTerminalOuter_reference {n : ℕ}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (records : cvqcPrivate4_Raw v)
    (G : Matrix (Qubits n) (P.cvqcPrivate4_Terminal node member split tr) ℂ)
    (Ω : Matrix (P.cvqcPrivate4_Terminal node member split tr) (P.cvqcPrivate4_Terminal node member split tr) ℂ) :
    let E := P.originalNodeUseTerminalBasis node member split tr
    let ρ : Matrix (P.cvqcPrivate4_Terminal node member split tr × cvqcPrivate4_Raw v) (P.cvqcPrivate4_Terminal node member split tr × cvqcPrivate4_Raw v) ℂ :=
      Ω ⊗ₖ Matrix.of fun a b => if a = records ∧ b = records then (1 : ℂ) else 0
    refMass (ρ.submatrix E E) (P.originalNodeUseTerminalOuter node member split tr records G) = refMass Ω G := by
  intro E ρ
  let K : Matrix (Qubits n) (P.cvqcPrivate4_Terminal node member split tr × cvqcPrivate4_Raw v) ℂ :=
    Matrix.of fun x y => if y.2 = records then G x y.1 else 0
  have hK : P.originalNodeUseTerminalOuter node member split tr records G = K.submatrix id E := rfl
  unfold refMass
  rw [hK,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]
  rw [fixedReportLift_mul records G Ω]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalOneBadDecoderRows


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

private abbrev cvqcPrivate5_Syn (v : ℕ) := SyndromeRegisters (Pad (Positions v))
private abbrev cvqcPrivate5_Word (v : ℕ) := NativeMeasuredWord (36*(3*7^v))

attribute [local irreducible] originalDecoderPackedInput originalDecoderEncodedLogicalInput
  encodeBellPairs encodeRegister encryptedHadamardResource

private theorem cvqcPrivate5_undoPhysicalPad {v : ℕ} (π : Equiv.Perm (Positions v)) (p : Pad (Positions v)) :
    unpermutePhysicalPad π.symm (unpermutePhysicalPad π p) = p := by
  cases p
  simp only [unpermutePhysicalPad,Equiv.symm_symm,Function.comp_def,Equiv.symm_apply_apply]

private theorem cvqcPrivate5_reconstructedInput_clear {v : ℕ} (π : Equiv.Perm (Positions v))
    (bad : Fin 14) (q : cvqcPrivate5_Syn v) :
    syndromeCoordinatePad bad (reconstructedTriple bad (unpermuteSyndromeFlips π q)) =
      fun j => unpermutePhysicalPad π.symm (decoderReconstructedPadTable bad q j) := by
  funext j
  have h := reconstructedDecoderInput_pad_eq bad π q j
  dsimp only at h
  exact (cvqcPrivate5_undoPhysicalPad π _).symm.trans (congrArg (unpermutePhysicalPad π.symm) h)

private theorem cvqcPrivate5_decoderPhysicalPadTable_reindex {v : ℕ} (π : Equiv.Perm (Positions v))
    (k : RegisterKeys v 42) :
    decoderPhysicalPadTable (fun j => unpermutePhysicalPad π.symm (k j)) =
      fun j => unpermutePhysicalPad π.symm (decoderPhysicalPadTable k j) := by
  funext j
  rfl

private theorem cvqcPrivate5_decoderAddressedKeys_zero {v : ℕ} (gs : List (Fin 2 ↪ Fin 42)) :
    runAddressedCnotKeys (v := v) id gs (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have h : registerCNOTKeys (v := v) g (fun _ => ⟨0,0⟩) = fun _ => ⟨0,0⟩ := by
      unfold registerCNOTKeys
      apply (selectedRegister g (Pad (Positions v))).injective
      rw [Equiv.apply_symm_apply]
      refine Prod.ext ?_ rfl
      funext j
      fin_cases j <;> simp [cnotPadUpdate]
    change runAddressedCnotKeys id gs (registerCNOTKeys g (fun _ => ⟨0,0⟩)) = _
    rw [h,ih]

private theorem cvqcPrivate5_originalDecoderClear_zero {v : ℕ} {R : Type*} (η : R → ℂ) :
    runThreeBlockCnot outerDecoderGates (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)) =
      encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) (decodedPhaseInput η) := by
  let k : RegisterKeys v 42 := fun _ => ⟨0,0⟩
  let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)
  have h := originalDecoderCnotAfterSyndrome_clean (Equiv.refl _) k η
  have hZero : applyRegisterPads (Equiv.refl _) k D = D := by
    funext a r
    rw [registerPads_explicit]
    simp only [k,rawZIndex,Equiv.coe_refl,Function.comp_id, add_zero, zero_dotProduct,
      PauliBinary.sign_zero,Finset.prod_const_one,one_mul]
  have hk : runThreeBlockCnotKeys outerDecoderGates k = k := by
    rw [runThreeBlockCnotKeys_eq_word]
    exact cvqcPrivate5_decoderAddressedKeys_zero (threeBlockCNOTWord outerDecoderGates)
  rw [hZero,hk] at h
  exact h

private theorem cvqcPrivate5_originalDecoderClearPackedPad_identity {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ) :
    let ξ (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) :=
      φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
    let U := originalDecoderRetainedPad (Equiv.refl _) (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩) (1 : Matrix R R ℂ)
    originalDecoderPadMatrix (Equiv.refl _) (fun _ => (⟨0,0⟩,⟨0,0⟩)) U 0 *ᵥ ξ = ξ := by
  intro ξ U
  funext x
  let w (j : Fin 11) := x.1 ⟨j,Nat.zero_le _⟩
  have hX : (w ∘ Subtype.val,x.2) = x := by
    apply Prod.ext _ rfl
    funext j
    exact congrArg x.1 (Subtype.ext rfl)
  have h := originalDecoderPadMatrix_input (Equiv.refl (Positions v)) (fun _ => (⟨0,0⟩,⟨0,0⟩)) U φ w x.2
  dsimp only at h
  have hBell : encryptBellPackets v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) φ = φ := by
    funext b r
    simp only [encryptBellPackets,zero_dotProduct,add_zero,PauliBinary.sign_zero,Finset.prod_const_one,one_mul,
      rawZIndex,Equiv.coe_refl,Function.comp_id,Prod.eta]
  have hRet : (U *ᵥ φ w) x.2 = φ w x.2 := by
    unfold U
    rw [originalDecoderRetainedPad_apply,Matrix.one_mulVec]
    change ((∏ j : OriginalDecoderOutsideData, sign ((0 : Report v) ⬝ᵥ (x.2.1 j + 0))) *
      (∏ j : Fin 11, sign ((0 : Report v) ⬝ᵥ (x.2.2.1 j + 0)))) * φ w
        ((fun j => rawZIndex (Equiv.refl _) ⟨0,0⟩ (x.2.1 j)),
         (fun j => rawZIndex (Equiv.refl _) ⟨0,0⟩ (x.2.2.1 j)),x.2.2.2) = φ w x.2
    simp only [zero_dotProduct,add_zero,PauliBinary.sign_zero,Finset.prod_const_one,one_mul,rawZIndex,
      Equiv.coe_refl,Function.comp_id,Prod.eta]
  rw [hBell,hX,hRet] at h
  exact h

private theorem cvqcPrivate5_originalDecoderPackedInput_clearFault {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (p : RegisterKeys v 42) (χ : Qubits 42 → R → ℂ) :
    let C := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) χ
    let H (b : Fin 11 → BellRecord v) := ∏ j,
      encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (originalDecoderEncodedLogicalInput (v := v) χ)
    let fault (b : Fin 11 → BellRecord v) := originalDecoderRetainedPauli (Ref := R) (fun i => p i.val) *ᵥ
      bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ b
    originalDecoderPackedInput (fun a b r => applyRegisterPads (Equiv.refl _) p C a r * H b) =
      fun x => fault (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 := by
  intro C H φ fault
  let z : Pad (Positions v) := ⟨0,0⟩
  have hs := originalDecoderPackedPhysicalFault_encoded (Equiv.refl (Positions v)) (fun _ => z) p
    (fun _ => (z,z)) χ
  dsimp only at hs
  have hC : applyRegisterPads (Equiv.refl _) (fun _ => z) C = C := by
    funext a r
    rw [registerPads_explicit]
    simp only [z,rawZIndex,Equiv.coe_refl,Function.comp_id,add_zero,zero_dotProduct,
      PauliBinary.sign_zero,Finset.prod_const_one,one_mul]
  have hP (j : Fin 42) : unpermutePhysicalPad (Equiv.refl (Positions v)).symm (p j) = p j := by
    rcases p j with ⟨x,y⟩
    simp only [unpermutePhysicalPad,Equiv.symm_symm,Equiv.coe_refl,Function.comp_id]
  dsimp only [C] at hC
  rw [hC] at hs
  simp only [z,dotProduct_zero,zero_dotProduct,add_zero,PauliBinary.sign_zero,Finset.prod_const_one,one_smul,hP] at hs
  exact hs.trans (cvqcPrivate5_originalDecoderClearPackedPad_identity fault)

/-- The unpadded reconstructed row is exactly the clear input used by
the original Bell decoder. Both sides keep the original physical
control positions, all fresh H endpoints and the coherent reference. -/
theorem originalDecoderClearPacked_reconstructed {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (q : cvqcPrivate5_Syn v) (η : R → ℂ) :
    let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)
    let A := syndromeLivePauli bad (reconstructedTriple bad (unpermuteSyndromeFlips π q)) D
    originalDecoderClearPacked A = fun x =>
      originalDecoderReconstructedRows π bad q η (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 := by
  intro D A
  let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad q)
  let p (j : Fin 42) := unpermutePhysicalPad π.symm (Q j)
  let χ := decodedPhaseInput η
  let C := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) χ
  let H (b : Fin 11 → BellRecord v) := ∏ j,
    encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
  let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
    (originalDecoderEncodedLogicalInput (v := v) χ)
  have hC : runThreeBlockCnot outerDecoderGates A = applyRegisterPads (Equiv.refl _) p C := by
    unfold A
    rw [syndromeLivePauli_applyRegisterPads,runThreeBlockCnot_decoder_physicalPauli,cvqcPrivate5_reconstructedInput_clear,
      cvqcPrivate5_decoderPhysicalPadTable_reindex,cvqcPrivate5_originalDecoderClear_zero η]
  let pack (F : RegisterBasis v 42 → R → ℂ) := originalDecoderPackedInput (fun a b r => F a r * H b)
  let fault (b : Fin 11 → BellRecord v) := originalDecoderRetainedPauli (Ref := R) (fun i => p i.val) *ᵥ
    bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ b
  let lift (f : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
      (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) := f (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  have hPack : originalDecoderClearPacked A = pack (applyRegisterPads (Equiv.refl _) p C) :=
    congrArg pack hC
  have hFault : pack (applyRegisterPads (Equiv.refl _) p C) = lift fault :=
    cvqcPrivate5_originalDecoderPackedInput_clearFault p χ
  let e := originalDecoderReconstructedOutsidePauli bad q
  have hKeep : (fun i : OriginalDecoderOutsideData => p i.val) =
        fun i => (⟨(e i).x ∘ π,(e i).z ∘ π⟩ : Pad (Positions v)) := by
    funext i
    change unpermutePhysicalPad π.symm (e i) = _
    simp only [unpermutePhysicalPad,Equiv.symm_symm]
  have hMeas : (fun j => p (decoderHData j)) = clearDecoderDataFault π (decoderMeasuredControlPads bad q) := by
    funext j
    change unpermutePhysicalPad π.symm (decoderMeasuredControlPads bad q j) = _
    simp only [unpermutePhysicalPad,Equiv.symm_symm,clearDecoderDataFault]
  have hRow : fault = originalDecoderReconstructedRows π bad q η := by
    have h := originalDecoderReconstructedRows_formula π bad q η
    dsimp only at h
    unfold fault
    rw [hKeep,hMeas]
    exact h.symm
  exact hPack.trans (hFault.trans (congrArg lift hRow))

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate5_Ext := P.OriginalDecoderExternalReference node member

/-- In the actual original one-bad history the accepted syndrome
amplitude is absorbed on the retained reference, leaving precisely the
original reconstructed Bell rows. -/
theorem originalDecoderClearRows_oneBad
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (y : cvqcPrivate5_Word v) (q : cvqcPrivate5_Syn v)
    (hy : y ∈ nativeOriginalSyndromeAccept v π)
    (M : P.cvqcPrivate5_Ext node member → Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (η : P.cvqcPrivate5_Ext node member → ℂ) :
    let f := unpermuteSyndromeFlips π q
    let D := sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η)
    let ξ (a : RegisterBasis v 42) (r : P.cvqcPrivate5_Ext node member) := syndromeLiveOperator bad (M r) D a r
    let c (r : P.cvqcPrivate5_Ext node member) := originalClearSyndromePauliScalar π y q * oneBadCoefficient v bad (M r) f
    P.originalDecoderClearRows node member (P.originalSyndromeArbitraryClearRow node member π
      (y+(nativeOriginalSyndromeMaskEquiv v q).1) ξ) =
      originalDecoderReconstructedRows π bad q (fun r => c r * η r) := by
  intro f D ξ c
  let η' (r : P.cvqcPrivate5_Ext node member) := c r * η r
  let R := reconstructedTriple bad f
  have h := P.originalSyndromeArbitraryClearRow_oneBad node member π bad y q hy M (originalDecoderSyndromeLogicalPhase η)
  dsimp only at h
  have hD : sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η') = fun a r => c r * D a r := by
    have hψ : originalDecoderSyndromeLogicalPhase η' = fun a r => c r * originalDecoderSyndromeLogicalPhase η a r := by
      funext a r
      unfold originalDecoderSyndromeLogicalPhase η'
      ac_rfl
    rw [hψ]
    funext a r
    exact sourceClearSyndromeData_mulRef v c id (originalDecoderSyndromeLogicalPhase η) a r
  have hRow : (fun a r => originalClearSyndromePauliScalar π y q *
      (oneBadCoefficient v bad (M r) f * syndromeLivePauli bad R D a r)) =
      syndromeLivePauli bad R (sourceClearSyndromeData v (originalDecoderSyndromeLogicalPhase η')) := by
    rw [hD]
    funext a r
    unfold syndromeLivePauli c
    dsimp only
    ac_rfl
  rw [h,hRow]
  funext b r
  exact congrFun (originalDecoderClearPacked_reconstructed π bad q η') (b ∘ Subtype.val,r)

end CCZGlobalPreparationLayout
end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedTrap


set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate6_Tape (v : ℕ) := ∀ k : Fin (14*10),
  (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

/-- A hit on either checked trap of an original effective Bell cut
annihilates the literal accepted reconstructed row, with arbitrary
coherent passive amplitudes and any ciphertext continuation. -/
theorem originalDecoderReconstructedRows_trapZero {v ambient : ℕ} {R O : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (bad : Fin 14) (u : cvqcPrivate6_Tape v) (syn : SyndromeRegisters (Pad (Positions v)))
    (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2)
    (hTrap : ¬ (oneBadReadSupport v split bad u syn
        (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked) :
    originalDecoderLiteralClearDensity π cap F decoded (originalDecoderAbsolutePauliTape d)
      (originalDecoderReconstructedRows π bad syn η) G = 0 := by
  rw [originalDecoderReconstructedRows_formula,originalDecoderLiteralClearDensity_refMatrix]
  exact originalDecoderLiteralClearDensity_oneBad_trapZero π cap F decoded (originalDecoderAbsolutePauliTape d)
    split bad u syn (originalDecoderEncodedLogicalInput (decodedPhaseInput η)) _ hWidth j hTrap

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalCleanLowerAverage


set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 3200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode Distillation CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate7_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate7_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate7_Lower (v : ℕ) := Fin 14 → UseDiscardedPads (Report v × Report v)

/-- The fully retained original ideal parent is the same magic column
at each clear lower report. Only its carried joint reference is
restricted to that report. -/
theorem originalDecoderLiveMagicColumn_lowerMarginal
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) (η : P.cvqcPrivate7_Ext node member → ℂ) :
    let E := P.originalDecoderActiveLowerBasis node member
    let L := P.originalDecoderLowerBasis node member
    traceExtracted ((amplitudeDensity (originalDecoderLiveMagicColumn π k η)).submatrix E.symm E.symm) =
      ∑ l : SyndromeRetiredBank v, amplitudeDensity
        (originalDecoderLiveMagicColumn π k (fun r => η (L.symm (l,r)))) := by
  intro E L
  ext a b
  simp only [traceExtracted,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply,
    amplitudeDensity,Matrix.vecMulVec_apply,Pi.star_apply]
  rfl

/-- Uniform retirement of all 84 original lower packet keys leaves
the same ideal parent column. The original ciphertext and clear
lower report labels are summed on their separate registers. -/
theorem originalDecoderLiveMagicColumn_lowerAverage {B : Type*}
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) (η : P.cvqcPrivate7_Ext node member → ℂ)
    (H : Matrix B (RegisterBasis v 3 × P.cvqcPrivate7_Ext node member) ℂ) :
    let E := P.originalDecoderActiveLowerBasis node member
    let L := P.originalDecoderLowerBasis node member
    let U (q : cvqcPrivate7_Lower v) : Matrix (RegisterBasis v 3 × P.cvqcPrivate7_Ext node member) (RegisterBasis v 3 × P.cvqcPrivate7_Ext node member) ℂ :=
      (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ P.originalDecoderExternalLowerPad node member π q
    let H' (i : SyndromeRetiredBank v) : Matrix B (RegisterBasis v 3 × P.cvqcPrivate7_Rest node member) ℂ :=
      discardedResourceResidual (H.submatrix id E.symm) i
    (Fintype.card (cvqcPrivate7_Lower v) : ℂ)⁻¹ • ∑ q : cvqcPrivate7_Lower v,
      (H*U q) * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H*U q)ᴴ =
      ∑ i : SyndromeRetiredBank v, ∑ l : SyndromeRetiredBank v, amplitudeDensity
        (H' i *ᵥ originalDecoderLiveMagicColumn π k (fun r => η (L.symm (l,r)))) := by
  intro E L U H'
  let σ := amplitudeDensity (originalDecoderLiveMagicColumn π k η)
  calc
    _ = ∑ i : SyndromeRetiredBank v, H' i * traceExtracted (σ.submatrix E.symm E.symm) * (H' i)ᴴ :=
      P.originalDecoderExternalLowerPad_average node member π H σ
    _ = _ := by
      have h := P.originalDecoderLiveMagicColumn_lowerMarginal node member π k η
      change traceExtracted (σ.submatrix E.symm E.symm) = _ at h
      dsimp only [L]
      rw [h]
      simp only [Matrix.mul_sum,Matrix.sum_mul,syndromeDecoderDensity_mulVec]

/-- The clear reference normalization is unchanged after summing all
original lower read labels. -/
theorem originalDecoderLowerReference_clearMass (η : P.cvqcPrivate7_Ext node member → ℂ) :
    let L := P.originalDecoderLowerBasis node member
    (∑ l : SyndromeRetiredBank v, nativePlainMass (fun r => η (L.symm (l,r)))) = nativePlainMass η := by
  intro L
  unfold nativePlainMass
  have h := L.symm.sum_comp (fun x => ‖η x‖^2)
  rw [Fintype.sum_prod_type] at h
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderOutputReference


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

namespace CCZGlobalPreparationLayout

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate8_Raw (v : ℕ) :=
  ((Fin 3 → Fin 3 → Report v) × (Fin 3 → Fin 9 → Report v)) × (OriginalDecoderRemaining 0 → BellRecord v)
private abbrev cvqcPrivate8_Output := OriginalDecoderPadReference v (P.OriginalDecoderExternalReference node member)

/-- Reinsert both original consumed report banks into their actual wire
addresses. The retained output operator can act on the full native
prover, irrespective of the width of its private workspace. -/
noncomputable def originalNodeDecoderTerminalOuter {n : ℕ} (raw : cvqcPrivate8_Raw v)
    (G : Matrix (Qubits n) (P.cvqcPrivate8_Output node member) ℂ) : Matrix (Qubits n) (Qubits ambient) ℂ :=
  let E := P.originalNodeDecoderTerminalBasis node member
  Matrix.of fun x y => if (E y).2 = raw then G x (E y).1 else 0

theorem originalNodeDecoderTerminalOuter_mulVec {n : ℕ} (raw : cvqcPrivate8_Raw v)
    (G : Matrix (Qubits n) (P.cvqcPrivate8_Output node member) ℂ) (ξ : Qubits ambient → ℂ) :
    let E := P.originalNodeDecoderTerminalBasis node member
    P.originalNodeDecoderTerminalOuter node member raw G *ᵥ ξ =
      G *ᵥ fun x => ξ (E.symm (x,raw)) := by
  intro E
  funext x
  let f (y : Qubits ambient) := if (E y).2 = raw then G x (E y).1 * ξ y else 0
  change (∑ y, (if (E y).2 = raw then G x (E y).1 else 0) * ξ y) =
    ∑ a, G x a * ξ (E.symm (a,raw))
  simp only [ite_mul,zero_mul]
  change (∑ y, f y) = _
  rw [← E.symm.sum_comp f,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [f,Equiv.apply_symm_apply,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- Reinstalling the same native original syndrome and Bell records at the
retained triple boundary preserves the exact arbitrarily correlated
reference budget of this decoder outcome. -/
theorem originalNodeDecoderTerminalOuter_reference {n : ℕ} (raw : cvqcPrivate8_Raw v)
    (G : Matrix (Qubits n) (P.cvqcPrivate8_Output node member) ℂ) (Ω : Matrix (P.cvqcPrivate8_Output node member) (P.cvqcPrivate8_Output node member) ℂ) :
    let E := P.originalNodeDecoderTerminalBasis node member
    let ρ : Matrix (P.cvqcPrivate8_Output node member × cvqcPrivate8_Raw v) (P.cvqcPrivate8_Output node member × cvqcPrivate8_Raw v) ℂ :=
      Ω ⊗ₖ Matrix.of fun a b => if a = raw ∧ b = raw then (1 : ℂ) else 0
    refMass (ρ.submatrix E E) (P.originalNodeDecoderTerminalOuter node member raw G) = refMass Ω G := by
  intro E ρ
  let K : Matrix (Qubits n) (P.cvqcPrivate8_Output node member × cvqcPrivate8_Raw v) ℂ :=
    Matrix.of fun x y => if y.2 = raw then G x y.1 else 0
  have hK : P.originalNodeDecoderTerminalOuter node member raw G = K.submatrix id E := rfl
  unfold refMass
  rw [hK,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id,fixedReportLift_mul raw G Ω]

end CCZGlobalPreparationLayout

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderRefinementBudget


set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 2400
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate9_Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev cvqcPrivate9_Word (v : ℕ) := NativeMeasuredWord (cvqcPrivate9_Width v)

/-- The compatible clear outcomes under the original decoder's strict
width and decoded-label guard. -/
abbrev OriginalDecoderLabelOutcomes {v ambient : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel) :=
  let path := originalDecoderLiteralReadPath cap F π decoded
  FutureUseOutcomes (fun _ => cvqcPrivate9_Width v) (fun i => path.select i (path.raw i))
    (fun i _ => path.accept i) 0 11

private theorem cvqcPrivate9_decoderLabel_eq_of_word {v ambient : ℕ} (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (i : Fin 11)
    (b b' : Fin 11 → BellLabel) (w : cvqcPrivate9_Word v)
    (h : w ∈ (originalDecoderLiteralReadPath cap F π b).accept i)
    (h' : w ∈ (originalDecoderLiteralReadPath cap F π b').accept i) : b i = b' i := by
  have strict (d : Fin 11 → BellLabel) (hd : w ∈ (originalDecoderLiteralReadPath cap F π d).accept i) :
      w ∈ strictBellWords v 1 π (fun _ => d i) := by
    change w ∈ (if hi : i.val < 11 then
      if 2*(3*7^v) ≤ ((List.ofFn (F.raw i)).take cap).length then
        strictBellWords v 1 π (fun _ => d ⟨i.val,hi⟩) else ∅ else ∅) at hd
    rw [dif_pos i.isLt] at hd
    split at hd
    · exact hd
    · exact (Finset.notMem_empty _ hd).elim
  have h₁ := (Finset.mem_filter.mp (strict b h)).2 0
  have h₂ := (Finset.mem_filter.mp (strict b' h')).2 0
  exact Prod.ext (Option.some.inj (h₁.1.symm.trans h₂.1)) (Option.some.inj (h₁.2.symm.trans h₂.2))

private theorem cvqcPrivate9_decoderRow_trace {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [nativePlainMass,amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The complete original strict decoder outcome family, including the
decoded labels, consumes at most the incoming coherent clear mass. -/
theorem originalDecoderLiteralClearRows_totalMass_le {v ambient : ℕ} {R : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v))
    (cap : ℕ) (F : NativePacketPathFields ambient) (q : ℕ → cvqcPrivate9_Word v × cvqcPrivate9_Word v)
    (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ) :
    (∑ b : Fin 11 → BellLabel, ∑ y : OriginalDecoderLabelOutcomes π cap F b,
      nativePlainMass (originalDecoderLiteralClearRow π cap F b q φ y)) ≤
      ∑ x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R, ‖φ x.1 x.2‖ ^ 2 := by
  let D := Fin 11 → BellLabel
  let Y (b : D) := OriginalDecoderLabelOutcomes π cap F b
  let path (b : D) := originalDecoderLiteralReadPath cap F π b
  let raw (b : D) (j : ℕ) := (path b).select j ((path b).raw j)
  let test (b : D) (j : ℕ) (_ : cvqcPrivate9_Word v) := (path b).accept j
  let word (t : Σ b : D, Y b) (j : ℕ) := nativePacketAbsoluteOutcomes (raw t.1) (test t.1) 11 t.2 j
  let report (t : Σ b : D, Y b) (j : Fin 11) := originalDecoderClearBell π (word t j+(q j).1)
  have hMem (t : Σ b : D, Y b) (j : Fin 11) : word t j ∈ (path t.1).accept j :=
    nativePacketAbsoluteOutcomes_mem (raw t.1) (test t.1) 11 t.2 j j.isLt
  have hInjective : Function.Injective report := by
    intro a b h
    have hWord (j : Fin 11) : word a j = word b j :=
      add_right_cancel (originalDecoderClearBell_injective π (congrFun h j))
    obtain ⟨u,y⟩ := a
    obtain ⟨u',y'⟩ := b
    have hu : u = u' := by
      funext j
      exact cvqcPrivate9_decoderLabel_eq_of_word π cap F j u u' (word ⟨u,y⟩ j) (hMem ⟨u,y⟩ j)
        ((hWord j).symm ▸ hMem ⟨u',y'⟩ j)
    subst u'
    have hy : y = y' := by
      apply (terminalReadOutcomesEquiv (raw u) (test u) 0 11).symm.injective
      funext j
      apply Subtype.ext
      have e : word ⟨u,y⟩ (0+j.val) = word ⟨u,y'⟩ (0+j.val) := (Nat.zero_add j.val).symm ▸ hWord j
      change nativePacketAbsoluteOutcomes (raw u) (test u) 11 y (0+j.val) =
        nativePacketAbsoluteOutcomes (raw u) (test u) 11 y' (0+j.val) at e
      rwa [nativePacketAbsoluteOutcomes_fin,nativePacketAbsoluteOutcomes_fin] at e
    rw [hy]
  let e : (Σ b : D, Y b) ↪ (Fin 11 → BellRecord v) := ⟨report,hInjective⟩
  let mass (w : Fin 11 → BellRecord v) := nativePlainMass (measureRawPairs v 11 φ w)
  let ξ (x : (Fin 11 → BellRecord v) × OriginalDecoderPadReference v R) := φ x.1 x.2
  have hMass : ∑ w, mass w = nativePlainMass ξ := by
    calc
      _ = (∑ w, amplitudeDensity (measureRawPairs v 11 φ w)).trace.re := by
        simp only [Matrix.trace_sum,Complex.re_sum,cvqcPrivate9_decoderRow_trace,mass]
      _ = _ := by
        rw [originalDecoderBell_marginal,traceExtracted_trace]
        exact cvqcPrivate9_decoderRow_trace ξ
  change (∑ b : D, ∑ y : Y b, mass (e ⟨b,y⟩)) ≤ nativePlainMass ξ
  rw [← Fintype.sum_sigma (fun t : Σ b : D, Y b => mass (e t)),← Finset.sum_map _ e mass,← hMass]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalFixedUseRetirement


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5300
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode Distillation CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev cvqcPrivate10_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate10_Rest := P.OriginalDecoderNoLowerReference node member
private abbrev cvqcPrivate10_Raw (v : ℕ) := Fin 14 → UseBankReports v

@[instance_reducible] private noncomputable def cvqcPrivate10_activeFintype {v : ℕ} {R : Type*} [Fintype R] :
    Fintype (OriginalDecoderPadReference v R) := inferInstance

private theorem cvqcPrivate10_activeResidual_support {v : ℕ} {R B : Type*}
    [Fintype R] [DecidableEq R] (I : Fintype (OriginalDecoderPadReference v R)) (Ω : Matrix R R ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) (r : OriginalDecoderInactiveSlot → Report v) :
    let E := originalDecoderActiveBasis v R
    let U : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω)
    letI := I
    G * U = G →
      discardedResourceResidual (G.submatrix id E.symm) r * ((1 : Matrix (RegisterBasis v 3) _ ℂ) ⊗ₖ Ω) =
        discardedResourceResidual (G.submatrix id E.symm) r := by
  have hI : (cvqcPrivate10_activeFintype : Fintype (OriginalDecoderPadReference v R)) = I := Subsingleton.elim _ _
  rw [← hI]
  dsimp only
  intro h
  have hR := originalDecoderActiveResidual_rightReference Ω G r
  dsimp only at hR
  rw [h] at hR
  exact hR.symm

/-- The original fixed raw record on the remaining reference. -/
noncomputable def originalNodeRetiredFixedUseRecord
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate10_Raw v) :
    Matrix (P.cvqcPrivate10_Rest node member) (P.cvqcPrivate10_Rest node member) ℂ :=
  let D := P.originalNodeParentReferenceEquiv node member split tr
  Matrix.diagonal fun r => if (D r).1 = raw then 1 else 0

/-- The fixed report projector leaves the original lower words untouched. -/
theorem originalNodeDecoderFixedUseRecord_lower
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate10_Raw v) :
    let L := P.originalDecoderLowerBasis node member
    let Ω := P.originalNodeRetiredFixedUseRecord node member split tr raw
    P.originalNodeDecoderFixedUseRecord node member split tr raw =
      ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ Ω).submatrix L L := by
  intro L Ω
  let D := P.originalNodeParentReferenceEquiv node member split tr
  let f (r : P.cvqcPrivate10_Rest node member) := if (D r).1 = raw then (1 : ℂ) else 0
  change Matrix.diagonal (fun x => f (L x).2) =
    ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ Matrix.diagonal f).submatrix L L
  exact (identity_kronecker_diagonal_submatrix L f).symm

private theorem cvqcPrivate10_activeLower_reindex_fixedUseRecord
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate10_Raw v) :
    let E := P.originalDecoderActiveLowerBasis node member
    let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
    let Ω' := P.originalNodeRetiredFixedUseRecord node member split tr raw
    ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω).submatrix E.symm E.symm =
      (1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω') := by
  intro E Ω Ω'
  let L := P.originalDecoderLowerBasis node member
  rw [show Ω = ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ Ω').submatrix L L from
    P.originalNodeDecoderFixedUseRecord_lower node member split tr raw]
  ext a b
  have hA : E.symm a = (a.2.1,L.symm (a.1,a.2.2)) := rfl
  have hB : E.symm b = (b.2.1,L.symm (b.1,b.2.2)) := rfl
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply,hA,hB,L.apply_symm_apply]
  ring

/-- Projecting out the two retired ciphertext packet banks preserves
the fixed original 140-use report on the common residual operator. -/
theorem originalNodeRetiredOuter_fixedUseRecord {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (raw : cvqcPrivate10_Raw v)
    (Q : Matrix (Qubits n) (P.OriginalDecoderRetainedBasis node member) ℂ)
    (hQ : Q * ((1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
      ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ
        P.originalNodeDecoderFixedUseRecord node member split tr raw)) = Q)
    (i : OriginalDecoderInactiveSlot → Report v) (l : SyndromeRetiredBank v) :
    let D := originalDecoderActiveBasis v (P.cvqcPrivate10_Ext node member)
    let E := P.originalDecoderActiveLowerBasis node member
    let H := discardedResourceResidual (Q.submatrix id D.symm) i
    let K := discardedResourceResidual (H.submatrix id E.symm) l
    K * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = K := by
  intro D E H K
  let Ω := P.originalNodeDecoderFixedUseRecord node member split tr raw
  let Ω' := P.originalNodeRetiredFixedUseRecord node member split tr raw
  let V : Matrix (RegisterBasis v 3 × P.cvqcPrivate10_Ext node member) (RegisterBasis v 3 × P.cvqcPrivate10_Ext node member) ℂ :=
    (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω
  let V' : Matrix (RegisterBasis v 3 × P.cvqcPrivate10_Rest node member) (RegisterBasis v 3 × P.cvqcPrivate10_Rest node member) ℂ :=
    (1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ Ω'
  have hH : H * V = H :=
    cvqcPrivate10_activeResidual_support (P.originalDecoderRetainedBasis_fintype node member) Ω Q i hQ
  have hV : V.submatrix E.symm E.symm =
      (1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ V' :=
    P.cvqcPrivate10_activeLower_reindex_fixedUseRecord node member split tr raw
  let K' := H.submatrix id E.symm
  have hK : K' * ((1 : Matrix (SyndromeRetiredBank v) (SyndromeRetiredBank v) ℂ) ⊗ₖ V') = K' := by
    rw [← hV]
    exact (Matrix.submatrix_mul_equiv H V id E.symm E.symm).trans
      (congrArg (fun M => M.submatrix id E.symm) hH)
  have h := discardedResourceResidual_rightReference K' l V'
  rw [hK] at h
  exact h.symm

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedDecoderBudget


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate11_W (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))
private abbrev cvqcPrivate11_Bank (v : ℕ) := OriginalDecoderRetainedPacket → Report v
private abbrev cvqcPrivate11_Tape (v : ℕ) := ∀ k : Fin (14*10),
  (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
    (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

private theorem cvqcPrivate11_decoderRow_trace {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [nativePlainMass,amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- The literal one-bad Bell bank, with its original retained key
uniform, spends at most the incoming fixed joint reference mass.
An effective trap hit at any of the two original Bell rows sets it to zero. -/
theorem originalDecoderReconstructed_uniformBound {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (decoded : Fin 11 → BellLabel) (d : OriginalDecoderPauliTape v)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (u : cvqcPrivate11_Tape v)
    (syn : SyndromeRegisters (Pad (Positions v))) (η : R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2) :
    let E := originalDecoderRetainedReportEquiv v R
    let P (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let ξ := originalDecoderReconstructedRows π bad syn η
    let q := originalDecoderAbsolutePauliTape d
    (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
      (∑ o : OriginalDecoderOutsidePads v,
        (originalDecoderLiteralClearDensity π cap F decoded q ξ (G * P o)).trace.re) ≤
      if (oneBadReadSupport v split bad u syn (originalDecoderHistoryPads q) (.inr j)).map π.symm.toEmbedding ⊆
          (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked then
        refMass ((liveReference (cvqcPrivate11_Bank v) (amplitudeDensity η)).submatrix E E) G
      else 0 := by
  intro E P ξ q
  let c := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  let path := originalDecoderLiteralReadPath cap F π decoded
  let raw i := path.select i (path.raw i)
  let test (i : ℕ) (_ : cvqcPrivate11_W v) := path.accept i
  let Y := FutureUseOutcomes (fun _ => 1*(3*7^v+3*7^v)) raw test 0 11
  let ξ₁ := originalDecoderReconstructedRows π bad syn (fun _ : Unit => 1)
  let row (y : Y) := originalDecoderLiteralClearRow π cap F decoded q ξ₁ y
  let A := originalDecoderRetainedReportEquiv v Unit
  let f (y : Y) (a : cvqcPrivate11_Bank v) := row y (A.symm (a,()))
  by_cases hTest : (oneBadReadSupport v split bad u syn (originalDecoderHistoryPads q) (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
  · rw [if_pos hTest]
    have hφ (y : Y) : originalDecoderLiteralClearRow π cap F decoded q ξ y =
        fun a => f y (E a).1 * η (E a).2 := by
      funext a
      exact originalDecoderReconstructedLiteralClearRow_tensor π cap F decoded d bad syn η y a
    have hTerm (o : OriginalDecoderOutsidePads v) :
        (originalDecoderLiteralClearDensity π cap F decoded q ξ (G * P o)).trace.re =
          ∑ y : Y, nativePlainMass (G *ᵥ (P o *ᵥ fun a => f y (E a).1 * η (E a).2)) := by
      rw [originalDecoderLiteralClearDensity_rows]
      simp only [Matrix.trace_sum,Complex.re_sum,hφ,Matrix.mulVec_mulVec,cvqcPrivate11_decoderRow_trace]
      rfl
    have hBound := originalDecoderLiteralClearRetired_norm_le π cap F decoded q ξ₁
    dsimp only at hBound
    simp only [originalDecoderRetiredClearColumn_norm,ξ₁,originalDecoderReconstructedRows_weight,
      norm_one,one_pow,Fintype.sum_unique] at hBound
    have hLocal (y : Y) : nativePlainMass (f y) = ∑ x : OriginalDecoderPadReference v Unit, ‖row y x‖ ^ 2 := by
      change (∑ a : cvqcPrivate11_Bank v, ‖row y (A.symm (a,()))‖ ^ 2) = _
      rw [← Equiv.sum_comp A.symm (fun x => ‖row y x‖ ^ 2),Fintype.sum_prod_type]
      simp only [Fintype.sum_unique,PUnit.default_eq_unit]
    have hRef : 0 ≤ refMass ((liveReference (cvqcPrivate11_Bank v) (amplitudeDensity η)).submatrix E E) G := by
      have h := originalDecoderRetainedPad_referenceMass π (fun _ : cvqcPrivate11_Bank v => (1 : ℂ)) η G
      dsimp only at h
      rw [← mul_le_mul_iff_right₀ (show 0 < nativePlainMass (fun _ : cvqcPrivate11_Bank v => (1 : ℂ)) by
        simp [nativePlainMass])]
      rw [← h,mul_zero]
      apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      apply Finset.sum_nonneg
      intro o _
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [hTerm]
    rw [Finset.sum_comm,Finset.mul_sum]
    have hAverage (y : Y) : c * (∑ o : OriginalDecoderOutsidePads v,
        nativePlainMass (G *ᵥ (P o *ᵥ fun a => f y (E a).1 * η (E a).2))) =
        nativePlainMass (f y) * refMass ((liveReference (cvqcPrivate11_Bank v) (amplitudeDensity η)).submatrix E E) G :=
      originalDecoderRetainedPad_referenceMass π (f y) η G
    change (∑ y : Y, c * _) ≤ _
    simp only [hAverage,← Finset.sum_mul,hLocal]
    exact (mul_le_mul_of_nonneg_right hBound hRef).trans_eq (one_mul _)
  · rw [if_neg hTest]
    have hZero (o : OriginalDecoderOutsidePads v) :
        originalDecoderLiteralClearDensity π cap F decoded q ξ (G * P o) = 0 :=
      originalDecoderReconstructedRows_trapZero π cap F decoded d split bad u syn η (G * P o) hWidth j hTest
    simp only [hZero,Matrix.trace_zero,Complex.zero_re,Finset.sum_const_zero,mul_zero,le_refl]

end QSampVerif.TriorthogonalCCZ

end


