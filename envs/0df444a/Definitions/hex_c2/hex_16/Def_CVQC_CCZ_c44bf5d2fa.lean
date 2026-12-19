-- Prove2me | Definitions.hex_c2.hex_16.Def_CVQC_CCZ_c44bf5d2fa
-- name    : CVQC_CCZ_c44bf5d2fa
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:45:30.482897+00:00
-- url     : https://prove2.me/theorems/c216894b-a44e-51a5-852d-59e6284e1d73
-- title:
--   CCZ Native Original Decoder Lower Reference
-- statement:
--   - **CCZ Native Original Decoder Lower Reference.** The lower output packets remain distinct physical wires in the original external reference after both decoder resource endpoints are separated.
--   - **CCZ Native Original Decoder Packed Factor.** In the original decoder chart, an arbitrary coherent factored data input and the eleven original H pairs carry the physical data fault as its separate measured and unmeasured clear components.
--   - **CCZ Native Original Initial Magic Columns.** Six working ciphertext coordinates separate exactly into the three original magic columns and the three outer-code data columns.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderLowerReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderLowerReference.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderPackedFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderPackedFactor.lean), [Lem_QSampVerif_CCZNativeOriginalInitialMagicColumns](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalInitialMagicColumns.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderLowerReference.lean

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
import Definitions.hex_04.hex_30.Def_CVQC_CCZ_c03914bed3
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderLowerReference


set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 6200
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

private abbrev cvqcPrivate1_Ext := P.OriginalDecoderExternalReference node member
private abbrev cvqcPrivate1_Ref := AmbientPacketReference (P.syndromePlace node member)
private abbrev cvqcPrivate1_In := RegisterBasis v 42 × P.cvqcPrivate1_Ref node member
private abbrev cvqcPrivate1_Out := OriginalDecoderBasis v (P.OriginalDecoderRetainedBasis node member) 0

/-- The lower output packets remain distinct physical wires in the
original external reference after both decoder resource endpoints are separated. -/
noncomputable def originalDecoderLowerPlace :
    Fin (14*6) × Fin (3*7^v) ↪ {j // j ∉ Set.range (P.originalDecoderSecondFreshPlace node member)} where
  toFun := P.originalUseLowerDecoderWire node member
  inj' := by
    intro x y h
    have h' := congrArg (Subtype.val ∘ Subtype.val) h
    change P.originalUseLowerPlace node member x = P.originalUseLowerPlace node member y at h'
    exact (P.originalUseLowerPlace node member).injective h'

/-- The final decoder reference after separating the 84 original
retired lower packets at their actual physical addresses. -/
abbrev OriginalDecoderNoLowerReference :=
  RelativePacketReference (P.originalDecoderLowerPlace node member)

noncomputable def originalDecoderLowerBasis :
    P.cvqcPrivate1_Ext node member ≃ SyndromeRetiredBank v × P.OriginalDecoderNoLowerReference node member :=
  (relativePacketBasis (P.originalDecoderLowerPlace node member)).trans
    ((Equiv.arrowCongr (finProdFinEquiv : Fin 14 × Fin 6 ≃ Fin (14*6)).symm (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem originalDecoderLowerBasis_at (r : P.cvqcPrivate1_Ext node member) (i : Fin 14) (j : Fin 6) :
    (P.originalDecoderLowerBasis node member r).1 (i,j) =
      P.originalUseDecoderLowerBank node member r i j := by
  funext u
  change (relativePacketBasis (P.originalDecoderLowerPlace node member) r).1 (finProdFinEquiv (i,j)) u = _
  rw [relativePacketBasis_placed]
  rfl

theorem originalDecoderLowerBasis_syndrome (a : RegisterBasis v 42) (r : P.cvqcPrivate1_Ref node member) :
    (P.originalDecoderLowerBasis node member (P.originalDecoderFullInputBasis node member (a,r)).2.2.2).1 =
      (P.originalUseSyndromeReferenceBasis node member r).1 := by
  funext p
  obtain ⟨i,j⟩ := p
  rw [P.originalDecoderLowerBasis_at]
  have h := congrFun (congrFun (P.originalUseDecoderLowerBank_syndrome node member a r) i) j
  exact h

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderPackedFactor


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

attribute [local irreducible] originalDecoderPackedInput originalDecoderPadMatrix

/-- In the original decoder chart, an arbitrary coherent factored data
input and the eleven original H pairs carry the physical data fault
as its separate measured and unmeasured clear components. -/
theorem originalDecoderPackedPhysicalFault_ofRows {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k q : RegisterKeys v 42) (keys : DecoderPairKeys v)
    (D : RegisterBasis v 42 → R → ℂ) (φ : (Fin 11 → BellRecord v) → OriginalDecoderPadReference v R → ℂ)
    (hΦ : let H (b : Fin 11 → BellRecord v) := ∏ j,
        encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
      originalDecoderPackedInput (fun a b r => D a r * H b) =
        fun x => φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2) :
    let actual (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (b j).1 (b j).2
    let p j := unpermutePhysicalPad π.symm (q j)
    let s := ∏ j, PauliBinary.sign ((q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (q j).x)
    let used j := (k (decoderHData j),(keys j).1)
    let o : OriginalDecoderOutsidePads v := (fun j => k j.val,fun j => (keys j).2)
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let C := originalDecoderRetainedPauli (Ref := R) (fun j => p j.val)
    let faultRows (w : Fin 11 → BellRecord v) := C *ᵥ bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ w
    originalDecoderPackedInput actual = s • (originalDecoderPadMatrix π used T 0 *ᵥ
      (fun x => faultRows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) := by
  intro actual p s used o T C faultRows
  let H (b : Fin 11 → BellRecord v) := ∏ j,
    encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
  let plain (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : R) :=
    applyRegisterPads (Equiv.refl _) p D a r * H b
  let A := originalDecoderPadMatrix π used T 0
  have hActual : originalDecoderPackedInput actual = s • (A *ᵥ originalDecoderPackedInput plain) :=
    originalDecoderPackedPhysicalFault π k q keys D
  have hPlain : originalDecoderPackedInput plain = fun x => faultRows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 :=
    originalDecoderPackedProduct_dataFault p D H φ hΦ
  exact hActual.trans (congrArg (fun f => s • (A *ᵥ f)) hPlain)

private abbrev cvqcPrivate2_SynKeys (v : ℕ) := SyndromeRegisters (Pad (Positions v))

private theorem cvqcPrivate2_decoderPackedCipher_alreadyPadded {v : ℕ} {R : Type*}
    (π : Equiv.Perm (Positions v)) (k q : RegisterKeys v 42) (keys : DecoderPairKeys v)
    (ψ : Qubits 42 → R → ℂ) :
    let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ
    let H (w : Fin 11 → BellRecord v) := ∏ j,
      encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
    originalDecoderPackedInput (fun a w r => applyRegisterPads (Equiv.refl _) q (encodeRegister v 42 π k ψ) a r * H w) =
      originalDecoderPackedInput (fun a w r => applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) a r * H w) := by
  intro D H
  have hD : encodeRegister v 42 π k ψ = applyRegisterPads π k D :=
    funext fun a => funext fun r => (applyRegisterPads_encodeRegister π k ψ a r).symm
  exact congrArg (fun f => originalDecoderPackedInput (fun a w r => applyRegisterPads (Equiv.refl _) q f a r * H w)) hD

private theorem cvqcPrivate2_decoderPackedEncoder_clearChart {v : ℕ} {R : Type*} (ψ : Qubits 42 → R → ℂ) :
    let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ
    let H (b : Fin 11 → BellRecord v) := ∏ j, encryptedHadamardResource v (Equiv.refl _) ⟨0,0⟩ ⟨0,0⟩ (b j).1 (b j).2
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (originalDecoderEncodedLogicalInput (v := v) ψ)
    originalDecoderPackedInput (fun a b r => D a r * H b) = fun x => φ (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 :=
  originalDecoderPackedInput_encoded ψ

/-- A coherent encoded logical vector in the exact original packed
decoder chart admits the measured-control and retained-data fault form. -/
theorem originalDecoderPackedPhysicalFault_encoded {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (k q : RegisterKeys v 42) (keys : DecoderPairKeys v) (ψ : Qubits 42 → R → ℂ) :
    let D := encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ
    let actual (a : RegisterBasis v 42) (w : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) q (applyRegisterPads π k D) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
    let p j := unpermutePhysicalPad π.symm (q j)
    let s := ∏ j, PauliBinary.sign ((q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (q j).x)
    let used j := (k (decoderHData j),(keys j).1)
    let o : OriginalDecoderOutsidePads v := (fun j => k j.val,fun j => (keys j).2)
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let C := originalDecoderRetainedPauli (Ref := R) (fun j => p j.val)
    let φ := encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩)
      (originalDecoderEncodedLogicalInput (v := v) ψ)
    let faultRows (w : Fin 11 → BellRecord v) := C *ᵥ bellPairBankDataFault v 11 (fun j => p (decoderHData j)) φ w
    originalDecoderPackedInput actual = s • (originalDecoderPadMatrix π used T 0 *ᵥ
      (fun x => faultRows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) :=
  originalDecoderPackedPhysicalFault_ofRows π k q keys
    (encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) ψ)
    (encodeBellPairs v 11 (Equiv.refl _) (fun _ => ⟨0,0⟩) (fun _ => ⟨0,0⟩) (originalDecoderEncodedLogicalInput ψ))
    (cvqcPrivate2_decoderPackedEncoder_clearChart ψ)

/-- The original inverse-decoder output has the reconstructed clear
Bell rows after removal of the original key and a single scalar phase. -/
theorem originalDecoderPackedReconstructed_amplitude {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : cvqcPrivate2_SynKeys v)
    (k : RegisterKeys v 42) (keys : DecoderPairKeys v) (η : R → ℂ) :
    let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
    let actual (a : RegisterBasis v 42) (w : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) Q (encodeRegister v 42 π k (decodedPhaseInput η)) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
    let s := ∏ j, PauliBinary.sign ((Q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (Q j).x)
    let used j := (k (decoderHData j),(keys j).1)
    let o : OriginalDecoderOutsidePads v := (fun j => k j.val,fun j => (keys j).2)
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let rows := originalDecoderReconstructedRows π bad syn η
    originalDecoderPackedInput actual = s • (originalDecoderPadMatrix π used T 0 *ᵥ
      (fun x => rows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) := by
  intro Q actual s used o T rows
  let z : Pad (Positions v) := ⟨0,0⟩
  let input := decodedPhaseInput η
  let D := encodeRegister v 42 (Equiv.refl _) (fun _ => z) input
  let actual' (a : RegisterBasis v 42) (w : Fin 11 → BellRecord v) (r : R) :=
    applyRegisterPads (Equiv.refl _) Q (applyRegisterPads π k D) a r *
      ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
  let A := originalDecoderPadMatrix π used T 0
  let lift (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) := rows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  have hActual : originalDecoderPackedInput actual = originalDecoderPackedInput actual' :=
    cvqcPrivate2_decoderPackedCipher_alreadyPadded π k Q keys input
  have hRows : originalDecoderPackedInput actual' = s • (A *ᵥ lift) :=
    originalDecoderPackedPhysicalFault_encoded π k Q keys input
  exact hActual.trans hRows

/-- The structural enumeration of the packed decoder chart. Fixing it
before specialization keeps it independent of any transported chart
enumeration on the particular ambient reference. -/
noncomputable def decoderDefaultFintype {v : ℕ} {R : Type*} [Fintype R] :
    Fintype (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) := inferInstance

/-- The reconstructed physical input identity also holds when the
original retained chart supplies its finite enumeration by transport. -/
theorem originalDecoderPackedReconstructed_ofBasis {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (I : Fintype (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0))
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (syn : cvqcPrivate2_SynKeys v)
    (k : RegisterKeys v 42) (keys : DecoderPairKeys v) (η : R → ℂ) :
    letI := I
    let Q := decoderPhysicalPadTable (decoderReconstructedPadTable bad syn)
    let actual (a : RegisterBasis v 42) (w : Fin 11 → BellRecord v) (r : R) :=
      applyRegisterPads (Equiv.refl _) Q (encodeRegister v 42 π k (decodedPhaseInput η)) a r *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (w j).1 (w j).2
    let s := ∏ j, PauliBinary.sign ((Q j).z ⬝ᵥ (k j).x+(k j).z ⬝ᵥ (Q j).x)
    let used j := (k (decoderHData j),(keys j).1)
    let o : OriginalDecoderOutsidePads v := (fun j => k j.val,fun j => (keys j).2)
    let T := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let rows := originalDecoderReconstructedRows π bad syn η
    originalDecoderPackedInput actual = s • (originalDecoderPadMatrix π used T 0 *ᵥ
      (fun x => rows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2)) := by
  intro Q actual s used o T rows
  let A := originalDecoderPadMatrix π used T 0
  let lift (x : OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0) := rows (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2
  let mul (J : Fintype (OriginalDecoderBasis v (OriginalDecoderPadReference v R) 0)) :=
    letI := J
    A *ᵥ lift
  have h : originalDecoderPackedInput actual = s • mul decoderDefaultFintype :=
    originalDecoderPackedReconstructed_amplitude π bad syn k keys η
  have hEnum : decoderDefaultFintype = I := Subsingleton.elim _ _
  exact h.trans (congrArg (fun J => s • mul J) hEnum)

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalInitialMagicColumns


set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

namespace QSampVerif.CCZInjection

open QAlgorithms TrapCode Distillation TriorthogonalCCZ
open scoped Classical Matrix

private abbrev cvqcPrivate3_Tail (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) :=
  NativeUseResourceTail v split tr 0 10

private def cvqcPrivate3_nativeUseWorkingSplit : Qubits 6 ≃ Qubits 3 × Qubits 3 :=
  (Equiv.arrowCongr (finSumFinEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6).symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow (Fin 3) (Fin 3) Bool)

private def cvqcPrivate3_nativeUseLayerWorkingSplit :
    (Fin 14 → Qubits 6) ≃ NativeUseLayerData × NativeUseLayerData :=
  (Equiv.piCongrRight fun _ : Fin 14 => cvqcPrivate3_nativeUseWorkingSplit).trans
    (Equiv.arrowProdEquivProdArrow (Fin 14) (fun _ => Qubits 3) (fun _ => Qubits 3))

private theorem cvqcPrivate3_nativeUseWorkingSplit_symm_magic (x : Qubits 3 × Qubits 3) (r : Fin 3) :
    cvqcPrivate3_nativeUseWorkingSplit.symm x (r.castAdd 3) = x.1 r := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (Sum.elim x.1 x.2) (e.symm (e (.inl r))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem cvqcPrivate3_nativeUseWorkingSplit_symm_data (x : Qubits 3 × Qubits 3) (r : Fin 3) :
    cvqcPrivate3_nativeUseWorkingSplit.symm x (r.natAdd 3) = x.2 r := by
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  change (Sum.elim x.1 x.2) (e.symm (e (.inr r))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem cvqcPrivate3_nativeUseLayerLoadMagic_split {Ref : Type*}
    (ψ : NativeUseLayerData → Ref → ℂ) (a d : NativeUseLayerData) (r : Ref) :
    nativeUseLayerLoadMagic ψ (nativeUseLayerInitialLogicalEquiv.symm (cvqcPrivate3_nativeUseLayerWorkingSplit.symm (a,d))) r =
      ψ d r * ∏ i : Fin 14, (magicState (a i 0,a i 1,a i 2) : ℂ) := by
  let E := nativeUseLayerInitialLogicalEquiv
  let x := cvqcPrivate3_nativeUseLayerWorkingSplit.symm (a,d)
  have hBits (i : Fin 14) : nativeUseLayerInitialBits (E.symm x) i = x i :=
    congrFun (E.apply_symm_apply x) i
  change nativeUseLayerLoadMagic ψ (E.symm x) r = _
  unfold nativeUseLayerLoadMagic
  simp only [hBits]
  have hD : (fun i : Fin 14 => ![x i 3,x i 4,x i 5]) = d := by
    funext i j
    have h (t : Fin 3) : x i (t.natAdd 3) = d i t := cvqcPrivate3_nativeUseWorkingSplit_symm_data (a i,d i) t
    calc
      ![x i 3,x i 4,x i 5] j = x i (j.natAdd 3) := by fin_cases j <;> rfl
      _ = d i j := h j
  have hA (i : Fin 14) :
      (x i 0,x i 1,x i 2) = (a i 0,a i 1,a i 2) :=
    Prod.ext (cvqcPrivate3_nativeUseWorkingSplit_symm_magic (a i,d i) 0)
      (Prod.ext (cvqcPrivate3_nativeUseWorkingSplit_symm_magic (a i,d i) 1) (cvqcPrivate3_nativeUseWorkingSplit_symm_magic (a i,d i) 2))
  change ψ (fun i => ![x i 3,x i 4,x i 5]) r * (∏ i, (magicState (x i 0,x i 1,x i 2) : ℂ)) = _
  rw [hD]
  simp only [hA]

/-- Six working ciphertext coordinates separate exactly into the
three original magic columns and the three outer-code data columns. -/
theorem nativeUseLayerInitialCipherColumn_split {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : OriginalUsePads v) (b : UseDecodedRecord) (a d : Qubits 3) (x : RegisterBasis v 6 × cvqcPrivate3_Tail v split tr) :
    let k := nativeUseOriginalWorkingPads p
    nativeUseLayerInitialCipherColumn v split tr π p b (cvqcPrivate3_nativeUseWorkingSplit.symm (a,d)) x =
      ((∏ j : Fin 3, cipherBasis v π (k (j.castAdd 3)) (a j) (x.1 (j.castAdd 3))) *
        ∏ j : Fin 3, cipherBasis v π (k (j.natAdd 3)) (d j) (x.1 (j.natAdd 3))) *
      nativeUseOriginalCipherResourceTail v split tr π p b 0 10 x.2 := by
  intro k
  let e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv
  let f (j : Fin 6) := cipherBasis v π (k j) (cvqcPrivate3_nativeUseWorkingSplit.symm (a,d) j) (x.1 j)
  change (∏ j, f j) * _ = _
  rw [← e.prod_comp f,Fintype.prod_sum_type]
  have hA (j : Fin 3) : f (e (.inl j)) =
      cipherBasis v π (k (j.castAdd 3)) (a j) (x.1 (j.castAdd 3)) := by
    change cipherBasis v π (k (j.castAdd 3)) (cvqcPrivate3_nativeUseWorkingSplit.symm (a,d) (j.castAdd 3)) (x.1 (j.castAdd 3)) = _
    rw [cvqcPrivate3_nativeUseWorkingSplit_symm_magic]
  have hD (j : Fin 3) : f (e (.inr j)) =
      cipherBasis v π (k (j.natAdd 3)) (d j) (x.1 (j.natAdd 3)) := by
    change cipherBasis v π (k (j.natAdd 3)) (cvqcPrivate3_nativeUseWorkingSplit.symm (a,d) (j.natAdd 3)) (x.1 (j.natAdd 3)) = _
    rw [cvqcPrivate3_nativeUseWorkingSplit_symm_data]
  simp only [hA,hD]

private theorem cvqcPrivate3_loadedProduct_sum {I A X : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype X]
    (e : X ≃ (I → A) × (I → A)) (f : X → ℂ) (M P : I → A → ℂ) (C : A → ℂ)
    (g : I → ℂ) (ψ : (I → A) → ℂ)
    (hf : ∀ a d : I → A, f (e.symm (a,d)) =
      (∏ i, M i (a i) * C (a i)) * ((∏ i, P i (d i)) * ψ d * ∏ i, g i)) :
    (∑ a, f a) =
      (∏ i, ∑ a, M i a * C a) * (∏ i, g i) *
        ∑ d : I → A, (∏ i, P i (d i)) * ψ d := by
  rw [← e.symm.sum_comp f,Fintype.sum_prod_type]
  simp only [hf,← Finset.sum_mul,← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun i t => M i t * C t)]
  let A' := ∏ i, ∑ a, M i a * C a
  let B := ∏ i, g i
  let D := ∑ d : I → A, (∏ i, P i (d i)) * ψ d
  change A' * (D * B) = A' * B * D
  rw [mul_comm D B,← mul_assoc]

attribute [local irreducible] nativeUseLayerOriginalPadMatrix nativeUseLayerInitialCipherColumn
  nativeUseClearLayerEncode nativeUseLayerInitialEquiv nativeUseOriginalCipherResourceTail

private theorem cvqcPrivate3_loadedCipherProduct_sum {v : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (z : Fin 14 → RegisterBasis v 6 × cvqcPrivate3_Tail v split tr)
    (χ : (Fin 14 → Qubits 6) → ℂ) (ψ : NativeUseLayerData → ℂ)
    (hχ : ∀ a d : NativeUseLayerData, χ (cvqcPrivate3_nativeUseLayerWorkingSplit.symm (a,d)) =
      ψ d * ∏ i : Fin 14, (magicState (a i 0,a i 1,a i 2) : ℂ)) :
    let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
    let m (i : Fin 14) := authenticatedMagicColumn π (k i ∘ Fin.castAdd 3) ((z i).1 ∘ Fin.castAdd 3)
    let g (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z i).2
    let D := ∑ d : NativeUseLayerData,
      (∏ i : Fin 14, ∏ j : Fin 3, cipherBasis v π (k i (j.natAdd 3)) (d i j) ((z i).1 (j.natAdd 3))) * ψ d
    (∑ a : Fin 14 → Qubits 6, (∏ i, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i) (a i) (z i)) * χ a) =
      (∏ i, m i) * (∏ i, g i) * D := by
  intro k m g D
  let S := cvqcPrivate3_nativeUseLayerWorkingSplit
  let f (a : Fin 14 → Qubits 6) :=
    (∏ i, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i) (a i) (z i)) * χ a
  let M (i : Fin 14) (a : Qubits 3) := ∏ j : Fin 3,
    cipherBasis v π (k i (j.castAdd 3)) (a j) ((z i).1 (j.castAdd 3))
  let P (i : Fin 14) (d : Qubits 3) := ∏ j : Fin 3,
    cipherBasis v π (k i (j.natAdd 3)) (d j) ((z i).1 (j.natAdd 3))
  let C (a : Qubits 3) := (magicState (a 0,a 1,a 2) : ℂ)
  have hAt (a d : NativeUseLayerData) :
      f (S.symm (a,d)) = (∏ i, M i (a i) * C (a i)) * (((∏ i, P i (d i)) * ψ d) * ∏ i, g i) := by
    have hQ (i : Fin 14) : nativeUseLayerInitialCipherColumn v split tr π (p i) (b i)
        (S.symm (a,d) i) (z i) = (M i (a i) * P i (d i)) * g i :=
      nativeUseLayerInitialCipherColumn_split split tr π (p i) (b i) (a i) (d i) (z i)
    have hC : χ (S.symm (a,d)) = ψ d * ∏ i, C (a i) := hχ a d
    have hProd : (∏ i : Fin 14, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i)
        (S.symm (a,d) i) (z i)) = ∏ i, (M i (a i) * P i (d i)) * g i :=
      Finset.prod_congr rfl (fun i _ => hQ i)
    have hLeft : f (S.symm (a,d)) = (∏ i, (M i (a i) * P i (d i)) * g i) * (ψ d * ∏ i, C (a i)) :=
      congrArg₂ (fun u v : ℂ => u * v) hProd hC
    have hRight : (∏ i, (M i (a i) * P i (d i)) * g i) * (ψ d * ∏ i, C (a i)) =
        (∏ i, M i (a i) * C (a i)) * (((∏ i, P i (d i)) * ψ d) * ∏ i, g i) := by
      simp only [Finset.prod_mul_distrib]
      ac_rfl
    exact hLeft.trans hRight
  let A (i : Fin 14) := ∑ a : Qubits 3, M i a * C a
  have hSum : (∑ a, f a) = (∏ i, A i) * (∏ i, g i) * D :=
    cvqcPrivate3_loadedProduct_sum S f M P C g ψ hAt
  have hM : (∏ i, A i) = ∏ i, m i :=
    Finset.prod_congr rfl (fun _ _ => rfl)
  exact hSum.trans (congrArg (fun r : ℂ => r * (∏ i, g i) * D) hM)

/-- Loading fourteen original good child triples under their retained
keys gives exactly the product of those ciphertext columns, the single
coherent encoded data state and the original selected resource bank. -/
theorem nativeUseLayerOriginalPadMatrix_loadMagic {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (p : Fin 14 → OriginalUsePads v) (b : Fin 14 → UseDecodedRecord)
    (ψ : NativeUseLayerData → Ref → ℂ) (x : NativeUseLayerRegister v split tr 0 Ref) :
    let E := nativeUseLayerInitialEquiv v split tr Ref
    let z := E x
    let k (i : Fin 14) := nativeUseOriginalWorkingPads (p i)
    let m (i : Fin 14) := authenticatedMagicColumn π (k i ∘ Fin.castAdd 3) ((z.1 i).1 ∘ Fin.castAdd 3)
    let g (i : Fin 14) := nativeUseOriginalCipherResourceTail v split tr π (p i) (b i) 0 10 (z.1 i).2
    let D := ∑ d : NativeUseLayerData,
      (∏ i : Fin 14, ∏ j : Fin 3, cipherBasis v π (k i (j.natAdd 3)) (d i j) ((z.1 i).1 (j.natAdd 3))) *
        ψ d z.2
    (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic ψ)) x =
      (∏ i, m i) * (∏ i, g i) * D := by
  intro E z k m g D
  let L := nativeUseLayerInitialLogicalEquiv
  let χ (a : Fin 14 → Qubits 6) (r : Ref) := nativeUseLayerLoadMagic ψ (L.symm a) r
  have hχ : nativeUseLayerLoadMagic ψ = fun a r => χ (L a) r := by
    funext a r
    unfold χ
    rw [L.symm_apply_apply]
  let f (a : Fin 14 → Qubits 6) :=
    (∏ i, nativeUseLayerInitialCipherColumn v split tr π (p i) (b i) (a i) (z.1 i)) * χ a z.2
  have hFirst :
      (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
        nativeUseClearLayerEncode v split tr b 0 (nativeUseLayerLoadMagic ψ)) x = ∑ a, f a := by
    exact (congrArg (fun g => (nativeUseLayerOriginalPadMatrix v split tr π p b 0 *ᵥ
      nativeUseClearLayerEncode v split tr b 0 g) x) hχ).trans
      (nativeUseLayerOriginalPadMatrix_initial_mulVec v split tr π p b χ x)
  have hSum : (∑ a, f a) = (∏ i, m i) * (∏ i, g i) * D :=
    cvqcPrivate3_loadedCipherProduct_sum split tr π p b z.1 (fun a => χ a z.2) (fun d => ψ d z.2)
      (fun a d => cvqcPrivate3_nativeUseLayerLoadMagic_split ψ a d z.2)
  exact hFirst.trans hSum

end QSampVerif.CCZInjection

end


