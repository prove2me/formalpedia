-- Prove2me | Definitions.hex_6f.hex_ee.Def_CVQC_CCZ_3a60d11e9a
-- name    : CVQC_CCZ_3a60d11e9a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:23:51.893119+00:00
-- url     : https://prove2.me/theorems/6feee023-e383-565b-82a1-79a7831aa5c3
-- title:
--   CCZ Native Original Decoder Working Rows
-- statement:
--   - **CCZ Native Original Decoder Working Rows.** The original eleven addressed H reads agree with the full native parallel Bell contraction on the same output data/receiver chart.
--   - **CCZ Native Original Decoder Magic Rows.** At the original terminal decoder boundary, rejoin the eleven fresh receivers with the 31 other original working data packets.
--   - **CCZ Native Original Decoder Encoded Input.** Logical left input of each original Bell pair, and the untouched fresh resource receiver contracted into the outside physical reference. The 42 original data packets may have any jointly encoded amplitudes.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderWorkingRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderWorkingRows.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderMagicRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderMagicRows.lean), [Lem_QSampVerif_CCZNativeOriginalDecoderEncodedInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderEncodedInput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderWorkingRows.lean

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
import Definitions.hex_b3.hex_42.Def_CVQC_CCZ_c17d5a9439
import Definitions.hex_4b.hex_6b.Def_CVQC_QuantumCircuits_6f0b53bf15


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderWorkingRows


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript PauliBinary CCZGlobalPreparationLayout
open scoped Classical Matrix

private noncomputable def cvqcPrivate1_decoderPrefixInput {v : ℕ} (k : ℕ) (x : Fin k → Report v)
    (a : RegisterBasis v 42) : RegisterBasis v 42 :=
  (selectedRegister originalDecoderDataSlots (Report v)).symm
    ((fun j => if h : j.val < k then x ⟨j.val,h⟩ else a (originalDecoderDataSlots j)),
      fun i => a i.val)

private theorem cvqcPrivate1_decoderPrefixInput_zero {v : ℕ} (x : Fin 0 → Report v) (a : RegisterBasis v 42) :
    cvqcPrivate1_decoderPrefixInput 0 x a = a := by
  unfold cvqcPrivate1_decoderPrefixInput
  simp only [Nat.not_lt_zero]
  exact (selectedRegister originalDecoderDataSlots (Report v)).symm_apply_apply a

private theorem cvqcPrivate1_decoderPrefixInput_succ {v k : ℕ} (hk : k < 11) (a : RegisterBasis v 42)
    (t : Fin k → Report v) (x : Report v) :
    cvqcPrivate1_decoderPrefixInput k t (Function.update a (decoderHData ⟨k,hk⟩) x) =
      cvqcPrivate1_decoderPrefixInput (k+1) (Fin.snoc t x) a := by
  let j : Fin 11 := ⟨k,hk⟩
  let E := selectedRegister originalDecoderDataSlots (Report v)
  apply E.injective
  unfold cvqcPrivate1_decoderPrefixInput
  change E (E.symm _) = E (E.symm _)
  rw [E.apply_symm_apply,E.apply_symm_apply]
  apply Prod.ext
  · funext i
    change (if h : i.val < k then t ⟨i.val,h⟩ else Function.update a (decoderHData j) x (decoderHData i)) =
      if h : i.val < k+1 then Fin.snoc (α := fun _ => Report v) t x ⟨i.val,h⟩ else a (decoderHData i)
    by_cases hi : i.val < k
    · rw [dif_pos hi,dif_pos (by omega : i.val < k+1)]
      change t ⟨i.val,hi⟩ = Fin.snoc (α := fun _ => Report v) t x (⟨i.val,hi⟩ : Fin k).castSucc
      rw [Fin.snoc_castSucc]
    · have hle : k ≤ i.val := Nat.le_of_not_gt hi
      by_cases hEq : i.val = k
      · have e : i = j := Fin.ext hEq
        subst i
        change (if h : k < k then t ⟨k,h⟩ else Function.update a (decoderHData j) x (decoderHData j)) =
          if h : k < k+1 then Fin.snoc (α := fun _ => Report v) t x ⟨k,h⟩ else a (decoderHData j)
        rw [dif_neg (Nat.lt_irrefl k),dif_pos (Nat.lt_succ_self k),Function.update_self]
        exact (Fin.snoc_last (α := fun _ => Report v) x t).symm
      · rw [dif_neg hi,dif_neg (by omega : ¬ i.val < k+1)]
        exact Function.update_of_ne (fun h => hEq (congrArg Fin.val (originalDecoderDataSlots.injective h))) _ _
  · funext i
    exact Function.update_of_ne (fun h => i.2 ⟨j,h.symm⟩) _ _

private noncomputable def cvqcPrivate1_decoderPhysicalBellKernel {v : ℕ} (π : Equiv.Perm (Positions v))
    (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v) (j : Fin 11) (z a : Report v) : ℂ :=
  plusTrapScale (Positions v) * sign ((raw j).1 ⬝ᵥ z) *
    encryptedHadamardResource v π (p j).1 (p j).2 ((raw j).2+z) a

private theorem cvqcPrivate1_decoderWorkingPrefix_sum {v : ℕ} {Ref : Type*} (π : Equiv.Perm (Positions v))
    (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ) (k : ℕ) (hk : k ≤ 11)
    (a : RegisterBasis v 42) (r : Ref) :
    decoderWorkingPrefix π p raw φ ⟨k,by omega⟩ a r =
      ∑ t : Fin k → Report v, (∏ i : Fin k,
        cvqcPrivate1_decoderPhysicalBellKernel π p raw ⟨i.val,i.isLt.trans_le hk⟩ (t i) (a (decoderHData ⟨i.val,i.isLt.trans_le hk⟩))) *
          φ (cvqcPrivate1_decoderPrefixInput k t a) r := by
  induction k generalizing a with
  | zero =>
    change decoderWorkingPrefix π p raw φ 0 a r = _
    simp only [decoderWorkingPrefix,Fin.induction_zero,Fin.prod_univ_zero,cvqcPrivate1_decoderPrefixInput_zero,one_mul]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
  | succ k ih =>
    have hlt : k < 11 := by omega
    let g : Fin 11 := ⟨k,hlt⟩
    let e : Report v × (Fin k → Report v) ≃ (Fin (k+1) → Report v) :=
      Fin.snocEquiv (fun _ => Report v)
    change decoderWorkingPrefix π p raw φ g.succ a r = _
    rw [← e.sum_comp _ ,Fintype.sum_prod_type]
    simp only [decoderWorkingPrefix,Fin.induction_succ]
    change physicalHadamardAt v 42 π (decoderHData g) (p g).1 (p g).2 (raw g)
      (decoderWorkingPrefix π p raw φ g.castSucc) a r = _
    unfold physicalHadamardAt TrapCode.fourier
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    have hPrev := ih (Nat.le_of_lt hlt) (Function.update a (decoderHData g) z)
    change decoderWorkingPrefix π p raw φ g.castSucc (Function.update a (decoderHData g) z) r = _ at hPrev
    rw [hPrev]
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have he : e (z,t) = Fin.snoc t z := rfl
    rw [he,Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last]
    rw [← cvqcPrivate1_decoderPrefixInput_succ hlt]
    have hProduct : (∏ i : Fin k,
        cvqcPrivate1_decoderPhysicalBellKernel π p raw ⟨i.val,i.isLt.trans_le (by omega)⟩ (t i)
          (Function.update a (decoderHData g) z (decoderHData ⟨i.val,i.isLt.trans_le (by omega)⟩))) =
      ∏ i : Fin k, cvqcPrivate1_decoderPhysicalBellKernel π p raw ⟨i.val,i.isLt.trans_le (by omega)⟩ (t i)
        (a (decoderHData ⟨i.val,i.isLt.trans_le (by omega)⟩)) := by
      apply Finset.prod_congr rfl
      intro i _
      apply congrArg (cvqcPrivate1_decoderPhysicalBellKernel π p raw ⟨i.val,i.isLt.trans_le (by omega)⟩ (t i))
      apply Function.update_of_ne
      intro heq
      have hg : i.val = k := congrArg Fin.val (originalDecoderDataSlots.injective heq)
      exact i.isLt.ne hg
    rw [hProduct]
    change _ = _
    simp only [cvqcPrivate1_decoderPhysicalBellKernel,Fin.val_castSucc,Fin.val_last]
    exact (show ∀ A B C D E : ℂ, A * (B * ((C*D)*E)) = (C*(A*B*E))*D by intros; ring) _ _ _ _ _

/-- The original eleven addressed H reads agree with the full native
parallel Bell contraction on the same output data/receiver chart. -/
theorem originalDecoderWorkingPrefix_measureRawPairs {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (p : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (φ : RegisterBasis v 42 → Ref → ℂ) (a : RegisterBasis v 42) (r : Ref) :
    let ψ (b : Fin 11 → BellRecord v) (_ : Unit) :=
      let x := (selectedRegister originalDecoderDataSlots (Report v)).symm
        (fun j => (b j).1,fun i => a i.val)
      φ x r * ∏ j, encryptedHadamardResource v π (p j).1 (p j).2
        (b j).2 (a (decoderHData j))
    decoderWorkingPrefix π p raw φ 11 a r = measureRawPairs v 11 ψ raw () := by
  intro ψ
  have h := cvqcPrivate1_decoderWorkingPrefix_sum π p raw φ 11 le_rfl a r
  change decoderWorkingPrefix π p raw φ 11 a r = _ at h
  rw [h]
  unfold measureRawPairs
  apply Finset.sum_congr rfl
  intro t _
  have hT : cvqcPrivate1_decoderPrefixInput 11 t a =
      (selectedRegister originalDecoderDataSlots (Report v)).symm (t,fun i => a i.val) := by
    unfold cvqcPrivate1_decoderPrefixInput
    congr
    funext j
    exact dif_pos j.isLt
  rw [hT]
  simp only [cvqcPrivate1_decoderPhysicalBellKernel,ψ,Fin.eta]
  let coeff (j : Fin 11) := plusTrapScale (Positions v) * sign ((raw j).1 ⬝ᵥ t j)
  let resource (j : Fin 11) := encryptedHadamardResource v π (p j).1 (p j).2 ((raw j).2+t j) (a (decoderHData j))
  let value := φ ((selectedRegister originalDecoderDataSlots (Report v)).symm (t,fun i => a i.val)) r
  change (∏ j, coeff j * resource j) * value = (∏ j, coeff j) * (value * ∏ j, resource j)
  rw [Finset.prod_mul_distrib,mul_assoc,mul_comm (∏ j, resource j) value]

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderMagicRows


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

/-- At the original terminal decoder boundary, rejoin the eleven
fresh receivers with the 31 other original working data packets. -/
noncomputable def originalDecoderWorkingOutput {v : ℕ} {Ref : Type*} (r : OriginalDecoderPadReference v Ref) :
    RegisterBasis v 42 :=
  (selectedRegister originalDecoderDataSlots (Report v)).symm (r.2.1,r.1)

/-- The zero-history original physical Bell contraction is the
authenticated decoded pair of magic triples. Its exact amplitude
scalar and final key book are those of the original accepted replay. -/
theorem originalDecoderCleanBellRows_magic {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (k final : RegisterKeys v 42) (c : ℂ) (η : Ref → ℂ)
    (h : decoderFramePrefix π keys raw k 11 = some (final,c)) :
    let φ (pairs : Fin 11 → BellRecord v) (r : OriginalDecoderPadReference v Ref) :=
      let a := (selectedRegister originalDecoderDataSlots (Report v)).symm (fun j => (pairs j).1,r.1)
      encodeRegister v 42 π k (decodedPhaseInput η) a r.2.2 *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (pairs j).2 (r.2.1 j)
    measureRawPairs v 11 φ raw = fun r =>
      c * encodeRegister v 42 π final
        (decodedColumns (fun q => (magicState (q 0,q 1,q 2) : ℂ)) (fun q => (magicState (q 0,q 1,q 2) : ℂ)) η)
        (originalDecoderWorkingOutput r) r.2.2 := by
  intro φ
  funext r
  let a := originalDecoderWorkingOutput r
  have ho (j : OriginalDecoderOutsideData) : a j.val = r.1 j :=
    selectedRegister_symm_unused originalDecoderDataSlots _ _ j
  have hFresh (j : Fin 11) : a (decoderHData j) = r.2.1 j :=
    selectedRegister_symm_used originalDecoderDataSlots _ _ j
  have hRow := originalDecoderWorkingPrefix_measureRawPairs π keys raw
    (encodeRegister v 42 π k (decodedPhaseInput η)) a r.2.2
  simp only [ho,hFresh] at hRow
  change decoderWorkingPrefix π keys raw (encodeRegister v 42 π k (decodedPhaseInput η)) 11 a r.2.2 =
    measureRawPairs v 11 (fun b (_ : Unit) => φ b r) raw () at hRow
  have hMemory : measureRawPairs v 11 (fun b (_ : Unit) => φ b r) raw () =
      measureRawPairs v 11 φ raw r := rfl
  rw [← hMemory,← hRow,decoderWorkingPrefix_factor, h,Option.elim_some,decoderLogicalPrefix_complete]

/-- The original accepted decoder leaves an ideal keyed CCZ triple on
the exact live coordinates, with a normalized discarded register and
the same unnormalized branch scalar. -/
theorem originalDecoderCleanBellRows_retainedMagic {v : ℕ} {Ref : Type*}
    (π : Equiv.Perm (Positions v)) (keys : DecoderPairKeys v) (raw : Fin 11 → BellRecord v)
    (k final : RegisterKeys v 42) (c : ℂ) (η : Ref → ℂ)
    (h : decoderFramePrefix π keys raw k 11 = some (final,c)) :
    let φ (pairs : Fin 11 → BellRecord v) (r : OriginalDecoderPadReference v Ref) :=
      let a := (selectedRegister originalDecoderDataSlots (Report v)).symm (fun j => (pairs j).1,r.1)
      encodeRegister v 42 π k (decodedPhaseInput η) a r.2.2 *
        ∏ j, encryptedHadamardResource v π (keys j).1 (keys j).2 (pairs j).2 (r.2.1 j)
    ∃ outside : (OutsideSelection firstCandidateAddress → Report v) → ℂ,
      (∑ x, ‖outside x‖^2) = 1 ∧ ∀ r,
        let a := originalDecoderWorkingOutput r
        let live := selectedRegister firstCandidateAddress (Report v) a
        measureRawPairs v 11 φ raw r = c *
          ((authenticatedMagicColumn π (final ∘ firstCandidateAddress) live.1 * η r.2.2) * outside live.2) := by
  intro φ
  obtain ⟨outside,hNorm,hFactor⟩ := decodedCipher_selected_factor π final η
  refine ⟨outside,hNorm,?_⟩
  intro r a live
  have hRow := originalDecoderCleanBellRows_magic π keys raw k final c η h
  change measureRawPairs v 11 φ raw = _ at hRow
  rw [hRow]
  apply congrArg (fun z : ℂ => c*z)
  have hOpt := hFactor live.1 live.2 r.2.2
  rw [show (selectedRegister firstCandidateAddress (Report v)).symm (live.1,live.2) = a from
    (congrArg (selectedRegister firstCandidateAddress (Report v)).symm (Prod.eta (p := live))).trans
      ((selectedRegister firstCandidateAddress (Report v)).symm_apply_apply a)] at hOpt
  exact hOpt

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalDecoderEncodedInput


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection NativeFixedTranscript Distillation
open scoped Classical Matrix

private abbrev cvqcPrivate3_K₀ (v : ℕ) : Pad (Positions v) := ⟨0,0⟩

/-- Logical left input of each original Bell pair, and the untouched
fresh resource receiver contracted into the outside physical reference.
The 42 original data packets may have any jointly encoded amplitudes. -/
noncomputable def originalDecoderEncodedLogicalInput {v : ℕ} {Ref : Type*}
    (ψ : Qubits 42 → Ref → ℂ) (a : Fin 11 → BellLabel) (r : OriginalDecoderPadReference v Ref) : ℂ :=
  focusSelectedRegister originalDecoderDataSlots (Equiv.refl _) (fun _ => cvqcPrivate3_K₀ v) ψ
      (fun j => (a j).1) (r.1,r.2.2) *
    ∏ j, ∑ b : Bool, cipherBasis v (Equiv.refl _) (cvqcPrivate3_K₀ v) b (r.2.1 j) * hadamardPair (a j).2 b

private theorem cvqcPrivate3_clearDecoderResource_expand (v : ℕ) (a b : Report v) :
    encryptedHadamardResource v (Equiv.refl _) (cvqcPrivate3_K₀ v) (cvqcPrivate3_K₀ v) a b =
      ∑ l : Bool, cipherBasis v (Equiv.refl _) (cvqcPrivate3_K₀ v) l a *
        (∑ r : Bool, cipherBasis v (Equiv.refl _) (cvqcPrivate3_K₀ v) r b * hadamardPair l r) := by
  change encodedPair v (Equiv.refl _) (cvqcPrivate3_K₀ v) (cvqcPrivate3_K₀ v)
    (fun (l : BellLabel) (_ : Unit) => hadamardPair l.1 l.2) a b () = _
  rw [encodedPair_as_kernel,Fintype.sum_prod_type]
  simp only [encodedPairKernel_eq_tensor,Finset.mul_sum,mul_assoc]

private theorem cvqcPrivate3_decoderPairProduct_sum {n : ℕ} (A B H : Fin n → Bool → ℂ) (D : (Fin n → Bool) → ℂ) :
    (∑ l : Fin n → Bool, (∏ j, A j (l j)) * D l) * (∏ j, ∑ b : Bool, B j b * H j b) =
      ∑ l : Fin n → BellLabel, (∏ j, A j (l j).1 * B j (l j).2) *
        (D (fun j => (l j).1) * ∏ j, H j (l j).2) := by
  let pair := (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool)).symm
  rw [Fintype.prod_sum,Finset.sum_mul,← pair.sum_comp _,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hPair (j : Fin n) : pair (l,t) j = (l j,t j) := rfl
  simp only [Finset.prod_mul_distrib,hPair]
  exact (show ∀ a b c d : ℂ, (a*b)*(c*d) = (a*c)*(b*d) by intros; ring) _ _ _ _

/-- After the original inverse CNOTs have decoded the data packet
register, regroup it with the eleven original fresh H pairs. The
measured chart is an authenticated Bell bank with an arbitrary joint
retained reference, as required by the native low and high tests. -/
theorem originalDecoderPackedInput_encoded {v : ℕ} {Ref : Type*}
    (ψ : Qubits 42 → Ref → ℂ) :
    let φ (a : RegisterBasis v 42) (b : Fin 11 → BellRecord v) (r : Ref) :=
      encodeRegister v 42 (Equiv.refl _) (fun _ => cvqcPrivate3_K₀ v) ψ a r *
        ∏ j, encryptedHadamardResource v (Equiv.refl _) (cvqcPrivate3_K₀ v) (cvqcPrivate3_K₀ v) (b j).1 (b j).2
    let χ := originalDecoderEncodedLogicalInput (v := v) ψ
    originalDecoderPackedInput φ = fun x =>
      encodeBellPairs v 11 (Equiv.refl _) (fun _ => cvqcPrivate3_K₀ v) (fun _ => cvqcPrivate3_K₀ v) χ
        (fun j => x.1 ⟨j,Nat.zero_le _⟩) x.2 := by
  intro φ χ
  funext x
  let b (j : Fin 11) := x.1 ⟨j,Nat.zero_le _⟩
  let r := x.2
  let E := selectedRegister originalDecoderDataSlots (Report v)
  let a := E.symm (fun j => (b j).1,r.1)
  let D := focusSelectedRegister originalDecoderDataSlots (Equiv.refl _) (fun _ => cvqcPrivate3_K₀ v) ψ
  let H (j : Fin 11) (i : Bool) :=
    ∑ k : Bool, cipherBasis v (Equiv.refl _) (cvqcPrivate3_K₀ v) k (r.2.1 j) * hadamardPair i k
  have hA : a ∘ originalDecoderDataSlots = fun j => (b j).1 := by
    funext j
    exact selectedRegister_symm_used originalDecoderDataSlots _ _ j
  have hR : (fun i : OriginalDecoderOutsideData => a i.val) = r.1 := by
    funext j
    exact selectedRegister_symm_unused originalDecoderDataSlots _ _ j
  change encodeRegister v 42 (Equiv.refl _) (fun _ => cvqcPrivate3_K₀ v) ψ a r.2.2 *
    (∏ j, encryptedHadamardResource v (Equiv.refl _) (cvqcPrivate3_K₀ v) (cvqcPrivate3_K₀ v) (b j).2 (r.2.1 j)) = _
  rw [encodeRegister_select originalDecoderDataSlots,hA,hR]
  simp only [cvqcPrivate3_clearDecoderResource_expand]
  change encodeRegister v 11 (Equiv.refl _) (fun _ => cvqcPrivate3_K₀ v) D (fun j => (b j).1) (r.1,r.2.2) *
      (∏ j, ∑ i : Bool, cipherBasis v (Equiv.refl _) (cvqcPrivate3_K₀ v) i (b j).2 * H j i) =
    encodeBellPairs v 11 (Equiv.refl _) (fun _ => cvqcPrivate3_K₀ v) (fun _ => cvqcPrivate3_K₀ v) χ b r
  unfold encodeBellPairs encodeRegister
  simp only [encodedPairKernel_eq_tensor]
  exact cvqcPrivate3_decoderPairProduct_sum (fun j i => cipherBasis v (Equiv.refl _) (cvqcPrivate3_K₀ v) i (b j).1)
    (fun j i => cipherBasis v (Equiv.refl _) (cvqcPrivate3_K₀ v) i (b j).2) H (fun l => D l (r.1,r.2.2))

end QSampVerif.TriorthogonalCCZ

end


