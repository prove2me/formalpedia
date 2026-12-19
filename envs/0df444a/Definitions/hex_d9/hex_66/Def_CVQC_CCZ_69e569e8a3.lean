-- Prove2me | Definitions.hex_d9.hex_66.Def_CVQC_CCZ_69e569e8a3
-- name    : CVQC_CCZ_69e569e8a3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:06:00.440469+00:00
-- url     : https://prove2.me/theorems/d966ccd8-89c7-523a-94a1-41dacacfd591
-- title:
--   CCZ Native Original One Bad Bare Input
-- statement:
--   - **CCZ Native Original One Bad Bare Input.** A physical child product with one arbitrary flagged magic candidate. The remaining thirteen children are the exact zero-pad ideal columns.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOneBadBareInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadBareInput.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOneBadBareInput.lean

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

import Definitions.hex_3c.hex_1a.Def_CVQC_CCZ_3d3967d343
import Definitions.hex_31.hex_4a.Def_CVQC_CCZ_200aeb7296
import Definitions.hex_11.hex_d4.Def_CVQC_CCZ_19eb914d34



set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxSize 512

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode Distillation CCZInjection
open scoped Matrix Classical

private abbrev Bare (v : ℕ) (s : Fin 11) := NativeUseBareRegister v s Unit
private abbrev Good := NativeUseOtherInvocations

private noncomputable def idealChild (v : ℕ) := authenticatedMagicColumn (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩)

private theorem goodBareColumn (v : ℕ) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (a : CoordinateTriple v × NativeUseOtherData bad) (i : Good bad)
    (x : Bare v (nativeUseLayerStage 0 i)) :
    let z := (cast (congrArg (Bare v) (nativeUseLayerStage_initial i)) x).1
    nativeUseOneBadBareColumn v bad magic a i x = idealChild v (z ∘ Fin.castAdd 3) *
      ∏ j : Fin 3, innerColumn v (a.2 i j) (z (j.natAdd 3)) := by
  intro z
  unfold nativeUseOneBadBareColumn
  rw [dif_neg i.property]
  exact (encodeNativeUseMagicDataColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) (a.2 i) z).trans
    (congrArg (idealChild v (z ∘ Fin.castAdd 3) * ·) (Finset.prod_congr rfl fun j _ => cipherBasis_clear v _ _))

private theorem badBareColumn (v : ℕ) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (a : CoordinateTriple v × NativeUseOtherData bad) (x : Bare v (nativeUseLayerStage 0 bad)) :
    let z := (cast (congrArg (Bare v) (nativeUseLayerStage_initial bad)) x).1
    nativeUseOneBadBareColumn v bad magic a bad x =
      magic (z ∘ Fin.castAdd 3) * if (z ∘ Fin.natAdd 3) = a.1 then 1 else 0 := by
  intro z
  unfold nativeUseOneBadBareColumn
  rw [dif_pos rfl]
  rfl

private theorem originalNodeBareData_apply (v : ℕ) (x : Fin 14 → RegisterBasis v 6) (i : Fin 14) (j : Fin 3) :
    (fun k => let f : Fin 3 × Fin 14 := finProdFinEquiv.symm k; x f.2 (f.1.natAdd 3))
      (transversalAddress i j) = x i (j.natAdd 3) := by
  let E : Fin 3 × Fin 14 ≃ Fin 42 := finProdFinEquiv
  exact congrArg (fun f : Fin 3 × Fin 14 => x f.2 (f.1.natAdd 3)) (E.symm_apply_apply (j,i))

private theorem flaggedLogicalExpansion {R : Type*} (v : ℕ) (bad : Fin 14)
    (φ : Qubits 42 → R → ℂ) (x : Fin 14 → RegisterBasis v 6) (r : R) :
    let a : RegisterBasis v 42 := fun k =>
      let f : Fin 3 × Fin 14 := finProdFinEquiv.symm k
      x f.2 (f.1.natAdd 3)
    let B := syndromeLogicalCoordinateChart bad
    encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r =
      ∑ d : NativeUseOtherData bad, (∏ i : Good bad, ∏ j : Fin 3,
        innerColumn v (d i j) (x i (j.natAdd 3))) *
        encodeTrapCoordinate v (fun l t => φ (B.symm (l,oneBadOtherBits bad d)) t) (x bad ∘ Fin.natAdd 3) r := by
  intro a B
  rw [encodeRegister_syndromeCoordinate]
  unfold encodeTrapCoordinate syndromeOtherEncoding
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← (oneBadOtherBits bad).sum_comp]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro l _
  have hE := syndromeCoordinateChart_apply v bad a
  let E := syndromeCoordinateChart v bad
  have hF : (E a).1 = x bad ∘ Fin.natAdd 3 :=
    funext fun j => (congrFun (congrArg Prod.fst hE) j).trans (originalNodeBareData_apply v x bad j)
  have hG (i : Good bad) (j : Fin 3) : (E a).2 j i = x i (j.natAdd 3) :=
    (congrFun (congrFun (congrArg Prod.snd hE) j) i).trans (originalNodeBareData_apply v x i j)
  simp only [show syndromeCoordinateChart v bad a = E a from rfl,hF,hG]
  rw [Finset.prod_comm]
  ac_rfl

/-- A physical child product with one arbitrary flagged magic candidate.
The remaining thirteen children are the exact zero-pad ideal columns. -/
noncomputable def originalNodeOneBadChildColumn {R : Type*} (v : ℕ) (bad : Fin 14)
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ) (a : Fin 14 → RegisterBasis v 3) (r : R) : ℂ :=
  magic (a bad) * (∏ i : Good bad, idealChild v (a i)) * η r

/-- An original node with all fourteen ideal children is the same
one-coordinate input with any ideal child as its distinguished slot. -/
theorem originalNodeOneBadChildColumn_allGood {R : Type*} (v : ℕ) (bad : Fin 14)
    (η : R → ℂ) (a : Fin 14 → RegisterBasis v 3) (r : R) :
    originalNodeOneBadChildColumn v bad
      (authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩)) η a r =
      (∏ i, authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩) (a i)) * η r := by
  let f (i : Fin 14) := idealChild v (a i)
  change (f bad * ∏ i : Good bad, f i.1) * η r = (∏ i, f i) * η r
  rw [Fintype.prod_eq_mul_prod_compl bad]
  rw [Finset.prod_subtype ({bad}ᶜ) (fun i => by simp : ∀ i, i ∈ ({bad}ᶜ : Finset (Fin 14)) ↔ i ≠ bad) f]

private theorem originalOuterPlus_ref {R : Type*} (η : R → ℂ) (b : Qubits 42) (r : R) :
    encodeThree (fun _ t => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t) (transversalBasis b) r =
      outerEncodedPlus b * η r := by
  unfold outerEncodedPlus encodeThree
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp only [mul_one,zero_mul,mul_assoc]

/-- Re-express the literal original encoder and child amplitudes on the
bare carrier with the single distinguished faulty coordinate. -/
theorem originalNodeBareWorkingColumn_oneBad {R : Type*} (v : ℕ) (bad : Fin 14)
    (magic : CoordinateTriple v → ℂ) (η : R → ℂ) :
    originalNodeBareWorkingColumn v (originalNodeOneBadChildColumn v bad magic η) =
      nativeUseOneBadBareInput v bad magic
        (fun a d r => encodeTrapCoordinate v (fun l t =>
          oneBadOuterLogicalInput bad (fun _ u => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η u) l d t) a r) := by
  funext w
  let x := (nativeUseBareInitialEquiv v Unit (w.1,())).1
  let r := w.2
  let a : RegisterBasis v 42 := fun k => let f : Fin 3 × Fin 14 := finProdFinEquiv.symm k; x f.2 (f.1.natAdd 3)
  let M := magic (x bad ∘ Fin.castAdd 3)
  let C := ∏ i : Good bad, idealChild v (x i ∘ Fin.castAdd 3)
  let T : CoordinateTriple v := x bad ∘ Fin.natAdd 3
  let ψ (l : Blocks Logical) (t : R) := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^6 * η t
  let φ (d : Qubits 42) (t : R) := encodeThree ψ (transversalBasis d) t
  let K (d : NativeUseOtherData bad) := ∏ i : Good bad, ∏ j : Fin 3, innerColumn v (d i j) (x i (j.natAdd 3))
  let A (b : CoordinateTriple v) (d : NativeUseOtherData bad) :=
    encodeTrapCoordinate v (fun l t => oneBadOuterLogicalInput bad ψ l d t) b r
  have hData : originalNodeBareEncoderData v x * η r = ∑ d, K d * A T d := by
    calc
      _ = encodeRegister v 42 (Equiv.refl _) (fun _ => ⟨0,0⟩) φ a r := by
        unfold originalNodeBareEncoderData encodeRegister
        rw [Finset.sum_mul]
        simp only [φ,ψ,originalOuterPlus_ref,a,mul_assoc]
      _ = _ := flaggedLogicalExpansion v bad φ x r
  have hProd (p : CoordinateTriple v × NativeUseOtherData bad) :
      (∏ i, nativeUseOneBadBareColumn v bad magic p i (w.1 i)) =
        (M * if T = p.1 then 1 else 0) * (C * K p.2) := by
    let f (i : Fin 14) := nativeUseOneBadBareColumn v bad magic p i (w.1 i)
    change (∏ i, f i) = _
    rw [Fintype.prod_eq_mul_prod_compl bad]
    rw [Finset.prod_subtype ({bad}ᶜ) (fun i => by simp : ∀ i, i ∈ ({bad}ᶜ : Finset (Fin 14)) ↔ i ≠ bad) f]
    unfold f
    rw [badBareColumn]
    change (M * if T = p.1 then 1 else 0) * _ = _
    apply congrArg ((M * if T = p.1 then 1 else 0) * ·)
    simp only [goodBareColumn,Finset.prod_mul_distrib]
    rfl
  change originalNodeBareEncoderData v x * ((M * C) * η r) =
    ∑ p : CoordinateTriple v × NativeUseOtherData bad,
      (∏ i, nativeUseOneBadBareColumn v bad magic p i (w.1 i)) * A p.1 p.2
  calc
    _ = (M * C) * (originalNodeBareEncoderData v x * η r) := by ac_rfl
    _ = _ := by
      rw [hData, Fintype.sum_prod_type]
      simp only [hProd]
      rw [Finset.sum_comm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_eq_single T]
      · simp only [if_true,mul_one]
        ac_rfl
      · intro t _ h
        simp only [if_neg (Ne.symm h),mul_zero,zero_mul]
      · simp

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


