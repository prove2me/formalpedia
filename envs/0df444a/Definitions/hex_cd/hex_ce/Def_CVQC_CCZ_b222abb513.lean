-- Prove2me | Definitions.hex_cd.hex_ce.Def_CVQC_CCZ_b222abb513
-- name    : CVQC_CCZ_b222abb513
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:06:39.341168+00:00
-- url     : https://prove2.me/theorems/cdce90f8-5326-5e78-a497-5900ce09173e
-- title:
--   CCZ One Bad Post Use
-- statement:
--   - **CCZ One Bad Post Use.** The ideal logical CCZ on the protected data triple, extended as a unitary on its entire physical Hilbert space.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZOneBadPostUse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadPostUse.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZOneBadPostUse.lean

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

import Definitions.hex_1c.hex_0d.Def_CVQC_CCZ_66720b2dd3
import Definitions.hex_c7.hex_c4.Def_CVQC_CCZ_20ffa344ec



set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

namespace QSampVerif.CCZInjection

open TrapCode Distillation TriorthogonalCCZ
open scoped Matrix Classical MatrixOrder ComplexOrder

private def topLabel : Fin 3 → Bool := fun _ => true

private noncomputable def topColumn (v : ℕ) (a : CoordinateTriple v) : ℂ := coordinateEncoder v a topLabel

private noncomputable def topProjection (v : ℕ) : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ :=
  Matrix.vecMulVec (topColumn v) (star (topColumn v))

private theorem topDot (v : ℕ) (d : Fin 3 → Bool) :
    star (topColumn v) ⬝ᵥ (coordinateEncoder v · d) = if d = topLabel then 1 else 0 := by
  have h := congrFun (congrFun (coordinateEncoder_isometry v) topLabel) d
  change ((coordinateEncoder v)ᴴ * coordinateEncoder v) topLabel d = _
  rw [h,Matrix.one_apply]
  by_cases hd : d = topLabel <;> simp [hd,eq_comm]

private theorem topProjection_adjoint (v : ℕ) : (topProjection v)ᴴ = topProjection v := by
  ext a b
  simp only [topProjection,Matrix.conjTranspose_apply,Matrix.vecMulVec_apply,star_mul,Pi.star_apply,star_star,mul_comm]

private theorem topProjection_square (v : ℕ) : topProjection v * topProjection v = topProjection v := by
  unfold topProjection
  rw [Matrix.vecMulVec_mul_vecMulVec]
  have h : star (topColumn v) ⬝ᵥ topColumn v = 1 := by
    change star (topColumn v) ⬝ᵥ (coordinateEncoder v · topLabel) = 1
    have h' := topDot v topLabel
    rw [if_pos (rfl : topLabel = topLabel)] at h'
    exact h'
  rw [h,one_smul]

/-- The ideal logical CCZ on the protected data triple, extended as a
unitary on its entire physical Hilbert space. -/
noncomputable def nativeUseBadIdealCCZ (v : ℕ) : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ :=
  1 - (2 : ℂ) • topProjection v

theorem nativeUseBadIdealCCZ_unitary (v : ℕ) : (nativeUseBadIdealCCZ v)ᴴ * nativeUseBadIdealCCZ v = 1 := by
  have h : (nativeUseBadIdealCCZ v)ᴴ = nativeUseBadIdealCCZ v := by
    unfold nativeUseBadIdealCCZ
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_smul,topProjection_adjoint]
    norm_num
  rw [h]
  unfold nativeUseBadIdealCCZ
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,topProjection_square]
  ext a b
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem all_true_eq (d : Fin 3 → Bool) : (d 0 && d 1 && d 2) = true ↔ d = topLabel := by
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    funext i
    fin_cases i
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  · rintro rfl
    rfl

/-- Ideal CCZ multiplies only the 111 column of the actual triply
authenticated encoder by minus one. -/
theorem nativeUseBadIdealCCZ_encoderColumn (v : ℕ) (d : Fin 3 → Bool) (a : CoordinateTriple v) :
    (nativeUseBadIdealCCZ v * coordinateEncoder v) a d =
      (if d 0 && d 1 && d 2 then -1 else 1) * coordinateEncoder v a d := by
  unfold nativeUseBadIdealCCZ
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul]
  have h : (topProjection v * coordinateEncoder v) a d =
      topColumn v a * (if d = topLabel then 1 else 0) := by
    rw [topProjection,Matrix.vecMulVec_mul]
    change topColumn v a * (star (topColumn v) ⬝ᵥ (coordinateEncoder v · d)) = _
    rw [topDot]
  rw [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,h]
  by_cases hd : d = topLabel
  · subst d
    simp [topLabel,topColumn]
    ring
  · have ht : ¬ (d 0 && d 1 && d 2) = true := fun h => hd ((all_true_eq d).1 h)
    rw [if_neg ht,if_neg hd,mul_zero,mul_zero,sub_zero,one_mul]

/-- Move the native flagged use past the ideal logical CCZ, on arbitrary
encoded data entangled with the retained reference. -/
theorem nativeUseBadIdealCCZ_post_state {Ref : Type*} (v : ℕ)
    (K : Matrix (CoordinateTriple v) (CoordinateTriple v) ℂ)
    (ψ : (Fin 3 → Bool) → Ref → ℂ) (r : Ref) :
    let after (d : Fin 3 → Bool) (t : Ref) := (if d 0 && d 1 && d 2 then -1 else 1) * ψ d t
    K *ᵥ (encodeTrapCoordinate v ψ · r) =
      (K * nativeUseBadIdealCCZ v) *ᵥ (encodeTrapCoordinate v after · r) := by
  dsimp only
  rw [← Matrix.mulVec_mulVec]
  apply congrArg (K *ᵥ ·)
  let E := coordinateEncoder v
  let L (d : Fin 3 → Bool) := (if d 0 && d 1 && d 2 then -1 else 1) * ψ d r
  change (E *ᵥ (ψ · r)) = nativeUseBadIdealCCZ v *ᵥ (E *ᵥ L)
  rw [Matrix.mulVec_mulVec]
  funext a
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro d _
  unfold E L
  rw [nativeUseBadIdealCCZ_encoderColumn]
  by_cases ht : (d 0 && d 1 && d 2) = true
  · simp only [ht,if_true]
    ring
  · simp [ht]

/-- Express the accepted flagged-invocation instrument as a physical
fault applied after the ideal CCZ, retaining the same complete budget. -/
theorem nativeUseBadPostCCZ_budget (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (magic : CoordinateTriple v → ℂ)
    (mask : ∀ k, Fin (nativeUseLayerGroupWidth v k) → ZMod 2) (hMagic : nativePlainMass magic ≤ 1) :
    let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
    let K (j : J) := nativeUseBadWorkingKraus v split tr π magic mask j.1 j.2.1 j.2.2 * nativeUseBadIdealCCZ v
    (∑ j : J, (K j)ᴴ * K j) ≤ 1 := by
  dsimp only
  apply postUnitary_accepted_budget _ _ (nativeUseBadIdealCCZ_unitary v)
  exact nativeUseBadWorkingKraus_budget v split tr π magic mask hMagic

/-- For each fixed outer history, the total squared accepted-syndrome
coefficient of the actual flagged post-CCZ operator is at most one. Each
individual refinement can use its own exact effective syndrome labels. -/
theorem nativeUseBadPostCCZ_coefficient_mass_le (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (bad : Fin 14) (magic : CoordinateTriple v → ℂ)
    (mask : ∀ k, Fin (nativeUseLayerGroupWidth v k) → ZMod 2) (hMagic : nativePlainMass magic ≤ 1) :
    let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
    ∀ mods : J → SyndromeFlips v,
    let K (j : J) := nativeUseBadWorkingKraus v split tr π magic mask j.1 j.2.1 j.2.2 * nativeUseBadIdealCCZ v
    (∑ j : J, ‖oneBadCoefficient v bad (K j) (mods j)‖ ^ 2) ≤ 1 := by
  dsimp only
  intro mods
  let J := (b : UseDecodedRecord) × (NativeUseBareBranchWords v π b 0 10 × RegisterBasis v 6)
  let K (j : J) := nativeUseBadWorkingKraus v split tr π magic mask j.1 j.2.1 j.2.2 * nativeUseBadIdealCCZ v
  have hFamily : (∑ j, (K j)ᴴ * K j) ≤ 1 := nativeUseBadPostCCZ_budget v split tr π magic mask hMagic
  have hColumn (b : Fin 3 → Bool) : (∑ j, ∑ z, ‖(K j * coordinateEncoder v) z b‖ ^ 2) ≤ 1 := by
    have h := kraus_Born_contract K hFamily (fun z => coordinateEncoder v z b)
    rw [coordinateEncoder_column_weight] at h
    simpa only [Matrix.mul_apply,Matrix.mulVec,dotProduct] using h
  refine (Finset.sum_le_sum (fun j _ => oneBadCoefficient_sq_le v bad (K j) (mods j))).trans ?_
  rw [← Finset.sum_div,Finset.sum_comm]
  apply (div_le_iff₀ (show (0 : ℝ) < 8 by norm_num)).mpr
  calc
    _ ≤ ∑ _ : Fin 3 → Bool, (1 : ℝ) := Finset.sum_le_sum fun b _ => hColumn b
    _ = _ := by norm_num

end QSampVerif.CCZInjection


