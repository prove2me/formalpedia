-- Prove2me | Definitions.hex_3d.hex_d5.Def_CVQC_Authentication_6aeb516a00
-- name    : CVQC_Authentication_6aeb516a00
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:16:48.167692+00:00
-- url     : https://prove2.me/theorems/3dd5e048-6f5b-540c-a140-3d38da4c3a8e
-- title:
--   Physical axis matrices on the two extended Pauli branches
-- statement:
--   - **Extended Pauli Sign Physical Axes.** Entry of a physical axis in the canonical or conjugated branch.
--
--   The corresponding formal source files are [Lem_QSampVerif_ExtendedPauliSignPhysicalAxes](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliSignPhysicalAxes.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ExtendedPauliSignPhysicalAxes.lean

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

import Definitions.hex_e2.hex_44.Def_CVQC_Authentication_e6cffab036
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678



set_option autoImplicit false

namespace QSampVerif.ExtendedPauli

open QAlgorithms PauliBinary
open scoped Matrix

private abbrev Word (n : ℕ) := Fin n → ZMod 2

private abbrev matrixProduct {R I C : Type*} [Fintype I]
    (L : Matrix R I ℂ) (M : Matrix I C ℂ) : Matrix R C ℂ :=
  @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid L M

local infixl:70 " *ₘ " => matrixProduct

/-- Entry of a physical axis in the canonical or conjugated branch. -/
noncomputable def sourceBranchEntry (b : Bool) (U : Matrix Bool Bool ℂ) (row col : Bool) : ℂ :=
  if b then star (U row col) else U row col

theorem canonicalGEntry_eq_axis (b : Bool) (q : ZMod 2) :
    canonicalGEntry b q = sourceBranchEntry b sourceAxisG (decide (q = 1)) (!(decide (q = 1))) := by
  have h (q : ZMod 2) : q = 0 ∨ q = 1 := by decide +revert
  rcases h q with h₀ | h₁ <;> subst q <;> cases b <;>
    simp only [canonicalGEntry, show (1 : ZMod 2) + 1 = 0 by decide, zero_add] <;>
    norm_num [branchPhase, sourceBranchEntry, sourceAxisG, pauliX, pauliY, Complex.real_smul,
      Complex.ofReal_inv, PauliBinary.sign] <;> ring

theorem canonicalFEntry_eq_axis (b : Bool) (q : ZMod 2) :
    (branchPhase b * sign (q + 1)) * canonicalGEntry b q =
      sourceBranchEntry b sourceAxisF (decide (q = 1)) (!(decide (q = 1))) := by
  have h (q : ZMod 2) : q = 0 ∨ q = 1 := by decide +revert
  rcases h q with h₀ | h₁ <;> subst q <;> cases b <;>
    simp only [canonicalGEntry, show (1 : ZMod 2) + 1 = 0 by decide, zero_add] <;>
    norm_num [branchPhase, sourceBranchEntry, sourceAxisF, pauliX, pauliY, Complex.real_smul,
      Complex.ofReal_inv, PauliBinary.sign] <;>
    linear_combination (Complex.I_sq) * ((Real.sqrt 2 : ℂ)⁻¹)

private theorem sign_sum_product {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, sign_add, ih]

private theorem dot_sign_product {n : ℕ} (a y : Word n) :
    sign (a ⬝ᵥ y) = ∏ j, if a j = 1 then sign (y j) else 1 := by
  rw [dotProduct, sign_sum_product]
  apply Finset.prod_congr rfl
  intro j _
  have h (q : ZMod 2) : q = 0 ∨ q = 1 := by decide +revert
  rcases h (a j) with h₀ | h₁
  · simp [h₀]
  · simp [h₁]

private theorem mask_pow_product {n : ℕ} (c : ℂ) (a : Word n) :
    c ^ hammingWeight (bitsOfZMod a) = ∏ j, if a j = 1 then c else 1 := by
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hammingWeight,
    bitsOfZMod, decide_eq_true_eq]

theorem canonicalGCoefficient_eq_physical {n : ℕ} (a y : Word n) (b : Bool) :
    canonicalGCoefficient a y b =
      ∏ j, if a j = 1 then sourceBranchEntry b sourceAxisG (bitsOfZMod y j) (!(bitsOfZMod y j)) else 1 := by
  simp only [canonicalGCoefficient_eq_prod, canonicalGEntry_eq_axis, bitsOfZMod]

theorem canonicalFCoefficient_eq_physical {n : ℕ} (a y : Word n) (b : Bool) :
    canonicalFCoefficient a y b =
      ∏ j, if a j = 1 then sourceBranchEntry b sourceAxisF (bitsOfZMod y j) (!(bitsOfZMod y j)) else 1 := by
  rw [canonicalFCoefficient, mask_pow_product, canonicalGCoefficient_eq_prod, dot_sign_product,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : a j = 1
  · simp only [hj, if_true, Pi.add_apply, ← canonicalFEntry_eq_axis, bitsOfZMod]
    ring
  · simp [hj]

private noncomputable def sourceAxisCoefficient {n : ℕ} (U : Matrix Bool Bool ℂ)
    (a y : Word n) (b : Bool) : ℂ :=
  ∏ j, if a j = 1 then sourceBranchEntry b U (bitsOfZMod y j) (!(bitsOfZMod y j)) else 1

/-- Tensor product of the selected physical axes on the data register. -/
noncomputable def sourceAxisTensor {n : ℕ} (b : Bool) (U : Matrix Bool Bool ℂ) (a : Word n) :
    Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun y z => ∏ j, if a j = 1 then sourceBranchEntry b U (bitsOfZMod y j) (bitsOfZMod z j)
    else if y j = z j then 1 else 0

private theorem sourceAxisTensor_entry {n : ℕ} (b : Bool) (U : Matrix Bool Bool ℂ)
    (hDiag : ∀ q, U q q = 0) (a y z : Word n) :
    sourceAxisTensor b U a y z = if z = y + a then sourceAxisCoefficient U a y b else 0 := by
  have hn (q : ZMod 2) : q = 0 ∨ q = 1 := by decide +revert
  by_cases h : z = y + a
  · subst z
    rw [if_pos rfl]
    unfold sourceAxisTensor sourceAxisCoefficient
    simp only [Matrix.of_apply]
    apply Finset.prod_congr rfl
    intro j _
    rcases hn (a j) with h₀ | h₁
    · simp [h₀, Pi.add_apply]
    · have hBit : bitsOfZMod (y + a) j = !(bitsOfZMod y j) := by
        rcases hn (y j) with hY | hY <;> simp [bitsOfZMod, Pi.add_apply, hY, h₁]
      simp [h₁, hBit]
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    unfold sourceAxisTensor
    simp only [Matrix.of_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rcases hn (a j) with h₀ | h₁
    · have hyz : y j ≠ z j := fun hh => hj (by simpa [Pi.add_apply, h₀] using hh.symm)
      simp [h₀, hyz]
    · have hz : z j = y j := by
        have hFin (p q : ZMod 2) : p ≠ q + 1 → p = q := by decide +revert
        exact hFin _ _ (by simpa [Pi.add_apply, h₁] using hj)
      have hBit : bitsOfZMod z j = bitsOfZMod y j := by simp [bitsOfZMod, hz]
      simp [h₁, hBit, sourceBranchEntry, hDiag]

/-- Axis tensor on the canonical data register, with the conjugation register
selecting its branch and the sign register contributing its character. -/
noncomputable def sourceAxisSignedAction {n : ℕ} {D : Type*} [DecidableEq D]
    (U : Matrix Bool Bool ℂ) (a : Word n) :
    Matrix (Word n × (Bool × (Word n × D))) (Word n × (Bool × (Word n × D))) ℂ :=
  Matrix.of fun q r => if q.1 = r.1 ∧ q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2 then
    sign (a ⬝ᵥ q.1) * sourceAxisTensor q.2.1 U a q.2.2.1 r.2.2.1 else 0

private theorem sourceAxisSignedAction_mulVec {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (U : Matrix Bool Bool ℂ) (hDiag : ∀ q, U q q = 0) (a k y : Word n) (b : Bool) (i : D)
    (ψ : Word n × (Bool × (Word n × D)) → ℂ) :
    (sourceAxisSignedAction U a).mulVec ψ (k, b, y, i) =
      sign (a ⬝ᵥ k) * sourceAxisCoefficient U a y b * ψ (k, b, y + a, i) := by
  classical
  let target := (k, b, y + a, i)
  unfold Matrix.mulVec dotProduct
  rw [Finset.sum_eq_single target]
  · simp [sourceAxisSignedAction, target, sourceAxisTensor_entry b U hDiag, dotProduct]
  · rintro ⟨k', b', z, i'⟩ _ hn
    by_cases hp : k = k' ∧ b = b' ∧ i = i'
    · rcases hp with ⟨rfl, rfl, rfl⟩
      have hz : z ≠ y + a := fun h => hn (by simp [h, target])
      simp [sourceAxisSignedAction, sourceAxisTensor_entry b U hDiag, hz]
    · simp [sourceAxisSignedAction, hp]
  · simp

private theorem sourceAxisG_diag (q : Bool) : sourceAxisG q q = 0 := by
  cases q <;> simp [sourceAxisG, pauliX, pauliY]

private theorem sourceAxisF_diag (q : Bool) : sourceAxisF q q = 0 := by
  cases q <;> simp [sourceAxisF, pauliX, pauliY]

variable {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
variable (ρ : ExtendedPauli n →* Matrix D D ℂ)
    (hAdj : ∀ g, (ρ g)ᴴ = ρ g⁻¹) (hCentral : ρ (central n 2) = -1)

theorem signFlaggedExtract_G_matrix (a : Word n) :
    signFlaggedExtract ρ hAdj hCentral *ₘ ρ (gWord (bitsOfZMod a)) =
      sourceAxisSignedAction sourceAxisG a *ₘ signFlaggedExtract ρ hAdj hCentral := by
  apply Matrix.mulVec_injective
  funext ψ p
  rcases p with ⟨k, b, y, i⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAxisSignedAction_mulVec _ sourceAxisG_diag,
    signFlaggedExtract_G, canonicalGCoefficient_eq_physical, sourceAxisCoefficient]

theorem signFlaggedExtract_F_matrix (a : Word n) :
    signFlaggedExtract ρ hAdj hCentral *ₘ ρ (central n (hammingWeight (bitsOfZMod a)) *
      gWord (bitsOfZMod a) * zWord (bitsOfZMod a)) =
      sourceAxisSignedAction sourceAxisF a *ₘ signFlaggedExtract ρ hAdj hCentral := by
  apply Matrix.mulVec_injective
  funext ψ p
  rcases p with ⟨k, b, y, i⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sourceAxisSignedAction_mulVec _ sourceAxisF_diag,
    signFlaggedExtract_F, canonicalFCoefficient_eq_physical, sourceAxisCoefficient]

end QSampVerif.ExtendedPauli


