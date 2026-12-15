-- Prove2me | solution 1 for AntiSymCheap.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:51:14.480616+00:00
-- url     : https://prove2.me/submissions/0ae4899e-90ff-45aa-b5c0-f4894040e2c6

import Mathlib
import Definitions.hex_54.hex_92.Def_AntiSymCheap_Basic

open scoped Matrix BigOperators
open QAlgorithms.Schur

namespace AntiSymCheapAux
open AntiSymCheap

lemma permOp_mul (d n : ℕ) (σ ρ : Equiv.Perm (Fin n)) :
    permOp d n σ * permOp d n ρ = permOp d n (σ * ρ) := by
  ext y x
  simp only [permOp, tensorPermutation, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rfl

lemma card_firstK {n k : ℕ} (hk : k ≤ n) : (firstK n k).card = k := by
  unfold firstK
  rw [Fin.card_filter_val_lt]
  omega

lemma mem_firstK {n k : ℕ} (i : Fin n) : i ∈ firstK n k ↔ i.val < k := by
  simp [firstK]

lemma mem_fixingOutside {n : ℕ} (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    σ ∈ fixingOutside S ↔ ∀ i, i ∉ S → σ i = i := by
  simp [fixingOutside]

lemma signC_mul {n : ℕ} (σ ρ : Equiv.Perm (Fin n)) : signC (σ * ρ) = signC σ * signC ρ := by
  simp [signC, Equiv.Perm.sign_mul]

lemma signC_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) : signC σ * signC σ = 1 := by
  rw [← signC_mul]
  simp only [signC, Equiv.Perm.sign_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

lemma fixing_mul {n : ℕ} {S : Finset (Fin n)} {σ ρ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fixingOutside S) (hρ : ρ ∈ fixingOutside S) : σ * ρ ∈ fixingOutside S := by
  rw [mem_fixingOutside] at *
  intro i hi
  rw [Equiv.Perm.mul_apply, hρ i hi, hσ i hi]

lemma fixing_inv {n : ℕ} {S : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fixingOutside S) : σ⁻¹ ∈ fixingOutside S := by
  rw [mem_fixingOutside] at *
  intro i hi
  rw [Equiv.Perm.inv_eq_iff_eq, hσ i hi]

lemma fixing_mono {n k m : ℕ} (hkm : k ≤ m) {σ : Equiv.Perm (Fin n)}
    (hσ : σ ∈ fixingOutside (firstK n k)) : σ ∈ fixingOutside (firstK n m) := by
  rw [mem_fixingOutside] at *
  intro i hi
  apply hσ
  rw [mem_firstK] at hi ⊢
  omega

/-- The unnormalised anti-symmetriser `Σ_{σ ∈ S_k} sgn σ P_σ`. -/
noncomputable def antiSum (d n k : ℕ) : Op d n :=
  ∑ σ ∈ fixingOutside (firstK n k), signC σ • permOp d n σ

lemma antiProj_eq {d n k : ℕ} (hk : k ≤ n) :
    antiProj d n k = ((k.factorial : ℂ)⁻¹) • antiSum d n k := by
  rw [antiProj, antiProjOn, card_firstK hk, antiSum]

lemma absorb_right {d n m : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ fixingOutside (firstK n m)) :
    antiSum d n m * permOp d n σ = signC σ • antiSum d n m := by
  rw [antiSum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_nbij' (fun τ => τ * σ) (fun ρ => ρ * σ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ; exact fixing_mul hτ hσ
  · intro ρ hρ; exact fixing_mul hρ (fixing_inv hσ)
  · intro τ _; simp
  · intro ρ _; simp
  · intro τ _
    rw [Matrix.smul_mul, permOp_mul, smul_smul, signC_mul, mul_comm (signC τ), ← mul_assoc,
      signC_mul_self, one_mul]

lemma absorb_left {d n m : ℕ} {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ fixingOutside (firstK n m)) :
    permOp d n σ * antiSum d n m = signC σ • antiSum d n m := by
  rw [antiSum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_nbij' (fun τ => σ * τ) (fun ρ => σ⁻¹ * ρ) ?_ ?_ ?_ ?_ ?_
  · intro τ hτ; exact fixing_mul hσ hτ
  · intro ρ hρ; exact fixing_mul (fixing_inv hσ) hρ
  · intro τ _; simp
  · intro ρ _; simp
  · intro τ _
    rw [Matrix.mul_smul, permOp_mul, smul_smul, signC_mul, ← mul_assoc, signC_mul_self, one_mul]

lemma antiSum_comm (d n k : ℕ) :
    antiSum d n (k + 1) * antiSum d n k = antiSum d n k * antiSum d n (k + 1) := by
  have h : antiSum d n k = ∑ σ ∈ fixingOutside (firstK n k), signC σ • permOp d n σ := rfl
  rw [h, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσ' := fixing_mono (Nat.le_succ k) hσ
  rw [Matrix.mul_smul, Matrix.smul_mul, absorb_right hσ', absorb_left hσ']

end AntiSymCheapAux

open AntiSymCheap AntiSymCheapAux in
theorem solution (d n k : ℕ) (hk : k + 1 ≤ n) :
    antiProj d n (k + 1) * antiProj d n k = antiProj d n k * antiProj d n (k + 1) := by
  rw [antiProj_eq hk, antiProj_eq (by omega : k ≤ n), Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, antiSum_comm, smul_comm]
