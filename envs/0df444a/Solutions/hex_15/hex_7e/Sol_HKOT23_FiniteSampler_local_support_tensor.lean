-- Prove2me | solution 1 for HKOT23.FiniteSampler.local_support_tensor
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:29:27.036059+00:00
-- url     : https://prove2.me/submissions/36abe659-034d-4d01-a62d-675ad3de8552

import Mathlib
import Definitions.hex_04.hex_c8.Def_ConstGapCircuits_quantumGroups
import Theorems.hex_14.hex_f2.Thm_HKOT23_FiniteSampler_complement_matrix_commutant

set_option autoImplicit false
set_option linter.all false

open Matrix ConstGapCircuits HKOT23.FiniteSampler
open scoped Kronecker

private def partitionQubits {n : ℕ} (S : Finset (Fin n)) :
    ConstGapCircuits.Qubits n ≃ (S → Fin 2) × ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2) where
  toFun x := (x ∘ Subtype.val,x ∘ Subtype.val)
  invFun x i := if h : i ∈ S then x.1 ⟨i,h⟩ else x.2 ⟨i,Finset.mem_compl.mpr h⟩
  left_inv x := by
    funext i
    by_cases h : i ∈ S <;> simp only [dif_pos,dif_neg,h,Function.comp_apply,not_false_eq_true]
  right_inv x := by
    apply Prod.ext
    · funext i
      simp only [Function.comp_apply,dif_pos i.property]
    · funext i
      have h := Finset.mem_compl.mp i.property
      simp only [Function.comp_apply,dif_neg h]

private theorem tensor_on_complement {n : ℕ} (S : Finset (Fin n))
    (F : Matrix ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2) ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2) ℂ) :
    let E := partitionQubits S
    supportedMatrix Sᶜ (Matrix.reindex E.symm E.symm ((1 : Matrix (S → Fin 2) (S → Fin 2) ℂ) ⊗ₖ F)) := by
  classical
  intro E
  refine ⟨F,?_⟩
  intro x y
  have H : (fun i : S => x i.1) = (fun i : S => y i.1) ↔
      ∀ i, i ∉ Sᶜ → x i = y i := by
    constructor
    · intro he i hi
      have H : i ∈ S := by simpa using hi
      exact congrFun he ⟨i,H⟩
    · intro H
      funext i
      exact H _ (by simpa using i.property)
  change (1 : Matrix (S → Fin 2) (S → Fin 2) ℂ) (fun i => x i.1) (fun i => y i.1) *
      F (fun i => x i.1) (fun i => y i.1) = _
  rw [Matrix.one_apply]
  by_cases h : ∀ i, i ∉ Sᶜ → x i = y i
  · rw [if_pos (H.mpr h),if_pos h,one_mul]
    rfl
  · rw [if_neg (mt H.mp h),if_neg h,zero_mul]

theorem solution (n : ℕ) (S : Finset (Fin n)) :
    ∃ E : ConstGapCircuits.Qubits n ≃ (S → Fin 2) × ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2),
      (∀ x, (E x).1 = (fun i => x i.1) ∧ (E x).2 = (fun i => x i.1)) ∧
      ∀ U : ConstGapCircuits.SU n, U ∈ ConstGapCircuits.localUnitary S →
        ∃ A : Matrix.unitaryGroup (S → Fin 2) ℂ,
          Matrix.reindex E E U.val = A.val ⊗ₖ (1 : Matrix ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2) ((↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2) ℂ) := by
  classical
  let E := partitionQubits S
  refine ⟨E,fun _ => ⟨rfl,rfl⟩,?_⟩
  intro U hU
  let I := S → Fin 2
  let J := (↑(Sᶜ : Finset (Fin n)) : Set (Fin n)) → Fin 2
  let U' := Matrix.reindex E E U.val
  let T := Matrix.reindexRingEquiv ℂ E
  have hComm (F : Matrix J J ℂ) :
      U' * ((1 : Matrix I I ℂ) ⊗ₖ F) = ((1 : Matrix I I ℂ) ⊗ₖ F)*U' := by
    let B := (1 : Matrix I I ℂ) ⊗ₖ F
    have H := hU (Matrix.reindex E.symm E.symm B) (tensor_on_complement S F)
    have hB : T (Matrix.reindex E.symm E.symm B) = B := by
      ext i j
      simp [T,Matrix.reindex_apply,Matrix.submatrix_apply]
    have H' := congrArg T H
    change T U.val * B = B * T U.val
    simpa only [map_mul,hB] using H'
  let j₀ : J := fun _ => 0
  have H := complement_matrix_commutant j₀ U' hComm
  let A : Matrix I I ℂ := Matrix.of (fun i j => U' (i,j₀) (j,j₀))
  have HU : U.val * U.valᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp ((Matrix.mem_specialUnitaryGroup_iff.mp U.property).1)
  have hT : T (U.valᴴ) = (T U.val)ᴴ := by ext i j; rfl
  have hU' : U' * U'ᴴ = 1 := by
    change T U.val * (T U.val)ᴴ = _
    rw [← hT,← map_mul,HU,map_one]
  rw [H,Matrix.conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,mul_one] at hU'
  have hA : A ∈ Matrix.unitaryGroup I ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    change A*Aᴴ=1
    ext i j
    have F := congrArg (fun M : Matrix (I × J) (I × J) ℂ => M (i,j₀) (j,j₀)) hU'
    simpa [A,Matrix.kronecker,Matrix.kroneckerMap_apply,Matrix.one_apply] using F
  exact ⟨⟨A,hA⟩,H⟩
