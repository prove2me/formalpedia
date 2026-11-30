-- Prove2me | Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:21.974225+00:00
-- url     : https://prove2.me/theorems/815da89e-a612-420c-938b-bc4a5f8947ea
-- title:
--   Form Mul Transpose Mul Form Inv Mem
-- statement:
--   Definitions and structural lemmas for Form Mul Transpose Mul Form Inv Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormMulTransposeMulFormInvMem.lean

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Theorems.hex_66.hex_f8.Thm_GlobalTheory_exists_int_matrix_transpose_mul_eq_smul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.ZarhinFam
def quat (d : ℕ) : Matrix (Fin 4) (Fin 4) ℤ :=
  Classical.choose (GlobalTheory.exists_int_matrix_transpose_mul_eq_smul_one (d - 1))
def form (d : ℕ) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ :=
  fromBlocks 1 (quat d)ᵀ (quat d) ((d : ℤ) • 1)
def formInv (d : ℕ) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ :=
  fromBlocks ((d : ℤ) • 1) (-(quat d)ᵀ) (-(quat d)) 1
def ord (d : ℕ) : Subring (Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ) where
  carrier := {N | ∀ i j, (d : ℤ) ∣ N (Sum.inr i) (Sum.inl j)}
  mul_mem' {N N'} hN hN' i j := by
    simp only [Set.mem_setOf_eq] at hN hN'
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    exact dvd_add (Finset.dvd_sum fun k _ => (hN i k).mul_right _)
      (Finset.dvd_sum fun k _ => (hN' k j).mul_left _)
  one_mem' i j := by simp
  add_mem' {N N'} hN hN' i j := by
    simp only [Set.mem_setOf_eq] at hN hN'
    exact dvd_add (hN i j) (hN' i j)
  zero_mem' i j := by simp
  neg_mem' {N} hN i j := by
    simp only [Set.mem_setOf_eq] at hN
    simpa using hN i j
theorem form_mul_transpose_mul_formInv_mem {d : ℕ} {N : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ}
    (hN : N ∈ ord d) : form d * Nᵀ * formInv d ∈ ord d := by
  intro i j
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have key : ∀ i j, ((N (Sum.inr i) (Sum.inl j) : ℤ) : ZMod d) = 0 := fun i j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hN i j)
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, form, formInv, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, transpose_apply, Int.cast_add, Int.cast_sum, Int.cast_mul,
    Matrix.smul_apply, Matrix.neg_apply, Int.cast_neg, smul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    mul_zero, key, Finset.sum_const_zero, add_zero, zero_add, mul_neg, neg_mul]
  simp
def barM (d : ℕ) (N : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ :=
  form d * Nᵀ * formInv d
def bar (d : ℕ) (N : ord d) : ord d := ⟨barM d N, form_mul_transpose_mul_formInv_mem N.2⟩
@[simp] theorem bar_coe (d : ℕ) (N : ord d) :
    ((bar d N : ord d) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ) =
      form d * (N : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℤ)ᵀ * formInv d :=
  rfl
def idem (d : ℕ) : ord d :=
  ⟨single (Sum.inl 0) (Sum.inl 0) 1, fun i j => by simp [single]⟩
end GlobalTheory.ZarhinFam


