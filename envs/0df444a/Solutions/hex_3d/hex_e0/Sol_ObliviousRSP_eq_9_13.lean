-- Prove2me | solution 1 for ObliviousRSP.eq_9_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:50:55.65809+00:00
-- url     : https://prove2.me/submissions/84243441-fcb0-406e-991d-b1054730b0ba

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Definitions.hex_41.hex_c9.Def_ObliviousRSP_IsPOVM
import Definitions.hex_98.hex_bb.Def_ObliviousRSP_bobState
import Definitions.hex_94.hex_02.Def_ObliviousRSP_IsObliviousRSP
import Definitions.hex_d5.hex_7f.Def_ObliviousRSP_povmElement
import Definitions.hex_c7.hex_ad.Def_ObliviousRSP_modifiedBobState

open scoped Kronecker Matrix

namespace ObliviousRSP.Eq913Aux

theorem povmElement_apply {ι σ M : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
    {K : M → Type} [∀ m, Fintype (K m)] [∀ m, DecidableEq (K m)]
    (V : (m : M) → Matrix (ι × K m) σ ℂ) (p : M → ℝ) (b : (m : M) → Matrix (K m) (K m) ℂ)
    (m : M) (i j : ι) (s t : σ) :
    povmElement V p b m (i, s) (j, t) =
      (Fintype.card σ : ℂ) *
        ((p m : ℂ) • ((V m)ᴴ * (Matrix.single j i (1 : ℂ) ⊗ₖ b m) * V m)) t s := by
  simp only [povmElement, maxEnt, Matrix.smul_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.one_apply,
    Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
    Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply, smul_eq_mul]
  simp only [ite_and, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have : Nonempty ι := ⟨i⟩
  have hc : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  field_simp

theorem modifiedBobState_apply {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]
    (Mm : Matrix (ι × σ) (ι × σ) ℂ) (φ : Matrix ι ι ℂ) (u v : σ) :
    modifiedBobState Mm φ u v =
      (Fintype.card σ : ℂ)⁻¹ * ∑ i, ∑ j, φ i j * Mm (j, v) (i, u) := by
  simp only [modifiedBobState, WildeQIT.partialTraceLeft, maxEnt, Matrix.of_apply,
    Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.symm_symm, Equiv.prodAssoc_apply]
  simp only [ite_and, ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end ObliviousRSP.Eq913Aux

open ObliviousRSP in
theorem solution {ι σ M : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
    {K : M → Type} [∀ m, Fintype (K m)] [∀ m, DecidableEq (K m)]
    {S : Set (ι → ℂ)} {E : (ι → ℂ) → M → Matrix σ σ ℂ} {V : (m : M) → Matrix (ι × K m) σ ℂ}
    {p : M → ℝ} {b : (m : M) → Matrix (K m) (K m) ℂ}
    (h : IsObliviousRSP S E V p b) {ψ : ι → ℂ} (hψ : ψ ∈ S) (m : M) :
    modifiedBobState (povmElement V p b m) (pureState ψ) = bobState (E ψ m) := by
  have key : modifiedBobState (povmElement V p b m) (pureState ψ) =
      (V m)ᴴ * ((p m : ℂ) • (pureState ψ ⊗ₖ b m)) * V m := by
    ext u v
    have : Nonempty σ := ⟨u⟩
    have hc : (Fintype.card σ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Eq913Aux.modifiedBobState_apply]
    simp only [Eq913Aux.povmElement_apply]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply, Matrix.single_apply, Matrix.mul_smul,
      Fintype.sum_prod_type, smul_eq_mul]
    simp only [ite_and, ite_mul, zero_mul, one_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun i1 _ =>
      Finset.sum_congr rfl fun k _ => ?_
    field_simp
  rw [key, ← h.faithful_oblivious ψ hψ m]
  simp only [← Matrix.mul_assoc, h.isometry, Matrix.one_mul]
  simp only [Matrix.mul_assoc, h.isometry, Matrix.mul_one]
