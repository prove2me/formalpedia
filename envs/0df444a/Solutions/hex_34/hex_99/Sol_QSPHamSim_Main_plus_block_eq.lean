-- Prove2me | solution 1 for QSPHamSim.Main.plus_block_eq
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-29T12:14:49.319454+00:00
-- url     : https://prove2.me/submissions/719c597d-7759-483d-9e7e-9052b3263cfb

import Definitions.hex_b0.hex_5f.Def_QSPHamSim_Main_Setting
import Theorems.hex_82.hex_3b.Thm_QSPHamSim_Main_pauli_decomposition

open QSPHamSim.Main Matrix Complex
open scoped Kronecker ComplexConjugate

noncomputable section

private theorem projectors_sum (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ l, proj n u l = 1 := by
  have hu : u.1 * star u.1 = 1 := u.2.2
  ext i j
  simpa [Matrix.sum_apply, Matrix.mul_apply, proj, Matrix.vecMulVec_apply, Matrix.star_apply] using
    congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hu

private theorem projectors_mul (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) (l k : Fin n) :
    proj n u l * proj n u k = if l = k then proj n u l else 0 := by
  classical
  have hu := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M l k) u.2.1
  ext i j
  have hsum : (∑ a, conj (u.1 a l) * u.1 a k) = if l = k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hu
  calc
    (proj n u l * proj n u k) i j =
        u.1 i l * (∑ a, conj (u.1 a l) * u.1 a k) * conj (u.1 j k) := by
      simp only [Matrix.mul_apply, proj, Matrix.vecMulVec_apply, starRingEnd_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ = (if l = k then proj n u l else 0) i j := by
      rw [hsum]
      split_ifs with h <;> simp [h, proj, Matrix.vecMulVec_apply]

private def spectral (n : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    (Fin n → QubitMatrix) →* Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℂ where
  toFun A := ∑ l, A l ⊗ₖ proj n u l
  map_one' := by
    change (∑ l, (1 : QubitMatrix) ⊗ₖ proj n u l) = 1
    rw [← Matrix.one_kronecker_one (α := ℂ) (m := Fin 2) (n := Fin n), ← projectors_sum n u]
    ext i j
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  map_mul' A B := by
    classical
    change (∑ l, (A l * B l) ⊗ₖ proj n u l) =
      (∑ l, A l ⊗ₖ proj n u l) * (∑ k, B k ⊗ₖ proj n u k)
    simp_rw [Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul, projectors_mul]
    congr 1
    ext l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

private theorem spectral_sequence (n N : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (θs : Fin n → ℝ) (φ : Fin N → ℝ) :
    Vop n N u θs φ = spectral n u (fun l => qspSeq N φ (θs l)) := by
  let L := (List.ofFn (fun k : Fin N => fun l : Fin n => R (φ k) (θs l))).reverse
  have h (l : Fin n) : L.prod l = qspSeq N φ (θs l) := by
    change (Pi.evalMonoidHom (fun _ : Fin n => QubitMatrix) l) L.prod = _
    rw [map_list_prod]
    simp [L, qspSeq, List.map_reverse, List.map_ofFn, Function.comp_def]
  rw [← funext h, map_list_prod]
  simp [L, Vop, List.map_reverse, List.map_ofFn, Function.comp_def, Uop, spectral]

private theorem plus_expectation (N : ℕ) (φ : Fin N → ℝ) (θ : ℝ) :
    let M := qspSeq N φ θ
    (∑ a : Fin 2, ∑ b : Fin 2, star (ketPlus a) * M a b * ketPlus b) =
      (compA M : ℂ) + (compC M : ℂ) * I := by
  dsimp only
  have hM := QSPHamSim.Main.pauli_decomposition N φ θ
  dsimp only at hM
  generalize qspSeq N φ θ = M at hM ⊢
  nth_rw 1 [hM]
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp [Fin.sum_univ_two, ketPlus, sigmaX, sigmaY, sigmaZ, Matrix.one_apply]
  field_simp
  linear_combination ((compA M : ℂ) + (compC M : ℂ) * I) * (-hsq)

theorem solution (n N : ℕ) (u : Matrix.unitaryGroup (Fin n) ℂ)
    (θs : Fin n → ℝ) (φ : Fin N → ℝ) :
    plusBlock n (Vop n N u θs φ) =
      ∑ l : Fin n,
        (((compA (qspSeq N φ (θs l)) : ℂ) +
          (compC (qspSeq N φ (θs l)) : ℂ) * Complex.I) • proj n u l) := by
  rw [spectral_sequence]
  ext i j
  simp only [plusBlock, spectral, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.sum_apply,
    Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← plus_expectation N φ (θs l)]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))
