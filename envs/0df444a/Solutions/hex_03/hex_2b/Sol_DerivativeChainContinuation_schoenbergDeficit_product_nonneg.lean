-- Prove2me | solution 1 for DerivativeChainContinuation.schoenbergDeficit_product_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-10-26T18:30:55.403992+00:00
-- url     : https://prove2.me/submissions/9242606e-5844-4410-bd63-ad40b280d178

import Mathlib
import Definitions.hex_03.hex_91.Def_DerivativeChainContinuation_CompressionGeometry
import Definitions.hex_8d.hex_71.Def_DerivativeChainContinuation_Covariance
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
import Definitions.hex_e1.hex_5d.Def_DerivativeChainContinuation_RowCovariance
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
import Theorems.hex_56.hex_5f.Thm_DerivativeChainContinuation_diagonal_projection_charpoly
import Theorems.hex_c4.hex_c6.Thm_DerivativeChainContinuation_exists_unitary_triangular
import Theorems.hex_9a.hex_6b.Thm_DerivativeChainContinuation_frobeniusSq_unitary_conjugate
import Theorems.hex_c2.hex_07.Thm_DerivativeChainContinuation_rootCompression_energy
open DerivativeChainPrivate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Polynomial Matrix
open scoped BigOperators
set_option maxHeartbeats 1000000


set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial



theorem monicDerivative_monic (p : Polynomial ℂ) (hp : p.Monic)
    (hn : p.natDegree ≠ 0) : (monicDerivative p).Monic := by
  apply monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [leadingCoeff_derivative, hp.leadingCoeff, one_mul]
  exact inv_mul_cancel₀ (by exact_mod_cast hn)

theorem monicDerivative_natDegree (p : Polynomial ℂ) (hn : p.natDegree ≠ 0) :
    (monicDerivative p).natDegree = p.natDegree - 1 := by
  rw [monicDerivative, natDegree_C_mul (inv_ne_zero (by exact_mod_cast hn)),
    natDegree_derivative]






end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open scoped BigOperators
open Matrix









theorem centeringProjection_idempotent {n : ℕ} (hn : n ≠ 0) :
    centeringProjection n * centeringProjection n = centeringProjection n := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  unfold centeringProjection
  simp only [sub_mul, mul_sub, one_mul, mul_one]
  have he : (Matrix.of (fun _ _ : Fin n => (n : ℂ)⁻¹)) * (Matrix.of (fun _ _ : Fin n => (n : ℂ)⁻¹)) =
      (Matrix.of (fun _ _ : Fin n => (n : ℂ)⁻¹)) := by
    ext i j
    simp [Matrix.mul_apply, hnC]
  rw [he]
  abel







end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Matrix Polynomial
open scoped BigOperators



theorem rootCompression_charpoly {n : ℕ} (hn : n ≠ 0) (a : Fin n → ℂ) :
    (rootCompression a).charpoly =
      C (n : ℂ)⁻¹ * X * derivative (∏ i, (X-C (a i))) := by
  rw [rootCompression, charpoly_mul_comm, ← Matrix.mul_assoc,
    centeringProjection_idempotent hn, charpoly_mul_comm,
    diagonal_projection_charpoly hn]

end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Matrix Polynomial
open scoped BigOperators

theorem roots_fin_product {n : ℕ} (a : Fin n → ℂ) :
    (∏ i, (X-C (a i))).roots = Finset.univ.val.map a := by
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map a)

theorem charpoly_unitary_conjugate {n : ℕ} (M U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ unitaryGroup (Fin n) ℂ) :
    (U.conjTranspose*M*U).charpoly = M.charpoly := by
  have hUU : U*U.conjTranspose = 1 := mem_unitaryGroup_iff.mp hU
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, hUU, one_mul]

theorem diagonal_energy_le_frobeniusSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (∑ i, Complex.normSq (M i i)) ≤ frobeniusSq M := by
  apply Finset.sum_le_sum
  intro i _
  exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (M i j)) (Finset.mem_univ i)

theorem spectral_energy_le_frobeniusSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (M.charpoly.roots.map Complex.normSq).sum ≤ frobeniusSq M := by
  obtain ⟨U, hU, ht⟩ := exists_unitary_triangular n M
  let T := U.conjTranspose*M*U
  have hch : T.charpoly = M.charpoly := charpoly_unitary_conjugate M U hU
  rw [← hch, charpoly_of_isUpperTriangular T ht, roots_fin_product,
    Multiset.map_map]
  have he : (Finset.univ.val.map (Complex.normSq ∘ fun i => T i i)).sum =
      ∑ i, Complex.normSq (T i i) := by rfl
  rw [he]
  exact (diagonal_energy_le_frobeniusSq T).trans_eq (frobeniusSq_unitary_conjugate M U hU)

end DerivativeChainContinuation


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace DerivativeChainContinuation
open Matrix Polynomial
open scoped BigOperators

theorem product_rootVariance {n : ℕ} (a : Fin n → ℂ) :
    rootVariance (∏ i, (X-C (a i))) = secondMoment a := by
  simp only [rootVariance, roots_fin_product, natDegree_finsetProd_X_sub_C_eq_card,
    Finset.card_univ, Fintype.card_fin, Multiset.map_map, secondMoment]
  rfl

theorem compression_charpoly_roots {n : ℕ} (hn : n ≠ 0) (a : Fin n → ℂ) :
    (rootCompression a).charpoly.roots =
      {0} + (monicDerivative (∏ i, (X-C (a i)))).roots := by
  have hd : (∏ i, (X-C (a i))).natDegree = n := by simp
  have hm : (∏ i, (X-C (a i))).Monic := monic_prod_X_sub_C a _
  have hq : (monicDerivative (∏ i, (X-C (a i)))).Monic :=
    monicDerivative_monic _ hm (by rwa [hd])
  have he : (rootCompression a).charpoly = X*monicDerivative (∏ i, (X-C (a i))) := by
    rw [rootCompression_charpoly hn, monicDerivative, hd]
    ring
  rw [he, roots_mul (mul_ne_zero X_ne_zero hq.ne_zero), roots_X]







end DerivativeChainContinuation

open DerivativeChainContinuation in
theorem solution {n : ℕ} (hn : 2 ≤ n)
    (a : Fin n → ℂ) (hc : ∑ i, a i = 0) :
    0 ≤ schoenbergDeficit (∏ i, (X-C (a i))) := by
  let p := ∏ i, (X-C (a i))
  have hd : p.natDegree = n := by simp [p]
  have hn0 : n ≠ 0 := by omega
  have hq : (monicDerivative p).natDegree = n-1 := by
    rw [monicDerivative_natDegree _ (by omega), hd]
  have hnR : ((n-1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n-1 ≠ 0 by omega)
  have hs := spectral_energy_le_frobeniusSq (rootCompression a)
  rw [compression_charpoly_roots hn0, Multiset.map_add, Multiset.sum_add,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.normSq_zero, zero_add,
    rootCompression_energy hn0 a hc, ← product_rootVariance] at hs
  have hm : ((n-1 : ℕ) : ℝ)*rootVariance (monicDerivative p) =
      ((monicDerivative p).roots.map Complex.normSq).sum := by
    rw [rootVariance, hq]
    field_simp
  rw [schoenbergDeficit, hd, hm]
  have hcast : ((n-2 : ℕ) : ℝ) = (n : ℝ)-2 := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [hcast]
  exact sub_nonneg.mpr hs
