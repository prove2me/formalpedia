-- Prove2me | solution 1 for KKP.positive_compression_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:01:17.083149+00:00
-- url     : https://prove2.me/submissions/12f42c09-3bb7-4df2-957f-acf1c337850d

module
public import Definitions.hex_b8.hex_d1.Def_KKPSpectral_BN_Spectral_Variational
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Theorems.hex_5a.hex_20.Thm_KKPSpectral_BN_F_nonneg
public import Theorems.hex_11.hex_b0.Thm_KKPSpectral_BN_inner_self
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
public import Theorems.hex_d7.hex_0c.Thm_KKPSpectral_BN_variational_lemma
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace KKP
theorem _root_.solution (A : Matrix n n ℝ) (hA : A.IsHermitian)
    (Q : Matrix n (Fin 2) ℝ) (hQ : Qᵀ * Q = 1)
    (hC : (Qᵀ * A * Q).PosSemidef) :
    BN.inner (Qᵀ * A * Q) (Qᵀ * A * Q) ≤ BN.F hA := by
  let C := Qᵀ * A * Q
  let X := Q * C * Qᵀ
  have hX : X.PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same Q
  have hr : X.rank ≤ 2 := by
    exact (rank_mul_le_left _ _).trans
      ((rank_mul_le_left _ _).trans (by simpa using Q.rank_le_card_width))
  have hCt : Cᵀ = C := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have hAt : Aᵀ = A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hAX : BN.inner A X = BN.inner C C := by
    simp only [BN.inner, X, hAt, hCt]
    calc
      (A * (Q * C * Qᵀ)).trace = (Qᵀ * A * (Q * C)).trace := by
        rw [Matrix.mul_assoc Q C Qᵀ, ← Matrix.mul_assoc A Q (C * Qᵀ),
          trace_mul_cycle' (A * Q) C Qᵀ]
        simp only [Matrix.mul_assoc]
      _ = (C * C).trace := by simp only [C, Matrix.mul_assoc]
  have hXt : Xᵀ = X := by
    simp only [X, transpose_mul, transpose_transpose, hCt, Matrix.mul_assoc]
  have hXX : BN.inner X X = BN.inner C C := by
    simp only [BN.inner, hXt, hCt, X]
    calc
      ((Q * C * Qᵀ) * (Q * C * Qᵀ)).trace =
          (Q * C * (Qᵀ * Q) * C * Qᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = (Q * (C * C) * Qᵀ).trace := by rw [hQ]; simp only [mul_one, Matrix.mul_assoc]
      _ = (Qᵀ * Q * (C * C)).trace := trace_mul_cycle _ _ _
      _ = (C * C).trace := by rw [hQ, one_mul]
  have hn : 0 ≤ BN.inner C C := by
    rw [BN.inner_self]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hv := BN.variational_lemma hA hX hr
  rw [hAX, hXX] at hv
  have hs : (BN.inner C C) ^ 2 ≤ BN.F hA * BN.inner C C := by
    have hp := mul_nonneg (BN.F_nonneg hA) hn
    rw [← Real.sqrt_mul (BN.F_nonneg hA)] at hv
    exact (Real.le_sqrt hn hp).mp hv
  by_cases hz : BN.inner C C = 0
  · rw [hz]; exact BN.F_nonneg hA
  · have hp : 0 < BN.inner C C := lt_of_le_of_ne hn (Ne.symm hz)
    exact (mul_le_mul_iff_of_pos_right hp).mp (by simpa [pow_two] using hs)
end KKP
