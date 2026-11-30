-- Prove2me | solution 1 for CliffordCert.Optimal.Tools.channel_whitened_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:45:19.369624+00:00
-- url     : https://prove2.me/submissions/156f549d-ba2b-470d-8242-2ca25f3a9037

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open CliffordCert.Optimal
namespace T1KS
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
def blk (A : Mat I) (a : Fin 2) : Mat I := if a = 0 then A else 1
def wmat (A : Mat I) : Matrix (Fin 2 × I) I ℂ := fun p j => blk A p.1 p.2 j
lemma wblock (A : Mat I) (a c : Fin 2) :
    (Matrix.of fun i i' => (wmat A * (wmat A)ᴴ) (a, i) (c, i')) = blk A a * (blk A c)ᴴ := by
  ext i i'
  simp [wmat, Matrix.mul_apply, Matrix.conjTranspose_apply]
def emb : J ⊕ J → Fin 2 × J := Sum.elim (fun j => (0, j)) (fun j => (1, j))
lemma ks_block (Φ : Mat I →ₗ[ℂ] Mat J)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (A : Mat I) (hA : A.IsHermitian) :
    (Matrix.fromBlocks (Φ (A * A)) (Φ A) (Φ A) (Φ 1)).PosSemidef := by
  have hM : (wmat A * (wmat A)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  have hN := (hΦ.1 2 _ hM).submatrix (emb (J := J))
  convert hN using 1
  have hAA : A * Aᴴ = A * A := by rw [hA.eq]
  ext (j | j) (k | k) <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply, emb, Sum.elim_inl, Sum.elim_inr,
      QAlgorithms.idTensorSuperop] <;>
    simp only [Matrix.of_apply] <;>
    rw [wblock] <;> simp [blk, hAA, hA.eq]
end T1KS
open T1KS in
theorem solution {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (Φ : Mat I →ₗ[ℂ] Mat J)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (b : Mat J) (hb : b.PosDef)
    (hbF : b * b * b * b * Φ 1 = 1) (A : Mat I) (hA : A.IsHermitian) :
    (Matrix.trace (b * Φ A * b * (b * Φ A * b))).re ≤ (Matrix.trace (A * A)).re := by
  set Y := Φ A with hYdef
  set F := Φ 1 with hFdef
  set Q := Φ (A * A) with hQdef
  set G := b * b * b * b with hGdef
  have hN := ks_block Φ hΦ A hA
  have hYh : Yᴴ = Y := by
    have h := hN.1
    unfold Matrix.IsHermitian at h
    rw [Matrix.fromBlocks_conjTranspose] at h
    exact (Matrix.fromBlocks_inj.mp h).2.1
  have hbh : bᴴ = b := hb.1
  have hGh : Gᴴ = G := by
    simp only [hGdef, Matrix.conjTranspose_mul, hbh, Matrix.mul_assoc]
  have hS : (Q - Y * G * Y).PosSemidef := by
    have := hN.mul_mul_conjTranspose_same (Matrix.fromCols (1 : Mat J) (-(Y * G)))
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,
      Matrix.fromCols_mul_fromRows] at this
    have e2 : (1 : Mat J) * Y + -(Y * G) * F = 0 := by
      rw [Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc, hbF, Matrix.mul_one, add_neg_cancel]
    rw [e2, Matrix.zero_mul, add_zero, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_mul, Matrix.neg_mul, Matrix.mul_assoc Y G Y, ← sub_eq_add_neg] at this
    simpa [Matrix.mul_assoc] using this
  have h1 : (Matrix.trace (Y * G * Y)).re ≤ (Matrix.trace (A * A)).re := by
    have ht := hS.trace_nonneg
    rw [Matrix.trace_sub] at ht
    have hTP : Matrix.trace Q = Matrix.trace (A * A) := hΦ.2 _
    rw [hTP] at ht
    have := (Complex.nonneg_iff.mp ht).1
    simp only [Complex.sub_re, Complex.zero_re] at this
    linarith
  set R := b * b with hRdef
  have hRh : Rᴴ = R := by simp [hRdef, Matrix.conjTranspose_mul, hbh]
  set C := R * Y - Y * R with hCdef
  have hC := (Matrix.posSemidef_conjTranspose_mul_self C).trace_nonneg
  have hCt : Matrix.trace (Cᴴ * C) =
      2 * Matrix.trace (Y * G * Y) - 2 * Matrix.trace (b * Y * b * (b * Y * b)) := by
    have hCh : Cᴴ = Y * R - R * Y := by
      simp [hCdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hRh, hYh]
    rw [hCh, hCdef]
    have t1 : Matrix.trace (Y * R * (R * Y)) = Matrix.trace (Y * G * Y) := by
      simp only [hRdef, hGdef, Matrix.mul_assoc]
    have t2 : Matrix.trace (R * Y * (Y * R)) = Matrix.trace (Y * G * Y) := by
      rw [Matrix.trace_mul_comm (R * Y), t1]
    have t3 : Matrix.trace (Y * R * (Y * R)) = Matrix.trace (b * Y * b * (b * Y * b)) := by
      have : b * Y * b * (b * Y * b) = b * (Y * b * b * Y * b) := by simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm b, hRdef]; simp only [Matrix.mul_assoc]
    have t4 : Matrix.trace (R * Y * (R * Y)) = Matrix.trace (b * Y * b * (b * Y * b)) := by
      have : R * Y * (R * Y) = R * (Y * R * Y) := by simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm R, ← t3]; simp only [Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, t1, t2, t3, t4]
    ring
  rw [hCt] at hC
  have := (Complex.nonneg_iff.mp hC).1
  simp only [Complex.sub_re, Complex.zero_re, Complex.mul_re] at this
  norm_num at this
  linarith
