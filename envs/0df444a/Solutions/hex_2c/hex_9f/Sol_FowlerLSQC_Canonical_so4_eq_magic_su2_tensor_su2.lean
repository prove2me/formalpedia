-- Prove2me | solution 1 for FowlerLSQC.Canonical.so4_eq_magic_su2_tensor_su2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-07T16:55:04.590875+00:00
-- url     : https://prove2.me/submissions/5a013554-9862-4df7-8c19-82fc01722091

import Mathlib
import Definitions.hex_3a.hex_9f.Def_FowlerLSQC_Canonical_magicQ

open scoped Kronecker Matrix
open FowlerLSQC.Canonical

private lemma sq_sqrt_two_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt_two_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma magicQ_mul_conjTranspose : magicQ * magicQᴴ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq] <;>
    ring

private lemma magicQ_conjTranspose_mul : magicQᴴ * magicQ = 1 := by
  have h2 := sq_sqrt_two_complex
  have hne := sqrt_two_ne_zero_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [magicQ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] <;>
    field_simp [hne] <;>
    ring_nf <;>
    simp [h2, Complex.I_sq]

private def boolProdEquivFin4 : Bool × Bool ≃ Fin 4 where
  toFun
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  invFun
    | ⟨0, _⟩ => (false, false)
    | ⟨1, _⟩ => (false, true)
    | ⟨2, _⟩ => (true, false)
    | ⟨3, _⟩ => (true, true)
  left_inv := by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private lemma det_magicQ_conj (A : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (magicQᴴ * A * magicQ).det = A.det := by
  let Q' : Matrix (Fin 4) (Fin 4) ℂ := magicQ.submatrix boolProdEquivFin4.symm id
  let A' : Matrix (Fin 4) (Fin 4) ℂ := A.reindex boolProdEquivFin4 boolProdEquivFin4
  have hmul : magicQᴴ * A * magicQ = Q'ᴴ * A' * Q' := by
    ext i j
    simp only [Q', A', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      Matrix.reindex_apply, id_eq]
    rw [← Equiv.sum_comp boolProdEquivFin4.symm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Equiv.sum_comp boolProdEquivFin4.symm]
  have hQ' : Q'ᴴ * Q' = 1 := by
    ext i j
    have h := congrFun (congrFun magicQ_conjTranspose_mul i) j
    simp only [Q', Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq] at h ⊢
    rw [← Equiv.sum_comp boolProdEquivFin4.symm] at h
    exact h
  rw [hmul, Matrix.det_mul, Matrix.det_mul, mul_comm (Q'ᴴ.det * A'.det), ← mul_assoc,
    mul_comm Q'.det, ← Matrix.det_mul, hQ', Matrix.det_one, one_mul]
  exact Matrix.det_reindex_self boolProdEquivFin4 A

private def quatBasis (i : Fin 4) : Quaternion ℝ :=
  match i with
  | ⟨0, _⟩ => ⟨1, 0, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 1, 0, 0⟩
  | ⟨2, _⟩ => ⟨0, 0, 1, 0⟩
  | ⟨3, _⟩ => ⟨0, 0, 0, 1⟩

private def quatCoord (q : Quaternion ℝ) (i : Fin 4) : ℝ :=
  match i with
  | ⟨0, _⟩ => q.re
  | ⟨1, _⟩ => q.imI
  | ⟨2, _⟩ => q.imJ
  | ⟨3, _⟩ => q.imK

private def vecToQuat (v : Fin 4 → ℝ) : Quaternion ℝ :=
  ⟨v 0, v 1, v 2, v 3⟩

private lemma vecToQuat_quatCoord (q : Quaternion ℝ) :
    vecToQuat (quatCoord q) = q := by
  cases q; rfl

private lemma quatCoord_vecToQuat (v : Fin 4 → ℝ) :
    quatCoord (vecToQuat v) = v := by
  ext i; fin_cases i <;> rfl

private lemma qa_mul_re (p q : Quaternion ℝ) :
    (p * q).re = p.re * q.re - p.imI * q.imI - p.imJ * q.imJ - p.imK * q.imK := by
  simp

private lemma qa_mul_imI (p q : Quaternion ℝ) :
    (p * q).imI = p.re * q.imI + p.imI * q.re + p.imJ * q.imK - p.imK * q.imJ := by
  simp

private lemma qa_mul_imJ (p q : Quaternion ℝ) :
    (p * q).imJ = p.re * q.imJ - p.imI * q.imK + p.imJ * q.re + p.imK * q.imI := by
  simp

private lemma qa_mul_imK (p q : Quaternion ℝ) :
    (p * q).imK = p.re * q.imK + p.imI * q.imJ - p.imJ * q.imI + p.imK * q.re := by
  simp

private lemma qa_star_eq (q : Quaternion ℝ) :
    star q = (⟨q.re, -q.imI, -q.imJ, -q.imK⟩ : Quaternion ℝ) := by
  ext <;> simp

private lemma qa_one_eq : (1 : Quaternion ℝ) = ⟨1, 0, 0, 0⟩ := rfl

private lemma qa_smul_eq (c : ℝ) (q : Quaternion ℝ) :
    c • q = (⟨c * q.re, c * q.imI, c * q.imJ, c * q.imK⟩ : Quaternion ℝ) := by
  ext <;> simp

private lemma quat_eq_sum_basis (q : Quaternion ℝ) :
    q = ∑ i : Fin 4, quatCoord q i • quatBasis i := by
  rw [Fin.sum_univ_four]
  rw [qa_smul_eq, qa_smul_eq, qa_smul_eq, qa_smul_eq]
  ext
  · change q.re = q.re * 1 + q.imI * 0 + q.imJ * 0 + q.imK * 0; ring
  · change q.imI = q.re * 0 + q.imI * 1 + q.imJ * 0 + q.imK * 0; ring
  · change q.imJ = q.re * 0 + q.imI * 0 + q.imJ * 1 + q.imK * 0; ring
  · change q.imK = q.re * 0 + q.imI * 0 + q.imJ * 0 + q.imK * 1; ring

private def quatToMat (q : Quaternion ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => (q.re : ℂ) - (q.imI : ℂ) * Complex.I
    | false, true  => (q.imJ : ℂ) - (q.imK : ℂ) * Complex.I
    | true,  false => -(q.imJ : ℂ) - (q.imK : ℂ) * Complex.I
    | true,  true  => (q.re : ℂ) + (q.imI : ℂ) * Complex.I

private def quatTau (q : Quaternion ℝ) : Quaternion ℝ :=
  ⟨q.re, q.imI, -q.imJ, q.imK⟩

private lemma quatTau_invol (q : Quaternion ℝ) : quatTau (quatTau q) = q := by
  cases q; simp [quatTau]; rfl

private lemma quat_normSq_eq (q : Quaternion ℝ) :
    Quaternion.normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [Quaternion.normSq_def']

private lemma quat_mul_star_of_normSq (q : Quaternion ℝ) (hq : Quaternion.normSq q = 1) :
    q * star q = 1 ∧ star q * q = 1 := by
  rw [quat_normSq_eq] at hq
  constructor
  · ext
    · rw [qa_mul_re, qa_star_eq, qa_one_eq]; simp; linear_combination hq
    · rw [qa_mul_imI, qa_star_eq, qa_one_eq]; simp; ring
    · rw [qa_mul_imJ, qa_star_eq, qa_one_eq]; simp; ring
    · rw [qa_mul_imK, qa_star_eq, qa_one_eq]; simp; ring
  · ext
    · rw [qa_mul_re, qa_star_eq, qa_one_eq]; simp; linear_combination hq
    · rw [qa_mul_imI, qa_star_eq, qa_one_eq]; simp; ring
    · rw [qa_mul_imJ, qa_star_eq, qa_one_eq]; simp; ring
    · rw [qa_mul_imK, qa_star_eq, qa_one_eq]; simp; ring

private lemma quatTau_normSq (q : Quaternion ℝ) :
    Quaternion.normSq (quatTau q) = Quaternion.normSq q := by
  rw [quat_normSq_eq, quat_normSq_eq]
  simp [quatTau]

private lemma quatToMat_mul (p q : Quaternion ℝ) :
    quatToMat (p * q) = quatToMat p * quatToMat q := by
  ext a b
  cases a <;> cases b <;>
    simp [quatToMat, Matrix.mul_apply] <;>
    ring_nf <;>
    simp [Complex.I_sq] <;>
    ring

private lemma quatToMat_tau_transpose (q : Quaternion ℝ) :
    (quatToMat (quatTau q))ᵀ = quatToMat q := by
  ext a b
  cases a <;> cases b <;> simp [quatToMat, quatTau, Matrix.transpose_apply]

private lemma quatToMat_add (p q : Quaternion ℝ) :
    quatToMat (p + q) = quatToMat p + quatToMat q := by
  ext a b
  cases a <;> cases b <;> simp [quatToMat] <;> ring

private lemma quatToMat_smul (c : ℝ) (q : Quaternion ℝ) :
    quatToMat (c • q) = (c : ℂ) • quatToMat q := by
  ext a b
  cases a <;> cases b <;> simp [quatToMat] <;> ring

private lemma det_bool (A : Matrix Bool Bool ℂ) :
    A.det = A false false * A true true - A false true * A true false := by
  rw [Matrix.det_apply]
  have huniv : (Finset.univ : Finset (Equiv.Perm Bool)) = {1, Equiv.swap false true} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : σ false = false
    · left
      ext b
      cases b
      · exact h
      · cases h1 : σ true with
        | true => rfl
        | false =>
          have : (true : Bool) = false := σ.injective (h1.trans h.symm)
          contradiction
    · right
      have h0 : σ false = true := by cases h' : σ false <;> simp_all
      ext b
      cases b
      · simp [h0]
      · cases h1 : σ true with
        | false => simp
        | true =>
          have : (true : Bool) = false := σ.injective (h1.trans h0.symm)
          contradiction
  rw [huniv, Finset.sum_pair (by decide)]
  simp [Fintype.prod_bool, Equiv.Perm.sign_swap (by decide : (false : Bool) ≠ true)]
  ring

private lemma det_kron_bool (A B : Matrix Bool Bool ℂ) :
    (A ⊗ₖ B).det = A.det ^ 2 * B.det ^ 2 := by
  simpa [Fintype.card_bool] using Matrix.det_kronecker A B

private lemma quatToMat_mem_SU2' (q : Quaternion ℝ) (hq : Quaternion.normSq q = 1) :
    quatToMat q ∈ Matrix.specialUnitaryGroup Bool ℂ := by
  have hns : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    have := hq; simp [Quaternion.normSq_def'] at this; nlinarith
  have hnsC : ((q.re : ℂ) ^ 2 + (q.imI : ℂ) ^ 2 + (q.imJ : ℂ) ^ 2 + (q.imK : ℂ) ^ 2) = 1 := by
    exact_mod_cast hns
  refine ⟨?_, ?_⟩
  · show quatToMat q ∈ Matrix.unitaryGroup Bool ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    cases a <;> cases b <;>
      simp [quatToMat, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] <;>
      ring_nf <;>
      simp [Complex.I_sq] <;>
      linear_combination hnsC
  · show (quatToMat q).det = 1
    rw [det_bool]
    simp only [quatToMat, Matrix.of_apply]
    ring_nf
    simp [Complex.I_sq]
    linear_combination hnsC

private lemma exists_quat_of_mem_SU2 (A : Matrix Bool Bool ℂ)
    (hA : A ∈ Matrix.specialUnitaryGroup Bool ℂ) :
    ∃ q : Quaternion ℝ, Quaternion.normSq q = 1 ∧ quatToMat q = A := by
  have hmul : A * Aᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA.1
  have hdet : A false false * A true true - A false true * A true false = 1 := by
    rw [← det_bool]; exact hA.2
  -- Adjugate identity: A * adj(A) = 1, hence Aᴴ = adj(A)
  let adj : Matrix Bool Bool ℂ :=
    Matrix.of fun a b =>
      match a, b with
      | false, false => A true true
      | false, true  => -A false true
      | true,  false => -A true false
      | true,  true  => A false false
  have hadj : A * adj = 1 := by
    ext a b
    cases a <;> cases b <;> simp [adj, Matrix.mul_apply]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hA_hmul : Aᴴ * A = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hA.1
  have hH_eq_adj : Aᴴ = adj := by
    calc Aᴴ = Aᴴ * (A * adj) := by rw [hadj, Matrix.mul_one]
      _ = (Aᴴ * A) * adj := (Matrix.mul_assoc _ _ _).symm
      _ = adj := by rw [hA_hmul, Matrix.one_mul]
  have h00 : star (A false false) = A true true := by
    have := congrFun (congrFun hH_eq_adj false) false
    simpa [adj, Matrix.conjTranspose_apply] using this
  have h01 : star (A true false) = -A false true := by
    have := congrFun (congrFun hH_eq_adj false) true
    simpa [adj, Matrix.conjTranspose_apply] using this
  let q : Quaternion ℝ :=
    ⟨(A false false).re, -(A false false).im, (A false true).re, -(A false true).im⟩
  have hqA : quatToMat q = A := by
    ext a b
    cases a <;> cases b
    · apply Complex.ext <;> simp [quatToMat, q]
    · apply Complex.ext <;> simp [quatToMat, q]
    · have h10 : A true false = -star (A false true) := by
        have := congrArg star h01; simpa using this
      rw [h10]
      apply Complex.ext <;> simp [quatToMat, q]
    · rw [← h00]
      apply Complex.ext <;> simp [quatToMat, q]
  have hqnorm : Quaternion.normSq q = 1 := by
    have h00mul := congrFun (congrFun hmul false) false
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fintype.sum_bool] at h00mul
    have hre := congrArg Complex.re h00mul
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at hre
    rw [quat_normSq_eq]
    simp only [q]
    linarith
  exact ⟨q, hqnorm, hqA⟩

private noncomputable def quatActionMat (p r : Quaternion ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => quatCoord (p * quatBasis j * r) i

private lemma magicQ_col_eq (a b : Bool) (j : Fin 4) :
    magicQ (a, b) j = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * quatToMat (quatBasis j) a b := by
  cases a <;> cases b <;> fin_cases j <;> simp [magicQ, quatToMat, quatBasis]

private lemma magicQ_conj_quat (p r : Quaternion ℝ) :
    magicQᴴ * (quatToMat p ⊗ₖ quatToMat (quatTau r)) * magicQ =
      (quatActionMat p r).map (fun x : ℝ => (x : ℂ)) := by
  have hmul : (quatToMat p ⊗ₖ quatToMat (quatTau r)) * magicQ =
      magicQ * (quatActionMat p r).map (fun x : ℝ => (x : ℂ)) := by
    ext ⟨a, b⟩ j
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.map_apply, quatActionMat, Matrix.of_apply]
    have hLHS : ∑ c : Bool, ∑ d : Bool,
        quatToMat p a c * quatToMat (quatTau r) b d * magicQ (c, d) j =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * quatToMat (p * quatBasis j * r) a b := by
      simp_rw [magicQ_col_eq]
      rw [quatToMat_mul, quatToMat_mul, ← quatToMat_tau_transpose r]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.mul_sum]
      simp only [Fintype.sum_bool]
      ring
    have hRHS : ∑ i : Fin 4, magicQ (a, b) i * (quatCoord (p * quatBasis j * r) i : ℂ) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * quatToMat (p * quatBasis j * r) a b := by
      have hdecomp : quatToMat (p * quatBasis j * r) =
          ∑ i : Fin 4, (quatCoord (p * quatBasis j * r) i : ℂ) • quatToMat (quatBasis i) := by
        have hq := quat_eq_sum_basis (p * quatBasis j * r)
        conv_lhs => rw [hq]
        simp only [Fin.sum_univ_four, quatToMat_add, quatToMat_smul]
      rw [hdecomp]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, magicQ_col_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hLHS, hRHS]
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, magicQ_conjTranspose_mul, Matrix.one_mul]

private lemma quatActionMat_mem_SO4 (p r : Quaternion ℝ)
    (hp : Quaternion.normSq p = 1) (hr : Quaternion.normSq r = 1) :
    quatActionMat p r ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have hA : quatToMat p ∈ Matrix.specialUnitaryGroup Bool ℂ := quatToMat_mem_SU2' p hp
  have hB : quatToMat (quatTau r) ∈ Matrix.specialUnitaryGroup Bool ℂ :=
    quatToMat_mem_SU2' (quatTau r) (by rw [quatTau_normSq, hr])
  set O := quatActionMat p r
  set M := magicQᴴ * (quatToMat p ⊗ₖ quatToMat (quatTau r)) * magicQ
  have hOeq : O.map (fun x : ℝ => (x : ℂ)) = M := (magicQ_conj_quat p r).symm
  have hA1 : quatToMat p * (quatToMat p)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hA.1
  have hB1 : quatToMat (quatTau r) * (quatToMat (quatTau r))ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hB.1
  have hAB1 : (quatToMat p ⊗ₖ quatToMat (quatTau r)) * (quatToMat p ⊗ₖ quatToMat (quatTau r))ᴴ = 1 := by
    have hkH : (quatToMat p ⊗ₖ quatToMat (quatTau r))ᴴ =
        (quatToMat p)ᴴ ⊗ₖ (quatToMat (quatTau r))ᴴ := by
      ext ⟨a, b⟩ ⟨c, d⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
    rw [hkH, ← Matrix.mul_kronecker_mul, hA1, hB1, Matrix.one_kronecker_one]
  have hM1 : M * Mᴴ = 1 := by
    calc M * Mᴴ = magicQᴴ * (quatToMat p ⊗ₖ quatToMat (quatTau r)) * (magicQ * magicQᴴ) *
          (quatToMat p ⊗ₖ quatToMat (quatTau r))ᴴ * magicQ := by
            simp [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = magicQᴴ * ((quatToMat p ⊗ₖ quatToMat (quatTau r)) *
          (quatToMat p ⊗ₖ quatToMat (quatTau r))ᴴ) * magicQ := by
            simp [magicQ_mul_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hAB1]; simp [magicQ_conjTranspose_mul]
  have hO_mul_T : O * Oᵀ = 1 := by
    have h1 : (O * Oᵀ).map (fun x : ℝ => (x : ℂ)) =
        (1 : Matrix (Fin 4) (Fin 4) ℝ).map (fun x : ℝ => (x : ℂ)) := by
      have hm : (O * Oᵀ).map (fun x : ℝ => (x : ℂ)) =
          O.map (fun x : ℝ => (x : ℂ)) * (O.map (fun x : ℝ => (x : ℂ)))ᴴ := by
        ext i j; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      rw [hm, hOeq, hM1]
      ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    ext i j; exact Complex.ofReal_injective (congrFun (congrFun h1 i) j)
  have hMdet : M.det = 1 := by
    rw [show M = magicQᴴ * (quatToMat p ⊗ₖ quatToMat (quatTau r)) * magicQ from rfl,
      det_magicQ_conj, det_kron_bool]
    have hdA : (quatToMat p).det = 1 := hA.2
    have hdB : (quatToMat (quatTau r)).det = 1 := hB.2
    rw [hdA, hdB]; norm_num
  have hOdet : O.det = 1 := by
    apply Complex.ofReal_injective
    have h := (RingHom.map_det Complex.ofRealHom O).symm
    have h' : (O.map (fun x : ℝ => (x : ℂ))).det = ((O.det : ℝ) : ℂ) := h
    rw [← h', hOeq, hMdet]; simp
  refine ⟨?_, hOdet⟩
  show O ∈ Matrix.unitaryGroup (Fin 4) ℝ
  rw [Matrix.mem_unitaryGroup_iff]
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hO_mul_T

private lemma quatActionMat_mulVec (p r : Quaternion ℝ) (q : Quaternion ℝ) :
    (quatActionMat p r).mulVec (quatCoord q) = quatCoord (p * q * r) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, quatActionMat, Matrix.of_apply]
  have hq := quat_eq_sum_basis q
  conv_rhs => rw [hq]
  simp only [Fin.sum_univ_four, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  fin_cases i <;> simp [quatCoord, quatBasis] <;> ring

private lemma quatActionMat_mul (p1 r1 p2 r2 : Quaternion ℝ) :
    quatActionMat p1 r1 * quatActionMat p2 r2 = quatActionMat (p1 * p2) (r2 * r1) := by
  ext i j
  have h := congrFun (quatActionMat_mulVec p1 r1 (p2 * quatBasis j * r2)) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, quatActionMat, mul_assoc] using h

private lemma exists_unit_fixed_SO3 (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hRT : R * Rᵀ = 1) (hdet : R.det = 1) :
    ∃ a : Fin 3 → ℝ, dotProduct a a = 1 ∧ R.mulVec a = a := by
  have hdet0 : (R - 1).det = 0 := by
    have h1 : R * (R - 1)ᵀ = -(R - 1) := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, hRT, Matrix.mul_one]
      abel
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, hdet, one_mul, Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h2
    linarith
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hRw : R.mulVec w = w := by
    have h1 : R.mulVec w - w = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hw
    exact sub_eq_zero.mp h1
  have hww_pos : 0 < dotProduct w w := by
    simp only [dotProduct, Fin.sum_univ_three]
    by_contra hle
    push_neg at hle
    have h0 : w 0 = 0 := by nlinarith
    have h1 : w 1 = 0 := by nlinarith
    have h2 : w 2 = 0 := by nlinarith
    apply hw0
    ext i; fin_cases i <;> assumption
  set s := Real.sqrt (dotProduct w w)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hww_pos
  have hs_sq : s * s = w 0 * w 0 + w 1 * w 1 + w 2 * w 2 := by
    have hs_eq : s = Real.sqrt (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) := by
      simp [s, dotProduct, Fin.sum_univ_three]
    rw [hs_eq]
    exact Real.mul_self_sqrt (by simpa [dotProduct, Fin.sum_univ_three] using hww_pos.le)
  refine ⟨s⁻¹ • w, ?_, ?_⟩
  · simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    have : s⁻¹ * w 0 * (s⁻¹ * w 0) + s⁻¹ * w 1 * (s⁻¹ * w 1) + s⁻¹ * w 2 * (s⁻¹ * w 2) =
        (s * s)⁻¹ * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2) := by ring
    rw [this, hs_sq]
    have hne : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 ≠ 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hww_pos.ne'
    exact inv_mul_cancel₀ hne
  · rw [Matrix.mulVec_smul, hRw]

private lemma exists_ortho_unit_fin3 (a : Fin 3 → ℝ) (ha : dotProduct a a = 1) :
    ∃ b : Fin 3 → ℝ, dotProduct b b = 1 ∧ dotProduct a b = 0 := by
  by_cases h01 : a 0 * a 0 + a 1 * a 1 = 0
  · have ha0 : a 0 = 0 := by nlinarith
    have ha1 : a 1 = 0 := by nlinarith
    refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    simp [dotProduct, Fin.sum_univ_three, ha0]
  · have hpos : 0 < a 0 * a 0 + a 1 * a 1 := by
      have hge : 0 ≤ a 0 * a 0 + a 1 * a 1 := by nlinarith
      exact lt_of_le_of_ne hge (Ne.symm h01)
    set s := Real.sqrt (a 0 * a 0 + a 1 * a 1)
    have hs_sq : s * s = a 0 * a 0 + a 1 * a 1 := Real.mul_self_sqrt hpos.le
    refine ⟨![-a 1 / s, a 0 / s, 0], ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hne : s ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hne]
      nlinarith [hs_sq]
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring

private def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma SO3_eq_quat_conj (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hRT : R * Rᵀ = 1) (hTR : Rᵀ * R = 1) (hdet : R.det = 1) :
    ∃ v : Quaternion ℝ, Quaternion.normSq v = 1 ∧
      ∀ x : Fin 3 → ℝ,
        (fun i : Fin 3 => quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) i.succ) = R.mulVec x := by
  obtain ⟨a, ha, hRa⟩ := exists_unit_fixed_SO3 R hRT hdet
  obtain ⟨b, hb, hab⟩ := exists_ortho_unit_fin3 a ha
  let c : Fin 3 → ℝ := cross3 a b
  have ha' : a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using ha
  have hb' : b 0 * b 0 + b 1 * b 1 + b 2 * b 2 = 1 := by simpa [dotProduct, Fin.sum_univ_three] using hb
  have hab' : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hab
  have hc : dotProduct c c = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, c, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith
  have hac : dotProduct a c = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, c, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hbc : dotProduct b c = 0 := by
    simp only [dotProduct, Fin.sum_univ_three, c, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![a, b, c] j i
  have hPTP : Pᵀ * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
    · exact ha'
    · exact hab'
    · simpa [dotProduct, Fin.sum_univ_three] using hac
    · linarith
    · exact hb'
    · simpa [dotProduct, Fin.sum_univ_three] using hbc
    · have := hac; simp [dotProduct, Fin.sum_univ_three] at this; linarith
    · have := hbc; simp [dotProduct, Fin.sum_univ_three] at this; linarith
    · simpa [dotProduct, Fin.sum_univ_three] using hc
  have hPPT : P * Pᵀ = 1 := mul_eq_one_comm.mp hPTP
  have hPdet : P.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [P, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, c, cross3]
    nlinarith
  let M : Matrix (Fin 3) (Fin 3) ℝ := Pᵀ * R * P
  have hMTM : Mᵀ * M = 1 := by
    calc Mᵀ * M = Pᵀ * Rᵀ * (P * Pᵀ) * R * P := by simp [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * (Rᵀ * R) * P := by rw [hPPT]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hTR]; simp [hPTP]
  have hMMT : M * Mᵀ = 1 := mul_eq_one_comm.mp hMTM
  have hMdet : M.det = 1 := by
    simp [M, Matrix.det_mul, Matrix.det_transpose, hPdet, hdet]
  have hP_col : ∀ j : Fin 3, (fun i => P i j) = ![a, b, c] j := fun j => rfl
  have hM_col0 : ∀ i : Fin 3, M i 0 = if i = 0 then 1 else 0 := by
    intro i
    have hRP0 : (R * P) = Matrix.of fun k l => (R.mulVec (![a, b, c] l)) k := by
      ext k l; simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hM_assoc : M = Pᵀ * (R * P) := Matrix.mul_assoc Pᵀ R P
    have h1 : M i 0 = dotProduct (![a, b, c] i) (R.mulVec a) := by
      rw [hM_assoc, hRP0]
      simp [P, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    rw [h1, hRa]
    fin_cases i
    · simpa using ha
    · rw [dotProduct_comm]; simpa using hab
    · rw [dotProduct_comm]; simpa using hac
  have hM_row0 : ∀ j : Fin 3, M 0 j = if j = 0 then 1 else 0 := by
    intro j
    have h := congrFun (congrFun hMTM 0) j
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hM_col0] at h
    simpa [Matrix.one_apply, eq_comm] using h
  set ca : ℝ := M 1 1
  set sa : ℝ := M 2 1
  have hcs_sq : ca ^ 2 + sa ^ 2 = 1 := by
    have h := congrFun (congrFun hMTM 1) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hM_row0] at h
    linear_combination h
  have hdet2 : ca * M 2 2 - M 1 2 * sa = 1 := by
    have hd := hMdet
    rw [Matrix.det_fin_three] at hd
    simp [hM_row0, hM_col0] at hd
    linear_combination hd
  have horth2 : ca * M 1 2 + sa * M 2 2 = 0 := by
    have ho := congrFun (congrFun hMTM 1) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hM_row0] at ho
    linear_combination ho
  have hM12 : M 1 2 = -sa := by
    linear_combination ca * horth2 - sa * hdet2 - M 1 2 * hcs_sq
  have hM22 : M 2 2 = ca := by
    linear_combination sa * horth2 + ca * hdet2 - M 2 2 * hcs_sq
  have hR_eq : R = P * M * Pᵀ := by
    calc R = (P * Pᵀ) * R * (P * Pᵀ) := by rw [hPPT, Matrix.one_mul, Matrix.mul_one]
      _ = P * (Pᵀ * R * P) * Pᵀ := by simp [Matrix.mul_assoc]
  have hRb : R.mulVec b = ca • b + sa • c := by
    ext k
    have h1 : (R * P) k 1 = (R.mulVec b) k := by
      simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [← h1, hR_eq, Matrix.mul_assoc (P * M), hPTP, Matrix.mul_one]
    simp [P, Matrix.mul_apply, Fin.sum_univ_three, hM_row0 1, ca, sa]
    ring
  have hRc : R.mulVec c = (-sa) • b + ca • c := by
    ext k
    have h1 : (R * P) k 2 = (R.mulVec c) k := by
      simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [← h1, hR_eq, Matrix.mul_assoc (P * M), hPTP, Matrix.mul_one]
    simp [P, Matrix.mul_apply, Fin.sum_univ_three, hM_row0 2, hM12, hM22]
    ring
  -- Find angle α with cos α = ca, sin α = sa
  let z : ℂ := ⟨ca, sa⟩
  have hz_norm : ‖z‖ = 1 := by
    have hns : Complex.normSq z = 1 := by
      simp [z, Complex.normSq_apply]
      linear_combination hcs_sq
    rw [Complex.norm_def, hns, Real.sqrt_one]
  set α : ℝ := Complex.arg z
  have hcos : Real.cos α = ca := by
    have h := Complex.cos_arg (show z ≠ 0 by intro h0; simp [h0] at hz_norm)
    simpa [α, z, hz_norm] using h
  have hsin : Real.sin α = sa := by
    have h := Complex.sin_arg z
    simpa [α, z, hz_norm] using h
  set ch : ℝ := Real.cos (α / 2)
  set sh : ℝ := Real.sin (α / 2)
  have hch_sh : ch ^ 2 + sh ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  have hcos2 : ch ^ 2 - sh ^ 2 = ca := by
    have h := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring, hcos] at h
    linarith [hch_sh]
  have hsin2 : 2 * sh * ch = sa := by
    have h := Real.sin_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring, hsin] at h
    linarith
  let v : Quaternion ℝ := ⟨ch, sh * a 0, sh * a 1, sh * a 2⟩
  have hv_norm : Quaternion.normSq v = 1 := by
    rw [quat_normSq_eq]
    simp only [v]
    linear_combination hch_sh + sh ^ 2 * ha'
  -- Define the linear map Q_v(x) = Im(v * (0, x) * star v)
  let Qv : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j => quatCoord (v * quatBasis j.succ * star v) i.succ
  have hQv_formula : ∀ x : Fin 3 → ℝ,
      quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) 1 =
        (ch ^ 2 + sh ^ 2 * (a 0 ^ 2 - a 1 ^ 2 - a 2 ^ 2)) * x 0 +
        (2 * sh ^ 2 * a 0 * a 1 - 2 * sh * ch * a 2) * x 1 +
        (2 * sh ^ 2 * a 0 * a 2 + 2 * sh * ch * a 1) * x 2 ∧
      quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) 2 =
        (2 * sh ^ 2 * a 1 * a 0 + 2 * sh * ch * a 2) * x 0 +
        (ch ^ 2 + sh ^ 2 * (a 1 ^ 2 - a 0 ^ 2 - a 2 ^ 2)) * x 1 +
        (2 * sh ^ 2 * a 1 * a 2 - 2 * sh * ch * a 0) * x 2 ∧
      quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) 3 =
        (2 * sh ^ 2 * a 2 * a 0 - 2 * sh * ch * a 1) * x 0 +
        (2 * sh ^ 2 * a 2 * a 1 + 2 * sh * ch * a 0) * x 1 +
        (ch ^ 2 + sh ^ 2 * (a 2 ^ 2 - a 0 ^ 2 - a 1 ^ 2)) * x 2 := by
    intro x
    let qx : Quaternion ℝ := ⟨0, x 0, x 1, x 2⟩
    change quatCoord (v * qx * star v) 1 = _ ∧
      quatCoord (v * qx * star v) 2 = _ ∧
      quatCoord (v * qx * star v) 3 = _
    refine ⟨?_, ?_, ?_⟩
    · simp only [quatCoord]
      rw [qa_mul_imI, qa_mul_re, qa_mul_imI, qa_mul_imJ, qa_mul_imK, qa_star_eq]
      simp only [v, qx]; ring
    · simp only [quatCoord]
      rw [qa_mul_imJ, qa_mul_re, qa_mul_imI, qa_mul_imJ, qa_mul_imK, qa_star_eq]
      simp only [v, qx]; ring
    · simp only [quatCoord]
      rw [qa_mul_imK, qa_mul_re, qa_mul_imI, qa_mul_imJ, qa_mul_imK, qa_star_eq]
      simp only [v, qx]; ring
  have hQv_mulVec : ∀ x : Fin 3 → ℝ,
      (fun i : Fin 3 => quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) i.succ) = Qv.mulVec x := by
    intro x
    ext i
    simp only [Matrix.mulVec, dotProduct, Qv, Matrix.of_apply, Fin.sum_univ_three]
    have hfx := hQv_formula x
    have hf0 := hQv_formula ![1, 0, 0]
    have hf1 := hQv_formula ![0, 1, 0]
    have hf2 := hQv_formula ![0, 0, 1]
    have hb1 : quatBasis 1 = (⟨0, (![1, 0, 0] : Fin 3 → ℝ) 0, (![1, 0, 0] : Fin 3 → ℝ) 1,
        (![1, 0, 0] : Fin 3 → ℝ) 2⟩ : Quaternion ℝ) := rfl
    have hb2 : quatBasis 2 = (⟨0, (![0, 1, 0] : Fin 3 → ℝ) 0, (![0, 1, 0] : Fin 3 → ℝ) 1,
        (![0, 1, 0] : Fin 3 → ℝ) 2⟩ : Quaternion ℝ) := rfl
    have hb3 : quatBasis 3 = (⟨0, (![0, 0, 1] : Fin 3 → ℝ) 0, (![0, 0, 1] : Fin 3 → ℝ) 1,
        (![0, 0, 1] : Fin 3 → ℝ) 2⟩ : Quaternion ℝ) := rfl
    fin_cases i
    · change quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) 1 =
        quatCoord (v * quatBasis 1 * star v) 1 * x 0 +
        quatCoord (v * quatBasis 2 * star v) 1 * x 1 +
        quatCoord (v * quatBasis 3 * star v) 1 * x 2
      rw [hb1, hb2, hb3, hfx.1, hf0.1, hf1.1, hf2.1]
      simp
    · change quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) 2 =
        quatCoord (v * quatBasis 1 * star v) 2 * x 0 +
        quatCoord (v * quatBasis 2 * star v) 2 * x 1 +
        quatCoord (v * quatBasis 3 * star v) 2 * x 2
      rw [hb1, hb2, hb3, hfx.2.1, hf0.2.1, hf1.2.1, hf2.2.1]
      simp
    · change quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) 3 =
        quatCoord (v * quatBasis 1 * star v) 3 * x 0 +
        quatCoord (v * quatBasis 2 * star v) 3 * x 1 +
        quatCoord (v * quatBasis 3 * star v) 3 * x 2
      rw [hb1, hb2, hb3, hfx.2.2, hf0.2.2, hf1.2.2, hf2.2.2]
      simp
  have hQv_a : Qv.mulVec a = a := by
    rw [← hQv_mulVec]
    have hfa := hQv_formula a
    ext i
    fin_cases i
    · change quatCoord (v * ⟨0, a 0, a 1, a 2⟩ * star v) 1 = a 0
      rw [hfa.1]; linear_combination a 0 * hch_sh + a 0 * sh ^ 2 * ha'
    · change quatCoord (v * ⟨0, a 0, a 1, a 2⟩ * star v) 2 = a 1
      rw [hfa.2.1]; linear_combination a 1 * hch_sh + a 1 * sh ^ 2 * ha'
    · change quatCoord (v * ⟨0, a 0, a 1, a 2⟩ * star v) 3 = a 2
      rw [hfa.2.2]; linear_combination a 2 * hch_sh + a 2 * sh ^ 2 * ha'
  have hQv_perp : ∀ x : Fin 3 → ℝ, dotProduct a x = 0 →
      Qv.mulVec x = ca • x + sa • cross3 a x := by
    intro x hax
    have hax' : a 0 * x 0 + a 1 * x 1 + a 2 * x 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using hax
    have hfx := hQv_formula x
    rw [← hQv_mulVec]
    ext i
    fin_cases i
    · change quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) 1 = ca * x 0 + sa * (a 1 * x 2 - a 2 * x 1)
      rw [hfx.1]
      linear_combination
        2 * sh ^ 2 * a 0 * hax' - sh ^ 2 * x 0 * ha' + x 0 * hcos2 + (a 1 * x 2 - a 2 * x 1) * hsin2
    · change quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) 2 = ca * x 1 + sa * (a 2 * x 0 - a 0 * x 2)
      rw [hfx.2.1]
      linear_combination
        2 * sh ^ 2 * a 1 * hax' - sh ^ 2 * x 1 * ha' + x 1 * hcos2 + (a 2 * x 0 - a 0 * x 2) * hsin2
    · change quatCoord (v * ⟨0, x 0, x 1, x 2⟩ * star v) 3 = ca * x 2 + sa * (a 0 * x 1 - a 1 * x 0)
      rw [hfx.2.2]
      linear_combination
        2 * sh ^ 2 * a 2 * hax' - sh ^ 2 * x 2 * ha' + x 2 * hcos2 + (a 0 * x 1 - a 1 * x 0) * hsin2
  have hQv_b : Qv.mulVec b = ca • b + sa • c := hQv_perp b hab
  have hQv_c : Qv.mulVec c = (-sa) • b + ca • c := by
    have h1 := hQv_perp c hac
    have hcross_ac : cross3 a c = -b := by
      ext i
      fin_cases i <;>
        simp [cross3, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] <;>
        first
        | linear_combination a 0 * hab' - b 0 * ha'
        | linear_combination a 1 * hab' - b 1 * ha'
        | linear_combination a 2 * hab' - b 2 * ha'
    rw [h1, hcross_ac]
    ext i; simp; ring
  have hQvP : Qv * P = R * P := by
    ext i j
    have h1 : (Qv * P) i j = (Qv.mulVec (![a, b, c] j)) i := by
      simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have h2 : (R * P) i j = (R.mulVec (![a, b, c] j)) i := by
      simp [P, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [h1, h2]
    fin_cases j
    · simp [hQv_a, hRa]
    · simp [hQv_b, hRb]
    · simp [hQv_c, hRc]
  have hQv_eq_R : Qv = R := by
    calc Qv = Qv * (P * Pᵀ) := by rw [hPPT, Matrix.mul_one]
      _ = (Qv * P) * Pᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = (R * P) * Pᵀ := by rw [hQvP]
      _ = R * (P * Pᵀ) := Matrix.mul_assoc _ _ _
      _ = R := by rw [hPPT, Matrix.mul_one]
  refine ⟨v, hv_norm, fun x => ?_⟩
  rw [hQv_mulVec, hQv_eq_R]

theorem solution :
    (∀ A ∈ Matrix.specialUnitaryGroup Bool ℂ, ∀ B ∈ Matrix.specialUnitaryGroup Bool ℂ,
      ∃ O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
        O.map (fun x : ℝ => (x : ℂ)) = magicQᴴ * (A ⊗ₖ B) * magicQ) ∧
    (∀ O ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      ∃ A ∈ Matrix.specialUnitaryGroup Bool ℂ, ∃ B ∈ Matrix.specialUnitaryGroup Bool ℂ,
        O.map (fun x : ℝ => (x : ℂ)) = magicQᴴ * (A ⊗ₖ B) * magicQ) := by
  constructor
  · intro A hA B hB
    obtain ⟨p, hp, rfl⟩ := exists_quat_of_mem_SU2 A hA
    obtain ⟨q, hq, rfl⟩ := exists_quat_of_mem_SU2 B hB
    let r := quatTau q
    have hr : Quaternion.normSq r = 1 := by rw [quatTau_normSq, hq]
    refine ⟨quatActionMat p r, quatActionMat_mem_SO4 p r hp hr, ?_⟩
    rw [← magicQ_conj_quat p r, show quatTau r = q from quatTau_invol q]
  · intro O hO
    have hO_mul_T : O * Oᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hO.1
    have hO_T_mul : Oᵀ * O = 1 := mul_eq_one_comm.mp hO_mul_T
    have hO_det : O.det = 1 := hO.2
    let u : Quaternion ℝ := vecToQuat (fun i => O i 0)
    have hu_norm : Quaternion.normSq u = 1 := by
      have h := congrFun (congrFun hO_T_mul 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        Fin.sum_univ_four] at h
      rw [quat_normSq_eq]
      simp only [u, vecToQuat]
      linarith
    have hsu_norm : Quaternion.normSq (star u) = 1 := by simp [hu_norm]
    let L : Matrix (Fin 4) (Fin 4) ℝ := quatActionMat (star u) 1
    have hL_mem : L ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
      quatActionMat_mem_SO4 (star u) 1 hsu_norm (by simp)
    have hL_mul_T : L * Lᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.mem_unitaryGroup_iff.mp hL_mem.1
    have hL_det : L.det = 1 := hL_mem.2
    let G : Matrix (Fin 4) (Fin 4) ℝ := L * O
    have hG_mul_T : G * Gᵀ = 1 := by
      calc G * Gᵀ = L * (O * Oᵀ) * Lᵀ := by simp [G, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hO_mul_T, Matrix.mul_one, hL_mul_T]
    have hG_T_mul : Gᵀ * G = 1 := mul_eq_one_comm.mp hG_mul_T
    have hG_det : G.det = 1 := by simp [G, Matrix.det_mul, hL_det, hO_det]
    have hG_col0 : ∀ i : Fin 4, G i 0 = if i = 0 then 1 else 0 := by
      intro i
      have h1 : (fun k => O k 0) = quatCoord u := by
        ext k; fin_cases k <;> rfl
      have h2 : G i 0 = (L.mulVec (quatCoord u)) i := by
        simp [G, Matrix.mul_apply, Matrix.mulVec, dotProduct, ← h1]
      rw [h2, quatActionMat_mulVec, mul_one]
      have hsu : star u * u = 1 := (quat_mul_star_of_normSq u hu_norm).2
      rw [hsu]
      fin_cases i <;> (simp [quatCoord]; rfl)
    have hG_row0 : ∀ j : Fin 4, G 0 j = if j = 0 then 1 else 0 := by
      intro j
      have h := congrFun (congrFun hG_T_mul 0) j
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, hG_col0] at h
      simpa [Matrix.one_apply, eq_comm] using h
    let R : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => G i.succ j.succ
    have hR_mul_T : R * Rᵀ = 1 := by
      ext i j
      have h := congrFun (congrFun hG_mul_T i.succ) j.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, hG_col0 i.succ,
        Fin.succ_ne_zero, ite_false, zero_mul, zero_add] at h
      simpa [R, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] using h
    have hR_T_mul : Rᵀ * R = 1 := mul_eq_one_comm.mp hR_mul_T
    have hR_det : R.det = 1 := by
      have h := hG_det
      rw [Matrix.det_succ_column_zero] at h
      simp [Fin.sum_univ_four, hG_col0] at h
      have hsub : G.submatrix Fin.succ Fin.succ = R := rfl
      rw [hsub] at h
      exact h
    obtain ⟨v, hv_norm, hv_eq⟩ := SO3_eq_quat_conj R hR_mul_T hR_T_mul hR_det
    have hG_eq : G = quatActionMat v (star v) := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · rw [hG_col0 0]; simp only [ite_true, quatActionMat, Matrix.of_apply]
        have h1 : v * quatBasis 0 * star v = 1 := by
          have hb0 : quatBasis 0 = 1 := rfl
          rw [hb0, mul_one]
          exact (quat_mul_star_of_normSq v hv_norm).1
        rw [h1]; rfl
      · rw [hG_row0 j'.succ]; simp only [Fin.succ_ne_zero, ite_false, quatActionMat, Matrix.of_apply]
        dsimp only [quatCoord]
        rw [qa_mul_re, qa_mul_re, qa_mul_imI, qa_mul_imJ, qa_mul_imK, qa_star_eq]
        fin_cases j' <;> (simp [quatBasis]; ring)
      · rw [hG_col0 i'.succ]; simp only [Fin.succ_ne_zero, ite_false, quatActionMat, Matrix.of_apply]
        have h1 : v * quatBasis 0 * star v = 1 := by
          have hb0 : quatBasis 0 = 1 := rfl
          rw [hb0, mul_one]
          exact (quat_mul_star_of_normSq v hv_norm).1
        rw [h1]; fin_cases i' <;> rfl
      · let ej : Fin 3 → ℝ := Pi.single j' (1 : ℝ)
        have hx := congrFun (hv_eq ej) i'
        have hbasis : (⟨0, ej 0, ej 1, ej 2⟩ : Quaternion ℝ) = quatBasis j'.succ := by
          fin_cases j' <;> simp [ej, quatBasis]
        rw [hbasis] at hx
        have hRmul : (R.mulVec ej) i' = G i'.succ j'.succ := by
          simp [Matrix.mulVec, dotProduct, R, ej, Pi.single_apply]
        rw [hRmul] at hx
        exact hx.symm
    have hO_eq : O = quatActionMat (u * v) (star v) := by
      have hLu : quatActionMat u 1 * L = 1 := by
        rw [show L = quatActionMat (star u) 1 from rfl, quatActionMat_mul, mul_one]
        have hu1 : u * star u = 1 := (quat_mul_star_of_normSq u hu_norm).1
        rw [hu1]
        ext i j; fin_cases i <;> fin_cases j <;> simp [quatActionMat, quatCoord, quatBasis]
      calc O = (quatActionMat u 1 * L) * O := by rw [hLu, Matrix.one_mul]
        _ = quatActionMat u 1 * G := Matrix.mul_assoc _ _ _
        _ = quatActionMat u 1 * quatActionMat v (star v) := by rw [hG_eq]
        _ = quatActionMat (u * v) (star v) := by rw [quatActionMat_mul, mul_one]
    let p := u * v
    let r := star v
    have hp : Quaternion.normSq p = 1 := by simp [p, hu_norm, hv_norm]
    have hr : Quaternion.normSq r = 1 := by simp [r, hv_norm]
    refine ⟨quatToMat p, quatToMat_mem_SU2' p hp,
      quatToMat (quatTau r), quatToMat_mem_SU2' (quatTau r) (by rw [quatTau_normSq, hr]), ?_⟩
    rw [hO_eq, magicQ_conj_quat]
