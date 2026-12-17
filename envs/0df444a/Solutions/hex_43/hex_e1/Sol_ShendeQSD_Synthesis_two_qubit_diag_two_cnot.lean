-- Prove2me | solution 1 for ShendeQSD.Synthesis.two_qubit_diag_two_cnot
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T18:40:59.31664+00:00
-- url     : https://prove2.me/submissions/1491477e-1189-48f9-87a4-bda130ee558c

import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_cc.hex_c4.Def_ShendeQSD_Synthesis_ry

open scoped Matrix Kronecker
open QAlgorithms ShendeQSD.Synthesis

namespace SolTwoQubitDiag

private lemma sqrt2_sq_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma sqrt2_inv_sq_complex : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [inv_pow, sqrt2_sq_complex]; norm_num

private lemma sqrt2_inv_mul_self : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  rw [← sq, sqrt2_inv_sq_complex]

private lemma sqrt2_ne_zero_complex : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'

private lemma mat_mul_eq_one_comm {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A B : Matrix ι ι K} (h : A * B = 1) : B * A = 1 := by
  have hdet : A.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det h
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hinv : A⁻¹ = B := Matrix.inv_eq_right_inv h
  rw [← hinv]
  exact Matrix.nonsing_inv_mul A hu

/-- The 4×4 Magic Basis matrix with columns `(e₀, e₁, e₂, e₃)` corresponding to
`(1/√2)(I, iX, iY, iZ)`. -/
private noncomputable def magicM : Matrix (Bool × Bool) (Fin 4) ℂ :=
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  Matrix.of fun p k =>
    match p, k.val with
    | (false, false), 0 => r
    | (true, true), 0 => r
    | (false, true), 1 => r * Complex.I
    | (true, false), 1 => r * Complex.I
    | (false, true), 2 => r
    | (true, false), 2 => -r
    | (false, false), 3 => r * Complex.I
    | (true, true), 3 => -(r * Complex.I)
    | _, _ => 0

private lemma map_ofReal_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma det_map_ofReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (A.map Complex.ofReal).det = (A.det : ℂ) := by
  have h : A.map Complex.ofReal = Complex.ofRealHom.mapMatrix A := rfl
  rw [h, ← RingHom.map_det]
  rfl

private lemma magicM_conjTranspose_mul : magicMᴴ * magicM = 1 := by
  have h2i := sqrt2_inv_sq_complex
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [magicM, Matrix.mul_apply, Fintype.sum_prod_type];
     try (ring_nf; simp only [h2i, Complex.I_sq]; ring))

private lemma magicM_mul_conjTranspose : magicM * magicMᴴ = 1 := by
  have h2i := sqrt2_inv_sq_complex
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    (simp [magicM, Matrix.mul_apply, Fin.sum_univ_four];
     try (ring_nf; simp only [h2i, Complex.I_sq]; ring))

private lemma magicM_mul_transpose : magicM * magicMᵀ = -(pauliY ⊗ₖ pauliY) := by
  have h2i := sqrt2_inv_sq_complex
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    (simp [magicM, pauliY, Matrix.mul_apply, Fin.sum_univ_four];
     try (ring_nf; simp only [h2i, Complex.I_sq]; ring))

private lemma magicM_conj_mul_conjTranspose :
    magicM.map star * magicMᴴ = -(pauliY ⊗ₖ pauliY) := by
  have h : magicM.map star * magicMᴴ = (magicM * magicMᵀ).map star := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Complex.star_def, map_sum, map_mul]
  rw [h, magicM_mul_transpose]
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [pauliY, Matrix.kroneckerMap_apply]

/-- Bijection between `Bool × Bool` and `Fin 4`. -/
private def pairEquivFin4 : (Bool × Bool) ≃ Fin 4 where
  toFun
    | (false, false) => 0
    | (false, true) => 1
    | (true, false) => 2
    | (true, true) => 3
  invFun
    | 0 => (false, false)
    | 1 => (false, true)
    | 2 => (true, false)
    | 3 => (true, true)
  left_inv p := by rcases p with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

private lemma det_magicM_conj (W : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    (magicMᴴ * W * magicM).det = W.det := by
  let M' : Matrix (Fin 4) (Fin 4) ℂ := magicM.submatrix pairEquivFin4.symm id
  let W' : Matrix (Fin 4) (Fin 4) ℂ := W.submatrix pairEquivFin4.symm pairEquivFin4.symm
  have hsub : magicMᴴ * W * magicM = M'ᴴ * W' * M' := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M', W', Matrix.submatrix_apply,
      id_eq]
    rw [← Fintype.sum_equiv pairEquivFin4.symm _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact (Fintype.sum_equiv pairEquivFin4.symm _ _ (fun _ => rfl)).symm
  have hM' : M'ᴴ * M' = 1 := by
    have h1 := magicM_conjTranspose_mul
    ext i j
    have hij := congrFun (congrFun h1 i) j
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, M', Matrix.submatrix_apply, id_eq,
      ← Fintype.sum_equiv pairEquivFin4.symm _ _ (fun _ => rfl)] using hij
  rw [hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm M'ᴴ.det W'.det M'.det,
    ← Matrix.det_mul, hM', Matrix.det_one, one_mul]
  exact Matrix.det_submatrix_equiv_self pairEquivFin4.symm W

/-! ### Part 1: Explicit choice of diagonal `Δ` making `Tr(m(W))` real -/

private lemma det_mem_unitary_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ‖U.det‖ = 1 := by
  have h1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdet := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
  have hsq : ‖U.det‖ ^ 2 = 1 := by
    have := congrArg Complex.re hdet
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.one_re] at this
    exact this
  have hnonneg : 0 ≤ ‖U.det‖ := norm_nonneg _
  nlinarith

private lemma choose_diagonal_real_trace (U : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) :
    ∃ d : Bool × Bool → ℂ, (∀ p, ‖d p‖ = 1) ∧
      ∃ W : Matrix (Bool × Bool) (Bool × Bool) ℂ,
        W ∈ Matrix.unitaryGroup (Bool × Bool) ℂ ∧
        W.det = 1 ∧
        U = W * Matrix.diagonal d ∧
        ((magicMᴴ * W * magicM)ᵀ * (magicMᴴ * W * magicM)).trace.im = 0 := by
  have hdet_norm : ‖U.det‖ = 1 := det_mem_unitary_norm hU
  have hdet_ne : U.det ≠ 0 := by intro h; rw [h, norm_zero] at hdet_norm; norm_num at hdet_norm
  let K : Matrix (Bool × Bool) (Bool × Bool) ℂ := Uᵀ * (pauliY ⊗ₖ pauliY) * U
  let c03 : ℂ := K (false, false) (true, true)
  let c12 : ℂ := K (false, true) (true, false)
  let C : ℂ := -c03 - star (U.det⁻¹ * c12)
  let w₁ : ℂ := if C = 0 then 1 else star C / (‖C‖ : ℂ)
  have hw₁_norm : ‖w₁‖ = 1 := by
    by_cases hC : C = 0
    · simp [w₁, hC]
    · simp only [w₁, if_neg hC, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg C)]
      exact div_self (norm_ne_zero_iff.mpr hC)
  have hCw₁_im : (C * w₁).im = 0 := by
    by_cases hC : C = 0
    · simp [w₁, hC]
    · simp only [w₁, if_neg hC]
      have hmul : C * (star C / (‖C‖ : ℂ)) = (‖C‖ : ℂ) := by
        rw [mul_div_assoc', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_pow, sq]
        have hCn : (‖C‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hC)
        field_simp [hCn]
      rw [hmul, Complex.ofReal_im]
  let z : Bool × Bool → ℂ := fun p =>
    match p with
    | (false, false) => w₁
    | (false, true) => U.det⁻¹ * star w₁
    | (true, false) => 1
    | (true, true) => 1
  have hz_norm : ∀ p, ‖z p‖ = 1 := by
    intro ⟨a, b⟩
    cases a <;> cases b <;> simp [z, hw₁_norm, hdet_norm]
  let d : Bool × Bool → ℂ := fun p => star (z p)
  have hd_norm : ∀ p, ‖d p‖ = 1 := fun p => by simp [d, hz_norm p]
  have hzd : ∀ p, z p * d p = 1 := by
    intro p
    simp only [d, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm p,
      one_pow, Complex.ofReal_one]
  let W : Matrix (Bool × Bool) (Bool × Bool) ℂ := U * Matrix.diagonal z
  have hdiag_u : Matrix.diagonal z ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext p q
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
        hz_norm p, one_pow, Complex.ofReal_one]
    · simp [hpq]
  have hW_u : W ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
    Submonoid.mul_mem _ hU hdiag_u
  have hW_det : W.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    simp only [Fintype.prod_prod_type, Fintype.prod_bool, z, mul_one, one_mul]
    have hww : w₁ * star w₁ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw₁_norm]
      simp
    calc U.det * (U.det⁻¹ * star w₁ * w₁)
        = (U.det * U.det⁻¹) * (w₁ * star w₁) := by ring
      _ = 1 * 1 := by rw [mul_inv_cancel₀ hdet_ne, hww]
      _ = 1 := one_mul 1
  have hUW : U = W * Matrix.diagonal d := by
    dsimp only [W]
    rw [Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    have h1 : Matrix.diagonal (fun p => z p * d p) = 1 := by
      ext p q; simp [Matrix.diagonal_apply, Matrix.one_apply, hzd]
    rw [h1, Matrix.mul_one]
  have hK_symm : Kᵀ = K := by
    have hYY : (pauliY ⊗ₖ pauliY)ᵀ = pauliY ⊗ₖ pauliY := by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;> simp [pauliY, Matrix.kroneckerMap_apply]
    simp only [K, Matrix.transpose_mul, Matrix.transpose_transpose, hYY, Matrix.mul_assoc]
  have htr : ((magicMᴴ * W * magicM)ᵀ * (magicMᴴ * W * magicM)).trace =
      (Wᵀ * (pauliY ⊗ₖ pauliY) * W * (pauliY ⊗ₖ pauliY)).trace := by
    have htrans : (magicMᴴ * W * magicM)ᵀ = magicMᵀ * Wᵀ * magicM.map star := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rfl
    rw [htrans]
    calc (magicMᵀ * Wᵀ * magicM.map star * (magicMᴴ * W * magicM)).trace
        = (magicMᵀ * (Wᵀ * (magicM.map star * magicMᴴ) * W * magicM)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Wᵀ * (magicM.map star * magicMᴴ) * W * (magicM * magicMᵀ)).trace := by
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = (Wᵀ * (-(pauliY ⊗ₖ pauliY)) * W * (-(pauliY ⊗ₖ pauliY))).trace := by
            rw [magicM_conj_mul_conjTranspose, magicM_mul_transpose]
      _ = (Wᵀ * (pauliY ⊗ₖ pauliY) * W * (pauliY ⊗ₖ pauliY)).trace := by
            simp [Matrix.neg_mul]
  have htr_val : (Wᵀ * (pauliY ⊗ₖ pauliY) * W * (pauliY ⊗ₖ pauliY)).trace =
      -2 * w₁ * c03 + 2 * (U.det⁻¹ * star w₁) * c12 := by
    have hW_eq : Wᵀ * (pauliY ⊗ₖ pauliY) * W = Matrix.diagonal z * K * Matrix.diagonal z := by
      simp only [W, K, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [hW_eq]
    have hK30 : K (true, true) (false, false) = c03 := by
      have := congrFun (congrFun hK_symm (true, true)) (false, false)
      simpa [c03] using this.symm
    have hK21 : K (true, false) (false, true) = c12 := by
      have := congrFun (congrFun hK_symm (true, false)) (false, true)
      simpa [c12] using this.symm
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.kroneckerMap_apply, pauliY, Matrix.of_apply,
      Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, z, hK30, hK21]
    simp only [c03, c12]
    ring_nf; simp [Complex.I_sq]; ring
  have htr_im : ((magicMᴴ * W * magicM)ᵀ * (magicMᴴ * W * magicM)).trace.im = 0 := by
    rw [htr, htr_val]
    have h1 : (-2 * w₁ * c03 + 2 * (U.det⁻¹ * star w₁) * c12).im =
        2 * (C * w₁).im := by
      have hsub : (U.det⁻¹ * star w₁ * c12).im = -(star (U.det⁻¹ * c12) * w₁).im := by
        have hconj : star (U.det⁻¹ * star w₁ * c12) = star (U.det⁻¹ * c12) * w₁ := by
          simp only [Complex.star_def, map_mul, map_inv₀, starRingEnd_self_apply]
          ring
        rw [← hconj, Complex.star_def, Complex.conj_im]
        ring
      have hlin : (-2 * w₁ * c03 + 2 * (U.det⁻¹ * star w₁) * c12) =
          (2 : ℂ) * (-c03 * w₁) + (2 : ℂ) * (U.det⁻¹ * star w₁ * c12) := by ring
      have h2im : ∀ x : ℂ, ((2 : ℂ) * x).im = 2 * x.im := fun x => by
        simp [Complex.mul_im]
      rw [hlin, Complex.add_im, h2im, h2im, hsub]
      simp only [C, sub_mul, Complex.sub_im]
      ring
    rw [h1, hCw₁_im, mul_zero]
  exact ⟨d, hd_norm, W, hW_u, hW_det, hUW, htr_im⟩

/-! ### Part 2: Simultaneous real orthogonal diagonalization of commuting symmetric matrices -/

private lemma exists_common_eigenvector_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f g : E →ₗ[ℝ] E) (hf : f.IsSymmetric) (hg : g.IsSymmetric) (hfg : f ∘ₗ g = g ∘ₗ f)
    (hpos : 0 < Module.finrank ℝ E) :
    ∃ (v : E) (α β : ℝ), ‖v‖ = 1 ∧ f v = α • v ∧ g v = β • v := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
  let b := hf.eigenvectorBasis (rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let i0 : Fin (Module.finrank ℝ E) := ⟨0, hpos⟩
  let α : ℝ := hf.eigenvalues (rfl : Module.finrank ℝ E = Module.finrank ℝ E) i0
  let W : Submodule ℝ E := LinearMap.ker (f - α • LinearMap.id)
  have hv0_mem : b i0 ∈ W := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    dsimp only [b, α]
    rw [hf.apply_eigenvectorBasis]
    exact sub_self _
  have hv0_ne : (b i0 : E) ≠ 0 := b.orthonormal.ne_zero i0
  have hW_nt : Nontrivial W := ⟨⟨⟨b i0, hv0_mem⟩, 0, fun h => hv0_ne (congrArg Subtype.val h)⟩⟩
  have hW_pos : 0 < Module.finrank ℝ W := Module.finrank_pos
  have hgW : ∀ x ∈ W, g x ∈ W := by
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hx ⊢
    have hcom : f (g x) = g (f x) := congrArg (fun T => T x) hfg
    rw [hcom, hx, map_smul]
  let gW : W →ₗ[ℝ] W := g.restrict hgW
  have hgW_symm : gW.IsSymmetric := fun x y => hg x.1 y.1
  let bW := hgW_symm.eigenvectorBasis (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  let j0 : Fin (Module.finrank ℝ W) := ⟨0, hW_pos⟩
  let β : ℝ := hgW_symm.eigenvalues (rfl : Module.finrank ℝ W = Module.finrank ℝ W) j0
  let vW : W := bW j0
  refine ⟨vW.1, α, β, ?_, ?_, ?_⟩
  · exact bW.orthonormal.1 j0
  · have hmem := vW.2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hmem
    exact hmem
  · have hgv := hgW_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ W = Module.finrank ℝ W) j0
    exact congrArg Subtype.val hgv

private lemma exists_joint_orthonormal_eigenbasis :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = k →
      ∀ (f g : E →ₗ[ℝ] E), f.IsSymmetric → g.IsSymmetric → f ∘ₗ g = g ∘ₗ f →
      ∃ (b : OrthonormalBasis (Fin k) ℝ E) (α β : Fin k → ℝ),
        ∀ i, f (b i) = α i • b i ∧ g (b i) = β i • b i
  | 0, E, _, _, _, hk, f, g, _, _, _ => by
      have : Subsingleton E := Module.finrank_zero_iff.mp hk
      let b : OrthonormalBasis (Fin 0) ℝ E :=
        OrthonormalBasis.mk (v := Fin.elim0)
          (by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i)
          (by intro x _; rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _)
      exact ⟨b, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i⟩
  | k + 1, E, _, _, _, hk, f, g, hf, hg, hfg => by
      obtain ⟨v, α₀, β₀, hv_norm, hfv, hgv⟩ :=
        exists_common_eigenvector_aux f g hf hg hfg (by omega)
      let L : Submodule ℝ E := Submodule.span ℝ {v}
      let U : Submodule ℝ E := Lᗮ
      have hv_ne : v ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
      have hL_dim : Module.finrank ℝ L = 1 := finrank_span_singleton hv_ne
      have hU_dim : Module.finrank ℝ U = k := by
        have hadd := Submodule.finrank_add_finrank_orthogonal L
        dsimp only [U]
        omega
      have hfU : ∀ x ∈ U, f x ∈ U := by
        intro x hx
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [← hf (c • v) x, map_smul, hfv, inner_smul_left, inner_smul_left,
          hx v (Submodule.subset_span (Set.mem_singleton v))]
        simp
      have hgU : ∀ x ∈ U, g x ∈ U := by
        intro x hx
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro y hy
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [← hg (c • v) x, map_smul, hgv, inner_smul_left, inner_smul_left,
          hx v (Submodule.subset_span (Set.mem_singleton v))]
        simp
      let fU : U →ₗ[ℝ] U := f.restrict hfU
      let gU : U →ₗ[ℝ] U := g.restrict hgU
      have hfU_symm : fU.IsSymmetric := fun x y => hf x.1 y.1
      have hgU_symm : gU.IsSymmetric := fun x y => hg x.1 y.1
      have hfgU : fU ∘ₗ gU = gU ∘ₗ fU := by
        ext x; exact congrArg (fun T => T x.1) hfg
      obtain ⟨bU, αU, βU, hbU⟩ :=
        exists_joint_orthonormal_eigenbasis k hU_dim fU gU hfU_symm hgU_symm hfgU
      let vecs : Fin (k + 1) → E := Fin.cons v (fun i => (bU i : E))
      have hvecs_orth : Orthonormal ℝ vecs := by
        rw [orthonormal_iff_ite]
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · simp [vecs, hv_norm]
        · simp only [vecs, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
          exact (bU j').2 v (Submodule.subset_span (Set.mem_singleton v))
        · simp only [vecs, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
          rw [real_inner_comm]
          exact (bU i').2 v (Submodule.subset_span (Set.mem_singleton v))
        · simp only [vecs, Fin.cons_succ, Fin.succ_inj]
          exact (orthonormal_iff_ite.mp bU.orthonormal) i' j'
      have hvecs_span : ⊤ ≤ Submodule.span ℝ (Set.range vecs) := by
        intro x _
        let c : ℝ := @inner ℝ E _ v x
        let xU : E := x - c • v
        have hxU : xU ∈ U := by
          rw [Submodule.mem_orthogonal]
          intro y hy
          obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [inner_smul_left, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
            hv_norm]
          dsimp only [c]; ring
        have hdecomp : x = c • v + xU := by simp [xU]
        rw [hdecomp]
        refine Submodule.add_mem _ (Submodule.smul_mem _ c
          (Submodule.subset_span ⟨0, rfl⟩)) ?_
        have hsum : (⟨xU, hxU⟩ : U) = ∑ i : Fin k, (bU.repr ⟨xU, hxU⟩ i) • bU i :=
          (bU.sum_repr ⟨xU, hxU⟩).symm
        have hsumE : xU = ∑ i : Fin k, (bU.repr ⟨xU, hxU⟩ i) • (bU i : E) := by
          have := congrArg Subtype.val hsum
          simpa using this
        rw [hsumE]
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i.succ, rfl⟩)
      let b : OrthonormalBasis (Fin (k + 1)) ℝ E :=
        OrthonormalBasis.mk hvecs_orth hvecs_span
      refine ⟨b, Fin.cons α₀ αU, Fin.cons β₀ βU, fun i => ?_⟩
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [b, OrthonormalBasis.coe_mk, vecs, hfv, hgv]
      · simp only [b, OrthonormalBasis.coe_mk, vecs, Fin.cons_succ]
        exact ⟨congrArg Subtype.val (hbU i').1, congrArg Subtype.val (hbU i').2⟩

/-- Real orthogonal diagonalization of a 4×4 complex symmetric unitary matrix `S` with `det S = 1`. -/
private lemma real_orth_diag_symm_unitary (S : Matrix (Fin 4) (Fin 4) ℂ)
    (hS_symm : Sᵀ = S) (hS_u : S ∈ Matrix.unitaryGroup (Fin 4) ℂ) :
    ∃ (O : Matrix (Fin 4) (Fin 4) ℝ) (lam : Fin 4 → ℂ),
      Oᵀ * O = 1 ∧ O.det = 1 ∧
      (∀ i, ‖lam i‖ = 1) ∧
      S = (O.map Complex.ofReal)ᵀ * Matrix.diagonal lam * (O.map Complex.ofReal) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (S i j).re
  let B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (S i j).im
  have hS_decomp : S = A.map Complex.ofReal + Complex.I • B.map Complex.ofReal := by
    ext i j
    simp [A, B, Complex.re_add_im, mul_comm Complex.I]
  have hA_symm : Aᵀ = A := by
    ext i j; have := congrFun (congrFun hS_symm i) j
    simpa [A] using congrArg Complex.re this
  have hB_symm : Bᵀ = B := by
    ext i j; have := congrFun (congrFun hS_symm i) j
    simpa [B] using congrArg Complex.im this
  have hAB_comm : A * B = B * A := by
    have hSu : Sᴴ * S = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_u
    have hSconj : Sᴴ = A.map Complex.ofReal - Complex.I • B.map Complex.ofReal := by
      ext i j
      have hsym := congrFun (congrFun hS_symm i) j
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
        smul_eq_mul, A, B, Matrix.of_apply, Complex.star_def]
      have hre : (S j i).re = (S i j).re := congrArg Complex.re hsym
      have him : (S j i).im = (S i j).im := congrArg Complex.im hsym
      apply Complex.ext <;> simp [hre, him]
    have h1 := congrArg (fun M => Matrix.of fun i j => (M i j).im) hSu
    have him0 : ∀ i j, ((Sᴴ * S) i j).im = (A * B - B * A) i j := by
      intro i j
      rw [hSconj, hS_decomp]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply,
        Matrix.smul_apply, smul_eq_mul, Complex.im_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Complex.mul_im, Complex.mul_re]
      ring
    ext i j
    have h0 : ((1 : Matrix (Fin 4) (Fin 4) ℂ) i j).im = 0 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hij := congrFun (congrFun h1 i) j
    simp only [Matrix.of_apply, him0, h0] at hij
    exact sub_eq_zero.mp hij
  let e : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  let f : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    e.symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ e.toLinearMap
  let g : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    e.symm.toLinearMap ∘ₗ B.mulVecLin ∘ₗ e.toLinearMap
  have hf_app : ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
      (f x).ofLp i = ∑ j : Fin 4, A i j * x.ofLp j := fun _ _ => rfl
  have hg_app : ∀ (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4),
      (g x).ofLp i = ∑ j : Fin 4, B i j * x.ofLp j := fun _ _ => rfl
  have hf_symm : f.IsSymmetric := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hf_app]
    have hsum : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ),
        ∑ i : Fin 4, y.ofLp i * (∑ j : Fin 4, M i j * x.ofLp j) =
        ∑ j : Fin 4, (∑ i : Fin 4, Mᵀ j i * y.ofLp i) * x.ofLp j := by
      intro M
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.transpose_apply]; ring
    rw [hsum A, hA_symm]
  have hg_symm : g.IsSymmetric := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hg_app]
    have hsum : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ),
        ∑ i : Fin 4, y.ofLp i * (∑ j : Fin 4, M i j * x.ofLp j) =
        ∑ j : Fin 4, (∑ i : Fin 4, Mᵀ j i * y.ofLp i) * x.ofLp j := by
      intro M
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.transpose_apply]; ring
    rw [hsum B, hB_symm]
  have hfg : f ∘ₗ g = g ∘ₗ f := by
    ext x i
    change (A *ᵥ (B *ᵥ x.ofLp)) i = (B *ᵥ (A *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB_comm]
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, α, β, hb⟩ := exists_joint_orthonormal_eigenbasis 4 hdim f g hf_symm hg_symm hfg
  let Q0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => b j i
  have hQ0_orth : Q0ᵀ * Q0 = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Q0, Matrix.of_apply, Matrix.one_apply]
    have := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at this
    simpa [dotProduct, mul_comm] using this
  have hQ0_det_sq : Q0.det ^ 2 = 1 := by
    have h := congrArg Matrix.det hQ0_orth
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [sq Q0.det]
  let sgn : Fin 4 → ℝ := fun j => if j = 0 ∧ Q0.det = -1 then -1 else 1
  let Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => sgn j * Q0 i j
  have hQ_eq : Q = Q0 * Matrix.diagonal sgn := by
    ext i j; simp [Q, Matrix.mul_diagonal, mul_comm]
  have hQ_orth : Qᵀ * Q = 1 := by
    rw [hQ_eq, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q0ᵀ, hQ0_orth, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, sgn]; split_ifs <;> norm_num
    · simp [hij]
  have hQ_det : Q.det = 1 := by
    rw [hQ_eq, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four]
    have hcases : Q0.det = 1 ∨ Q0.det = -1 := sq_eq_one_iff.mp hQ0_det_sq
    rcases hcases with h1 | h1 <;> simp [sgn, h1] <;> norm_num
  let O : Matrix (Fin 4) (Fin 4) ℝ := Qᵀ
  have hO_orth : Oᵀ * O = 1 := by
    dsimp only [O]; rw [Matrix.transpose_transpose]
    exact mat_mul_eq_one_comm hQ_orth
  have hO_det : O.det = 1 := by simp [O, hQ_det]
  have hAQ : A * Q = Q * Matrix.diagonal α := by
    ext i j
    have hfj : ∑ k : Fin 4, A i k * (b j).ofLp k = α j * (b j).ofLp i := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp i) (hb j).1
      simpa [hf_app] using h
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Q, Q0, Matrix.of_apply]
    calc ∑ k : Fin 4, A i k * (sgn j * (b j).ofLp k)
        = sgn j * ∑ k : Fin 4, A i k * (b j).ofLp k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = sgn j * (α j * (b j).ofLp i) := by rw [hfj]
      _ = sgn j * (b j).ofLp i * α j := by ring
  have hBQ : B * Q = Q * Matrix.diagonal β := by
    ext i j
    have hgj : ∑ k : Fin 4, B i k * (b j).ofLp k = β j * (b j).ofLp i := by
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v.ofLp i) (hb j).2
      simpa [hg_app] using h
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Q, Q0, Matrix.of_apply]
    calc ∑ k : Fin 4, B i k * (sgn j * (b j).ofLp k)
        = sgn j * ∑ k : Fin 4, B i k * (b j).ofLp k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = sgn j * (β j * (b j).ofLp i) := by rw [hgj]
      _ = sgn j * (b j).ofLp i * β j := by ring
  let lam : Fin 4 → ℂ := fun j => (α j : ℂ) + Complex.I * (β j : ℂ)
  have hSQ : S * Q.map Complex.ofReal = Q.map Complex.ofReal * Matrix.diagonal lam := by
    rw [hS_decomp, Matrix.add_mul, Matrix.smul_mul, ← map_ofReal_mul, ← map_ofReal_mul,
      hAQ, hBQ, map_ofReal_mul, map_ofReal_mul, ← Matrix.mul_smul, ← Matrix.mul_add]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij, lam]
  have hQ_mul_Qt : Q.map Complex.ofReal * (Q.map Complex.ofReal)ᵀ = 1 := by
    have h1 : Q * Qᵀ = 1 := mat_mul_eq_one_comm hQ_orth
    have h2 : (Q.map Complex.ofReal)ᵀ = Qᵀ.map Complex.ofReal := by ext i j; rfl
    rw [h2, ← map_ofReal_mul, h1]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hQt_mul_Q : (Q.map Complex.ofReal)ᵀ * Q.map Complex.ofReal = 1 := by
    have h2 : (Q.map Complex.ofReal)ᵀ = Qᵀ.map Complex.ofReal := by ext i j; rfl
    rw [h2, ← map_ofReal_mul, hQ_orth]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hS_eq : S = (O.map Complex.ofReal)ᵀ * Matrix.diagonal lam * (O.map Complex.ofReal) := by
    have hO_map : O.map Complex.ofReal = (Q.map Complex.ofReal)ᵀ := by ext i j; rfl
    rw [hO_map, Matrix.transpose_transpose]
    calc S = S * (Q.map Complex.ofReal * (Q.map Complex.ofReal)ᵀ) := by rw [hQ_mul_Qt, Matrix.mul_one]
      _ = (S * Q.map Complex.ofReal) * (Q.map Complex.ofReal)ᵀ := by rw [Matrix.mul_assoc]
      _ = Q.map Complex.ofReal * Matrix.diagonal lam * (Q.map Complex.ofReal)ᵀ := by rw [hSQ]
  have hlam_norm : ∀ i, ‖lam i‖ = 1 := by
    have hSu : Sᴴ * S = 1 := Matrix.mem_unitaryGroup_iff'.mp hS_u
    have hQ_star : (Q.map Complex.ofReal)ᴴ = (Q.map Complex.ofReal)ᵀ := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    have hdiag_u : (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam = 1 := by
      calc (Matrix.diagonal lam)ᴴ * Matrix.diagonal lam
          = ((Q.map Complex.ofReal)ᴴ * S * Q.map Complex.ofReal)ᴴ *
              ((Q.map Complex.ofReal)ᴴ * S * Q.map Complex.ofReal) := by
              have hD : (Q.map Complex.ofReal)ᴴ * S * Q.map Complex.ofReal = Matrix.diagonal lam := by
                rw [hQ_star, Matrix.mul_assoc, hSQ, ← Matrix.mul_assoc, hQt_mul_Q, Matrix.one_mul]
              rw [hD]
        _ = (Q.map Complex.ofReal)ᴴ * Sᴴ * (Q.map Complex.ofReal * (Q.map Complex.ofReal)ᴴ) *
              S * Q.map Complex.ofReal := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = (Q.map Complex.ofReal)ᴴ * (Sᴴ * S) * Q.map Complex.ofReal := by
              rw [hQ_star, hQ_mul_Qt, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hSu, Matrix.mul_one, hQ_star, hQt_mul_Q]
    intro i
    have hi := congrFun (congrFun hdiag_u i) i
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, ↓reduceIte, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.normSq_eq_norm_sq] at hi
    have hsq : ‖lam i‖ ^ 2 = 1 := by exact_mod_cast hi
    have hnn : 0 ≤ ‖lam i‖ := norm_nonneg _
    nlinarith
  exact ⟨O, lam, hO_orth, hO_det, hlam_norm, hS_eq⟩

/-! ### Part 3: Surjectivity of `SU(2) × SU(2) → SO(4)` via Magic Basis `magicM` -/

/-- Identify `ℝ⁴` with `ℝ · SU(2) ⊂ M₂(ℂ)` via `x ↦ x₀ I + i (x₁ X + x₂ Y + x₃ Z)`. -/
private def matOfVec (x : Fin 4 → ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | false, false => (x 0 : ℂ) + (x 3 : ℂ) * Complex.I
    | false, true => (x 2 : ℂ) + (x 1 : ℂ) * Complex.I
    | true, false => -(x 2 : ℂ) + (x 1 : ℂ) * Complex.I
    | true, true => (x 0 : ℂ) - (x 3 : ℂ) * Complex.I

private lemma matOfVec_eq_magicM (x : Fin 4 → ℝ) (a b : Bool) :
    matOfVec x a b = ((Real.sqrt 2 : ℝ) : ℂ) * (magicM.mulVec (fun k => (x k : ℂ))) (a, b) := by
  have hne := sqrt2_ne_zero_complex
  cases a <;> cases b <;>
    (simp [matOfVec, magicM, Matrix.mulVec, dotProduct, Fin.sum_univ_four];
     field_simp [hne]; try ring)

private lemma matOfVec_unitary {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i ^ 2 = 1) :
    matOfVec v ∈ Matrix.unitaryGroup Bool ℂ := by
  have hvC : ((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 + (v 3 : ℂ) ^ 2) = 1 := by
    have hv' : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
      simpa [Fin.sum_univ_four] using hv
    exact_mod_cast hv'
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;>
    simp only [matOfVec, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_bool, Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
      Complex.star_def, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  · linear_combination hvC + (-(v 1 : ℂ) ^ 2 - (v 3 : ℂ) ^ 2) * Complex.I_sq
  · ring_nf
  · ring_nf
  · linear_combination hvC + (-(v 1 : ℂ) ^ 2 - (v 3 : ℂ) ^ 2) * Complex.I_sq

/-- Householder reflection across `v^⊥`. -/
private def householder (v : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) - 2 * v i * v j

private lemma householder_symm (v : Fin 4 → ℝ) : (householder v)ᵀ = householder v := by
  ext i j; simp [householder, eq_comm]; ring

private lemma householder_mul_self {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i ^ 2 = 1) :
    householder v * householder v = 1 := by
  ext i j
  simp only [householder, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have h1 : ∀ k : Fin 4,
      ((if i = k then (1 : ℝ) else 0) - 2 * v i * v k) *
      ((if k = j then (1 : ℝ) else 0) - 2 * v k * v j) =
      (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) -
      2 * (if i = k then (1 : ℝ) else 0) * (v k * v j) -
      2 * (v i * v k) * (if k = j then (1 : ℝ) else 0) +
      4 * v i * v j * v k ^ 2 := fun k => by ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hv]
  have hs1 : ∑ k : Fin 4, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) =
      if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hs2 : ∑ k : Fin 4, 2 * (if i = k then (1 : ℝ) else 0) * (v k * v j) = 2 * v i * v j := by
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hs3 : ∑ k : Fin 4, 2 * (v i * v k) * (if k = j then (1 : ℝ) else 0) = 2 * v i * v j := by
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hs1, hs2, hs3]
  ring

private lemma householder_det {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i ^ 2 = 1) :
    (householder v).det = -1 := by
  let A : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ => -2 * v i
  let B : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of fun _ j => v j
  have hH : householder v = 1 + A * B := by
    ext i j
    simp [householder, A, B, Matrix.mul_apply, Matrix.one_apply, sub_eq_add_neg]
  rw [hH, Matrix.det_one_add_mul_comm]
  have hBA : (1 + B * A : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = -1 := by
    simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.mul_apply, A, B,
      Matrix.of_apply]
    have hsum : ∑ k : Fin 4, v k * (-2 * v k) = -2 * ∑ k : Fin 4, v k ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, hv]; ring
  rw [Matrix.det_unique]
  exact hBA

private lemma matOfVec_householder {v : Fin 4 → ℝ} (hv : ∑ i : Fin 4, v i ^ 2 = 1) (x : Fin 4 → ℝ) :
    matOfVec ((householder v).mulVec x) = -(matOfVec v * (matOfVec x)ᴴ * matOfVec v) := by
  have hpol : matOfVec v * (matOfVec x)ᴴ + matOfVec x * (matOfVec v)ᴴ =
      ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) := by
    ext a b
    cases a <;> cases b <;>
      simp only [matOfVec, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fintype.sum_bool,
        Fin.sum_univ_four, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_zero,
        Complex.star_def, map_add, map_sub, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat] <;>
      (ring_nf; try simp only [Complex.I_sq]; try ring)
  have hvv : (matOfVec v)ᴴ * matOfVec v = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (matOfVec_unitary hv)
  have hmul : matOfVec v * (matOfVec x)ᴴ * matOfVec v + matOfVec x =
      ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • matOfVec v := by
    have h := congrArg (fun M => M * matOfVec v) hpol
    simp only [Matrix.add_mul, Matrix.mul_assoc, hvv, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul] at h
    simpa only [Matrix.mul_assoc] using h
  have hlin : matOfVec ((householder v).mulVec x) =
      matOfVec x - ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • matOfVec v := by
    have hvec : ∀ i : Fin 4, ((householder v).mulVec x) i =
        x i - (2 * ∑ k : Fin 4, v k * x k) * v i := by
      intro i
      simp only [Matrix.mulVec, dotProduct, householder, Matrix.of_apply]
      have hsub : ∑ k : Fin 4, ((if i = k then (1 : ℝ) else 0) - 2 * v i * v k) * x k =
          ∑ k : Fin 4, (if i = k then (1 : ℝ) else 0) * x k -
          (2 * ∑ k : Fin 4, v k * x k) * v i := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    ext a b
    cases a <;> cases b <;>
      simp only [matOfVec, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        hvec, Complex.ofReal_sub, Complex.ofReal_mul] <;>
      ring
  rw [hlin]
  exact eq_neg_of_add_eq_zero_left (by
    calc matOfVec x - ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • matOfVec v +
          matOfVec v * (matOfVec x)ᴴ * matOfVec v
        = (matOfVec v * (matOfVec x)ᴴ * matOfVec v + matOfVec x) -
          ((2 * ∑ i : Fin 4, v i * x i : ℝ) : ℂ) • matOfVec v := by abel
      _ = 0 := sub_eq_zero.mpr hmul)

private lemma householder_step (k : Fin 4) (O : Matrix (Fin 4) (Fin 4) ℝ) (hO : Oᵀ * O = 1)
    (hfix : ∀ j : Fin 4, j < k → ∀ i, O i j = if i = j then 1 else 0) :
    ∃ L : List (Fin 4 → ℝ), (∀ v ∈ L, ∑ i : Fin 4, v i ^ 2 = 1) ∧
      let P : Matrix (Fin 4) (Fin 4) ℝ := (L.map householder).prod * O
      Pᵀ * P = 1 ∧ (∀ j : Fin 4, j ≤ k → ∀ i, P i j = if i = j then 1 else 0) := by
  by_cases heq : ∀ i : Fin 4, O i k = if i = k then 1 else 0
  · refine ⟨[], by simp, ?_, fun j hj i => ?_⟩
    · simpa using hO
    · rcases lt_or_eq_of_le hj with hlt | rfl
      · simpa using hfix j hlt i
      · simpa using heq i
  · let w : Fin 4 → ℝ := fun i => O i k - if i = k then 1 else 0
    have hw_ne : ∑ i : Fin 4, w i ^ 2 ≠ 0 := by
      intro h0
      apply heq
      intro i
      have hsq : w i ^ 2 = 0 := by
        have hle := Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
        linarith [sq_nonneg (w i)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hw_pos : 0 < ∑ i : Fin 4, w i ^ 2 :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw_ne.symm
    let nrm : ℝ := Real.sqrt (∑ i : Fin 4, w i ^ 2)
    have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hw_pos
    have hnrm_sq : nrm ^ 2 = ∑ i : Fin 4, w i ^ 2 := Real.sq_sqrt hw_pos.le
    let v : Fin 4 → ℝ := fun i => w i / nrm
    have hv_unit : ∑ i : Fin 4, v i ^ 2 = 1 := by
      simp only [v, div_pow, ← Finset.sum_div, ← hnrm_sq]
      exact div_self (pow_ne_zero 2 hnrm_pos.ne')
    have hOkk_norm : ∑ i : Fin 4, O i k ^ 2 = 1 := by
      have hkk := congrFun (congrFun hO k) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using hkk
    have hw_sq_eq : ∑ i : Fin 4, w i ^ 2 = 2 * (1 - O k k) := by
      have h1 : ∑ i : Fin 4, w i ^ 2 =
          ∑ i : Fin 4, O i k ^ 2 - 2 * ∑ i : Fin 4, O i k * (if i = k then 1 else 0) +
          ∑ i : Fin 4, (if i = k then (1 : ℝ) else 0) ^ 2 := by
        have hterm : ∀ i : Fin 4, w i ^ 2 =
            O i k ^ 2 - 2 * (O i k * (if i = k then 1 else 0)) +
            (if i = k then (1 : ℝ) else 0) ^ 2 := fun i => by dsimp only [w]; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [h1, hOkk_norm]
      have h2 : ∑ i : Fin 4, O i k * (if i = k then (1 : ℝ) else 0) = O k k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ k) h
      have h3 : ∑ i : Fin 4, (if i = k then (1 : ℝ) else 0) ^ 2 = 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [h2, h3]; ring
    have hw_dot_Ok : ∑ i : Fin 4, w i * O i k = 1 - O k k := by
      have h1 : ∑ i : Fin 4, w i * O i k =
          ∑ i : Fin 4, O i k ^ 2 - ∑ i : Fin 4, (if i = k then (1 : ℝ) else 0) * O i k := by
        simp only [w, sub_mul, Finset.sum_sub_distrib, sq]
      rw [h1, hOkk_norm]
      have h2 : ∑ i : Fin 4, (if i = k then (1 : ℝ) else 0) * O i k = O k k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ k) h
      rw [h2]
    refine ⟨[v], by simp [hv_unit], ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [Matrix.transpose_mul, householder_symm, Matrix.mul_assoc,
        ← Matrix.mul_assoc (householder v), householder_mul_self hv_unit, Matrix.one_mul, hO]
    · intro j hj i
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Matrix.mul_apply, householder, Matrix.of_apply]
      rcases lt_or_eq_of_le hj with hlt | hjk
      · have hvj : ∑ m : Fin 4, v m * O m j = 0 := by
          have hjk' : ∑ m : Fin 4, O m k * O m j = 0 := by
            have hkj := congrFun (congrFun hO k) j
            simpa [Matrix.mul_apply, Matrix.transpose_apply, hlt.ne'] using hkj
          have h2 : ∑ m : Fin 4, (if m = k then (1 : ℝ) else 0) * O m j = 0 := by
            rw [Finset.sum_eq_single k]
            · simp [hfix j hlt k, hlt.ne']
            · intro m _ hm; simp [hm]
            · intro h; exact absurd (Finset.mem_univ k) h
          have hwj : ∑ m : Fin 4, w m * O m j = 0 := by
            simp only [w, sub_mul, Finset.sum_sub_distrib, hjk', h2, sub_self]
          calc ∑ m : Fin 4, v m * O m j
              = (∑ m : Fin 4, w m * O m j) / nrm := by
                  simp only [v, div_mul_eq_mul_div, ← Finset.sum_div]
            _ = 0 := by rw [hwj, zero_div]
        calc ∑ m : Fin 4, ((if i = m then (1 : ℝ) else 0) - 2 * v i * v m) * O m j
            = ∑ m : Fin 4, (if i = m then (1 : ℝ) else 0) * O m j -
              2 * v i * ∑ m : Fin 4, v m * O m j := by
                simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          _ = O i j - 2 * v i * 0 := by
                rw [hvj]
                congr 1
                rw [Finset.sum_eq_single i]
                · simp
                · intro m _ hm; simp [Ne.symm hm]
                · intro h; exact absurd (Finset.mem_univ i) h
          _ = if i = j then 1 else 0 := by rw [mul_zero, sub_zero, hfix j hlt i]
      · rw [hjk]
        have hvk : 2 * v i * ∑ m : Fin 4, v m * O m k = w i := by
          have hdot : ∑ m : Fin 4, v m * O m k = (1 - O k k) / nrm := by
            calc ∑ m : Fin 4, v m * O m k
                = (∑ m : Fin 4, w m * O m k) / nrm := by
                    simp only [v, div_mul_eq_mul_div, ← Finset.sum_div]
              _ = (1 - O k k) / nrm := by rw [hw_dot_Ok]
          rw [hdot]
          dsimp only [v]
          have h2 : 2 * (1 - O k k) = nrm ^ 2 := by rw [hnrm_sq, hw_sq_eq]
          have hne' : nrm ≠ 0 := hnrm_pos.ne'
          field_simp [hne']
          rw [← h2]; ring
        calc ∑ m : Fin 4, ((if i = m then (1 : ℝ) else 0) - 2 * v i * v m) * O m k
            = ∑ m : Fin 4, (if i = m then (1 : ℝ) else 0) * O m k -
              2 * v i * ∑ m : Fin 4, v m * O m k := by
                simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          _ = O i k - w i := by
                rw [hvk]
                congr 1
                rw [Finset.sum_eq_single i]
                · simp
                · intro m _ hm; simp [Ne.symm hm]
                · intro h; exact absurd (Finset.mem_univ i) h
          _ = if i = k then 1 else 0 := by simp [w]

private lemma so4_eq_even_householders (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : Oᵀ * O = 1) (hdet : O.det = 1) :
    ∃ L : List (Fin 4 → ℝ), Even L.length ∧ (∀ v ∈ L, ∑ i : Fin 4, v i ^ 2 = 1) ∧
      O = (L.map householder).prod := by
  obtain ⟨L0, hL0u, hP0o, hP0f⟩ := householder_step 0 O hO (fun j hj => by omega)
  let P0 := (L0.map householder).prod * O
  obtain ⟨L1, hL1u, hP1o, hP1f⟩ := householder_step 1 P0 hP0o (fun j hj => hP0f j (by omega))
  let P1 := (L1.map householder).prod * P0
  obtain ⟨L2, hL2u, hP2o, hP2f⟩ := householder_step 2 P1 hP1o (fun j hj => hP1f j (by omega))
  let P2 := (L2.map householder).prod * P1
  obtain ⟨L3, hL3u, _, hP3f⟩ := householder_step 3 P2 hP2o (fun j hj => hP2f j (by omega))
  let Lall : List (Fin 4 → ℝ) := L3 ++ L2 ++ L1 ++ L0
  have hLall_u : ∀ v ∈ Lall, ∑ i : Fin 4, v i ^ 2 = 1 := by
    intro v hv
    simp only [Lall, List.mem_append] at hv
    rcases hv with (((h | h) | h) | h)
    · exact hL3u v h
    · exact hL2u v h
    · exact hL1u v h
    · exact hL0u v h
  have hprod_eq_one : (Lall.map householder).prod * O = 1 := by
    have hP3 : (Lall.map householder).prod * O = (L3.map householder).prod * P2 := by
      simp only [Lall, P2, P1, P0, List.map_append, List.prod_append, Matrix.mul_assoc]
    rw [hP3]
    ext i j
    exact hP3f j (by omega) i
  have hinv : ∀ (L : List (Fin 4 → ℝ)), (∀ v ∈ L, ∑ i : Fin 4, v i ^ 2 = 1) →
      (L.reverse.map householder).prod * (L.map householder).prod = 1 := by
    intro L hL
    induction L with
    | nil => simp
    | cons v vs ih =>
        have hv : ∑ i : Fin 4, v i ^ 2 = 1 := hL v (by simp)
        have hvs : ∀ u ∈ vs, ∑ i : Fin 4, u i ^ 2 = 1 := fun u hu => hL u (by simp [hu])
        simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one]
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (householder v), householder_mul_self hv,
          Matrix.one_mul]
        exact ih hvs
  have hO_eq : O = (Lall.reverse.map householder).prod := by
    calc O = 1 * O := (Matrix.one_mul O).symm
      _ = ((Lall.reverse.map householder).prod * (Lall.map householder).prod) * O := by
            rw [hinv Lall hLall_u]
      _ = (Lall.reverse.map householder).prod * ((Lall.map householder).prod * O) := by
            rw [Matrix.mul_assoc]
      _ = (Lall.reverse.map householder).prod := by rw [hprod_eq_one, Matrix.mul_one]
  have hdet_prod : ∀ (L : List (Fin 4 → ℝ)), (∀ v ∈ L, ∑ i : Fin 4, v i ^ 2 = 1) →
      ((L.map householder).prod).det = (-1 : ℝ) ^ L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons v vs ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.det_mul,
          householder_det (hL v (by simp)), ih (fun u hu => hL u (by simp [hu])),
          List.length_cons, pow_succ']
  have hLrev_u : ∀ v ∈ Lall.reverse, ∑ i : Fin 4, v i ^ 2 = 1 := fun v hv =>
    hLall_u v (List.mem_reverse.mp hv)
  have hpow : (-1 : ℝ) ^ Lall.reverse.length = 1 := by
    rw [← hdet_prod Lall.reverse hLrev_u, ← hO_eq, hdet]
  have heven : Even Lall.reverse.length := by
    rcases Nat.even_or_odd Lall.reverse.length with h | ⟨m, hm⟩
    · exact h
    · rw [hm, pow_add, pow_mul] at hpow
      norm_num at hpow
  exact ⟨Lall.reverse, heven, hLrev_u, hO_eq⟩

private lemma so4_eq_magicM_kron (O : Matrix (Fin 4) (Fin 4) ℝ)
    (hO : Oᵀ * O = 1) (hdet : O.det = 1) :
    ∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
      O.map Complex.ofReal = magicMᴴ * (a ⊗ₖ b) * magicM := by
  obtain ⟨L, heven, hLu, hO_eq⟩ := so4_eq_even_householders O hO hdet
  have hpair : ∀ (M : List (Fin 4 → ℝ)), Even M.length →
      (∀ v ∈ M, ∑ i : Fin 4, v i ^ 2 = 1) →
      ∃ A ∈ Matrix.unitaryGroup Bool ℂ, ∃ B ∈ Matrix.unitaryGroup Bool ℂ,
        ∀ x : Fin 4 → ℝ, matOfVec (((M.map householder).prod).mulVec x) = A * matOfVec x * B := by
    intro M
    induction M using List.twoStepInduction with
    | nil =>
        intro _ _
        exact ⟨1, Submonoid.one_mem _, 1, Submonoid.one_mem _, fun x => by simp⟩
    | singleton v =>
        intro hev _
        simp only [List.length_singleton] at hev
        rcases hev with ⟨m, hm⟩
        omega
    | cons_cons u v rest ih =>
        intro hev hMu
        have hu : ∑ i : Fin 4, u i ^ 2 = 1 := hMu u (by simp)
        have hv : ∑ i : Fin 4, v i ^ 2 = 1 := hMu v (by simp)
        have hrest_u : ∀ w ∈ rest, ∑ i : Fin 4, w i ^ 2 = 1 := fun w hw => hMu w (by simp [hw])
        have hrest_ev : Even rest.length := by
          simp only [List.length_cons] at hev
          rcases hev with ⟨m, hm⟩
          exact ⟨m - 1, by omega⟩
        obtain ⟨A', hA', B', hB', hrest⟩ := ih hrest_ev hrest_u
        let U : Matrix Bool Bool ℂ := matOfVec u
        let V : Matrix Bool Bool ℂ := matOfVec v
        have hU : U ∈ Matrix.unitaryGroup Bool ℂ := matOfVec_unitary hu
        have hV : V ∈ Matrix.unitaryGroup Bool ℂ := matOfVec_unitary hv
        have hVstar : Vᴴ ∈ Matrix.unitaryGroup Bool ℂ :=
          Unitary.star_mem hV
        refine ⟨U * Vᴴ * A', Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hVstar) hA',
          B' * (Vᴴ * U), Submonoid.mul_mem _ hB' (Submonoid.mul_mem _ hVstar hU), fun x => ?_⟩
        simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
        rw [matOfVec_householder hu, matOfVec_householder hv, hrest]
        simp only [Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg,
          Matrix.mul_assoc, U, V]
  obtain ⟨A, hA, B, hB, hAB⟩ := hpair L heven hLu
  have hBt : Bᵀ ∈ Matrix.unitaryGroup Bool ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    have hB' : B * Bᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hB
    have htr := congrArg Matrix.transpose hB'
    rw [Matrix.transpose_mul, Matrix.transpose_one] at htr
    have hct : (Bᵀ)ᴴ = Bᴴᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [Matrix.star_eq_conjTranspose, hct]
    exact htr
  refine ⟨A, hA, Bᵀ, hBt, ?_⟩
  have hMO : magicM * O.map Complex.ofReal = (A ⊗ₖ Bᵀ) * magicM := by
    ext ⟨a, b⟩ j
    let e_j : Fin 4 → ℝ := fun i => if i = j then 1 else 0
    have hcol : ∀ k, (O.mulVec e_j) k = O k j := by
      intro k
      simp only [Matrix.mulVec, dotProduct, e_j]
      rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hm; simp [hm]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h1 := hAB e_j
    rw [← hO_eq] at h1
    have h1ab := congrFun (congrFun h1 a) b
    rw [matOfVec_eq_magicM] at h1ab
    have hLHS : (magicM.mulVec (fun k => ((O.mulVec e_j) k : ℂ))) (a, b) =
        (magicM * O.map Complex.ofReal) (a, b) j := by
      simp_rw [hcol]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply]
    have hRHS : (A * matOfVec e_j * B) a b =
        ((Real.sqrt 2 : ℝ) : ℂ) * ((A ⊗ₖ Bᵀ) * magicM) (a, b) j := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
        Fintype.sum_prod_type]
      have hmv : ∀ c d, matOfVec e_j c d = ((Real.sqrt 2 : ℝ) : ℂ) * magicM (c, d) j := by
        intro c d
        rw [matOfVec_eq_magicM]
        congr 1
        simp only [Matrix.mulVec, dotProduct, e_j]
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hm; simp [hm]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [hmv, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      ring
    rw [hLHS, hRHS] at h1ab
    exact mul_left_cancel₀ sqrt2_ne_zero_complex h1ab
  calc O.map Complex.ofReal = 1 * O.map Complex.ofReal := (Matrix.one_mul _).symm
    _ = (magicMᴴ * magicM) * O.map Complex.ofReal := by rw [magicM_conjTranspose_mul]
    _ = magicMᴴ * (magicM * O.map Complex.ofReal) := by rw [Matrix.mul_assoc]
    _ = magicMᴴ * ((A ⊗ₖ Bᵀ) * magicM) := by rw [hMO]
    _ = magicMᴴ * (A ⊗ₖ Bᵀ) * magicM := by rw [Matrix.mul_assoc]

/-! ### Part 4: Connecting `diag(e^{iφ}, e^{iψ}, e^{-iψ}, e^{-iφ})` to `CNOT (R_y ⊗ R_y) CNOT` -/

private noncomputable def u1 : Matrix Bool Bool ℂ := phaseS * hadamard

private lemma u1_mem_unitaryGroup : u1 ∈ Matrix.unitaryGroup Bool ℂ := by
  have h2i := sqrt2_inv_sq_complex
  have h2m := sqrt2_inv_mul_self
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;>
    simp only [u1, phaseS, hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fintype.sum_bool, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, Bool.false_and, Bool.true_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add,
      Complex.star_def, map_inv₀, map_mul, map_neg, map_one, Complex.conj_ofReal, Complex.conj_I] <;>
    (ring_nf; try simp only [h2i, h2m, Complex.I_sq]; try ring)

private def matIY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => match a, b with
    | false, true => 1
    | true, false => -1
    | _, _ => 0

private lemma ry_eq_add_matIY (θ : ℝ) :
    ry θ = ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) +
      ((Real.sin (θ / 2) : ℝ) : ℂ) • matIY := by
  ext a b; cases a <;> cases b <;> simp [ry, matIY]

private def dXX_diag : Fin 4 → ℂ := fun i => match i.val with | 0 => 1 | 1 => 1 | _ => -1
private def dYY_diag : Fin 4 → ℂ := fun i => match i.val with | 0 => -1 | 1 => 1 | 2 => -1 | _ => 1

private lemma magicM_conj_XX :
    magicMᴴ * (pauliX ⊗ₖ pauliX) * magicM = Matrix.diagonal dXX_diag := by
  have hmul : (pauliX ⊗ₖ pauliX) * magicM = magicM * Matrix.diagonal dXX_diag := by
    ext ⟨a, b⟩ j
    cases a <;> cases b <;> fin_cases j <;>
      (simp [magicM, pauliX, dXX_diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_four]; try ring)
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, magicM_conjTranspose_mul, Matrix.one_mul]

private lemma magicM_conj_YY :
    magicMᴴ * (pauliY ⊗ₖ pauliY) * magicM = Matrix.diagonal dYY_diag := by
  have hmul : (pauliY ⊗ₖ pauliY) * magicM = magicM * Matrix.diagonal dYY_diag := by
    ext ⟨a, b⟩ j
    cases a <;> cases b <;> fin_cases j <;>
      (simp [magicM, pauliY, dYY_diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_four]; try ring)
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, magicM_conjTranspose_mul, Matrix.one_mul]

private lemma magicM_cnot_ry_ry_cnot (θ₁ θ₂ : ℝ) :
    magicMᴴ * ((u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot *
      (u1ᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ))) * magicM =
    Matrix.diagonal ![
      Complex.exp (((θ₁ - θ₂) / 2 : ℝ) * Complex.I),
      Complex.exp (((θ₁ + θ₂) / 2 : ℝ) * Complex.I),
      Complex.exp ((-((θ₁ + θ₂) / 2) : ℝ) * Complex.I),
      Complex.exp ((-((θ₁ - θ₂) / 2) : ℝ) * Complex.I)] := by
  have h2i := sqrt2_inv_sq_complex
  have h2m := sqrt2_inv_mul_self
  have hc_sub : ((Real.cos ((θ₁ - θ₂) / 2) : ℝ) : ℂ) =
      ((Real.cos (θ₁ / 2) : ℝ) : ℂ) * ((Real.cos (θ₂ / 2) : ℝ) : ℂ) +
      ((Real.sin (θ₁ / 2) : ℝ) : ℂ) * ((Real.sin (θ₂ / 2) : ℝ) : ℂ) := by
    rw [sub_div, Real.cos_sub]; push_cast; ring
  have hs_sub : ((Real.sin ((θ₁ - θ₂) / 2) : ℝ) : ℂ) =
      ((Real.sin (θ₁ / 2) : ℝ) : ℂ) * ((Real.cos (θ₂ / 2) : ℝ) : ℂ) -
      ((Real.cos (θ₁ / 2) : ℝ) : ℂ) * ((Real.sin (θ₂ / 2) : ℝ) : ℂ) := by
    rw [sub_div, Real.sin_sub]; push_cast; ring
  have hc_add : ((Real.cos ((θ₁ + θ₂) / 2) : ℝ) : ℂ) =
      ((Real.cos (θ₁ / 2) : ℝ) : ℂ) * ((Real.cos (θ₂ / 2) : ℝ) : ℂ) -
      ((Real.sin (θ₁ / 2) : ℝ) : ℂ) * ((Real.sin (θ₂ / 2) : ℝ) : ℂ) := by
    rw [add_div, Real.cos_add]; push_cast; ring
  have hs_add : ((Real.sin ((θ₁ + θ₂) / 2) : ℝ) : ℂ) =
      ((Real.sin (θ₁ / 2) : ℝ) : ℂ) * ((Real.cos (θ₂ / 2) : ℝ) : ℂ) +
      ((Real.cos (θ₁ / 2) : ℝ) : ℂ) * ((Real.sin (θ₂ / 2) : ℝ) : ℂ) := by
    rw [add_div, Real.sin_add]; push_cast; ring
  have hU1_u1h : u1 * u1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp u1_mem_unitaryGroup
  have hconj1 : (u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot * (matIY ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
      cnot * (u1ᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) = Complex.I • (pauliX ⊗ₖ pauliX) := by
    have hc1 : cnot * (matIY ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot = matIY ⊗ₖ pauliX := by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [cnot, matIY, pauliX, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    have hu1Y : u1 * matIY * u1ᴴ = Complex.I • pauliX := by
      ext a b
      cases a <;> cases b <;>
        simp only [u1, phaseS, hadamard, matIY, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_bool,
          Bool.false_eq_true, Bool.true_eq_false, Bool.false_and, Bool.true_and, ↓reduceIte,
          mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, map_inv₀, map_mul, map_neg,
          map_one, Complex.conj_ofReal, Complex.conj_I] <;>
        (ring_nf; try simp only [h2i, h2m, Complex.I_sq]; try ring)
    calc (u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot * (matIY ⊗ₖ 1) * cnot * (u1ᴴ ⊗ₖ 1)
        = (u1 ⊗ₖ 1) * (cnot * (matIY ⊗ₖ 1) * cnot) * (u1ᴴ ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
      _ = (u1 ⊗ₖ 1) * (matIY ⊗ₖ pauliX) * (u1ᴴ ⊗ₖ 1) := by rw [hc1]
      _ = (u1 * matIY * u1ᴴ) ⊗ₖ (1 * pauliX * 1) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = Complex.I • (pauliX ⊗ₖ pauliX) := by
            rw [hu1Y, Matrix.one_mul, Matrix.mul_one, Matrix.smul_kronecker]
  have hconj2 : (u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot * ((1 : Matrix Bool Bool ℂ) ⊗ₖ matIY) *
      cnot * (u1ᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) = Complex.I • (pauliY ⊗ₖ pauliY) := by
    have hc2 : cnot * ((1 : Matrix Bool Bool ℂ) ⊗ₖ matIY) * cnot = pauliZ ⊗ₖ matIY := by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [cnot, matIY, pauliZ, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    have hu1Z : u1 * pauliZ * u1ᴴ = pauliY := by
      ext a b
      cases a <;> cases b <;>
        simp only [u1, phaseS, hadamard, pauliZ, pauliY, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Fintype.sum_bool,
          Bool.false_eq_true, Bool.true_eq_false, Bool.false_and, Bool.true_and, ↓reduceIte,
          mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, map_inv₀, map_mul, map_neg,
          map_one, Complex.conj_ofReal, Complex.conj_I] <;>
        (ring_nf; try simp only [h2i, h2m, Complex.I_sq]; try ring)
    have hIY : matIY = Complex.I • pauliY := by
      ext a b; cases a <;> cases b <;> simp [matIY, pauliY]
    calc (u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot * (1 ⊗ₖ matIY) * cnot * (u1ᴴ ⊗ₖ 1)
        = (u1 ⊗ₖ 1) * (cnot * (1 ⊗ₖ matIY) * cnot) * (u1ᴴ ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
      _ = (u1 ⊗ₖ 1) * (pauliZ ⊗ₖ matIY) * (u1ᴴ ⊗ₖ 1) := by rw [hc2]
      _ = (u1 * pauliZ * u1ᴴ) ⊗ₖ (1 * matIY * 1) := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      _ = Complex.I • (pauliY ⊗ₖ pauliY) := by
            rw [hu1Z, Matrix.one_mul, Matrix.mul_one, hIY, Matrix.kronecker_smul]
  have hQinv : (u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot *
      (cnot * (u1ᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ))) = 1 := by
    have hc2 : cnot * cnot = 1 := by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type]
    calc (u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot * (cnot * (u1ᴴ ⊗ₖ 1))
        = (u1 ⊗ₖ 1) * (cnot * cnot) * (u1ᴴ ⊗ₖ 1) := by simp only [Matrix.mul_assoc]
      _ = (u1 * u1ᴴ) ⊗ₖ (1 * 1) := by rw [hc2, Matrix.mul_one, ← Matrix.mul_kronecker_mul]
      _ = 1 := by rw [hU1_u1h, Matrix.mul_one, Matrix.one_kronecker_one]
  have hinner :
      (u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot *
        (u1ᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      (((Real.cos (θ₁ / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
        (((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I) • (pauliX ⊗ₖ pauliX)) *
      (((Real.cos (θ₂ / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
        (((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I) • (pauliY ⊗ₖ pauliY)) := by
    have hfact : ry θ₁ ⊗ₖ ry θ₂ = (ry θ₁ ⊗ₖ 1) * (1 ⊗ₖ ry θ₂) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    let Q : Matrix (Bool × Bool) (Bool × Bool) ℂ := (u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot
    let Qi : Matrix (Bool × Bool) (Bool × Bool) ℂ := cnot * (u1ᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ))
    have hQQi : Q * Qi = 1 := hQinv
    have hQiQ : Qi * Q = 1 := mat_mul_eq_one_comm hQQi
    have h1 : Q * (ry θ₁ ⊗ₖ 1) * Qi =
        ((Real.cos (θ₁ / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
        (((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I) • (pauliX ⊗ₖ pauliX) := by
      rw [ry_eq_add_matIY θ₁, Matrix.add_kronecker, Matrix.smul_kronecker, Matrix.smul_kronecker,
        Matrix.one_kronecker_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQi]
      have hQ1 : Q * (matIY ⊗ₖ (1 : Matrix Bool Bool ℂ)) * Qi = Complex.I • (pauliX ⊗ₖ pauliX) := by
        simpa only [Q, Qi, Matrix.mul_assoc] using hconj1
      rw [hQ1, smul_smul]
    have h2 : Q * (1 ⊗ₖ ry θ₂) * Qi =
        ((Real.cos (θ₂ / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
        (((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I) • (pauliY ⊗ₖ pauliY) := by
      rw [ry_eq_add_matIY θ₂, Matrix.kronecker_add, Matrix.kronecker_smul, Matrix.kronecker_smul,
        Matrix.one_kronecker_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQi]
      have hQ2 : Q * ((1 : Matrix Bool Bool ℂ) ⊗ₖ matIY) * Qi = Complex.I • (pauliY ⊗ₖ pauliY) := by
        simpa only [Q, Qi, Matrix.mul_assoc] using hconj2
      rw [hQ2, smul_smul]
    calc (u1 ⊗ₖ 1) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot * (u1ᴴ ⊗ₖ 1)
        = Q * ((ry θ₁ ⊗ₖ 1) * (1 ⊗ₖ ry θ₂)) * Qi := by
            rw [hfact]; simp only [Q, Qi, Matrix.mul_assoc]
      _ = (Q * (ry θ₁ ⊗ₖ 1)) * (Qi * Q) * ((1 ⊗ₖ ry θ₂) * Qi) := by
            rw [hQiQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Q * (ry θ₁ ⊗ₖ 1) * Qi) * (Q * (1 ⊗ₖ ry θ₂) * Qi) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h2]
  rw [hinner]
  let dXX : Fin 4 → ℂ := dXX_diag
  let dYY : Fin 4 → ℂ := dYY_diag
  have hXX : magicMᴴ * (pauliX ⊗ₖ pauliX) * magicM = Matrix.diagonal dXX := magicM_conj_XX
  have hYY : magicMᴴ * (pauliY ⊗ₖ pauliY) * magicM = Matrix.diagonal dYY := magicM_conj_YY
  have hdiag1 :
      ((Real.cos (θ₁ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I) • Matrix.diagonal dXX =
      Matrix.diagonal (fun i => ((Real.cos (θ₁ / 2) : ℝ) : ℂ) +
        ((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I * dXX i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag2 :
      ((Real.cos (θ₂ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
        (((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I) • Matrix.diagonal dYY =
      Matrix.diagonal (fun i => ((Real.cos (θ₂ / 2) : ℝ) : ℂ) +
        ((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I * dYY i) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  calc magicMᴴ *
        ((((Real.cos (θ₁ / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
          (((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I) • (pauliX ⊗ₖ pauliX)) *
        (((Real.cos (θ₂ / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
          (((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I) • (pauliY ⊗ₖ pauliY))) * magicM
      = (magicMᴴ * (((Real.cos (θ₁ / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
          (((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I) • (pauliX ⊗ₖ pauliX)) * magicM) *
        (magicMᴴ * (((Real.cos (θ₂ / 2) : ℝ) : ℂ) • (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) +
          (((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I) • (pauliY ⊗ₖ pauliY)) * magicM) := by
          have hM_prod : ∀ X Y : Matrix (Bool × Bool) (Bool × Bool) ℂ,
              magicMᴴ * (X * Y) * magicM = (magicMᴴ * X * magicM) * (magicMᴴ * Y * magicM) := by
            intro X Y
            calc magicMᴴ * (X * Y) * magicM
                = magicMᴴ * (X * ((magicM * magicMᴴ) * Y)) * magicM := by
                    rw [magicM_mul_conjTranspose, Matrix.one_mul]
              _ = _ := by simp only [Matrix.mul_assoc]
          exact hM_prod _ _
    _ = (((Real.cos (θ₁ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
          (((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I) • Matrix.diagonal dXX) *
        (((Real.cos (θ₂ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
          (((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I) • Matrix.diagonal dYY) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, magicM_conjTranspose_mul, hXX, hYY]
    _ = Matrix.diagonal ![
          Complex.exp (((θ₁ - θ₂) / 2 : ℝ) * Complex.I),
          Complex.exp (((θ₁ + θ₂) / 2 : ℝ) * Complex.I),
          Complex.exp ((-((θ₁ + θ₂) / 2) : ℝ) * Complex.I),
          Complex.exp ((-((θ₁ - θ₂) / 2) : ℝ) * Complex.I)] := by
          rw [hdiag1, hdiag2, Matrix.diagonal_mul_diagonal]
          congr 1
          funext i
          fin_cases i
          · change (((Real.cos (θ₁ / 2) : ℝ) : ℂ) + ((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I * 1) *
              (((Real.cos (θ₂ / 2) : ℝ) : ℂ) + ((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I * (-1)) =
              Complex.exp (((θ₁ - θ₂) / 2 : ℝ) * Complex.I)
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc_sub, hs_sub]
            ring_nf; simp only [Complex.I_sq]; ring
          · change (((Real.cos (θ₁ / 2) : ℝ) : ℂ) + ((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I * 1) *
              (((Real.cos (θ₂ / 2) : ℝ) : ℂ) + ((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I * 1) =
              Complex.exp (((θ₁ + θ₂) / 2 : ℝ) * Complex.I)
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc_add, hs_add]
            ring_nf; simp only [Complex.I_sq]; ring
          · change (((Real.cos (θ₁ / 2) : ℝ) : ℂ) + ((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I * (-1)) *
              (((Real.cos (θ₂ / 2) : ℝ) : ℂ) + ((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I * (-1)) =
              Complex.exp ((-((θ₁ + θ₂) / 2) : ℝ) * Complex.I)
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, hc_add, hs_add]
            ring_nf; simp only [Complex.I_sq]; ring
          · change (((Real.cos (θ₁ / 2) : ℝ) : ℂ) + ((Real.sin (θ₁ / 2) : ℝ) : ℂ) * Complex.I * (-1)) *
              (((Real.cos (θ₂ / 2) : ℝ) : ℂ) + ((Real.sin (θ₂ / 2) : ℝ) : ℂ) * Complex.I * 1) =
              Complex.exp ((-((θ₁ - θ₂) / 2) : ℝ) * Complex.I)
            rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, hc_sub, hs_sub]
            ring_nf; simp only [Complex.I_sq]; ring

/-! ### Part 5: Pairing eigenvalues when `∏ λ = 1` and `(∑ λ).im = 0` -/

private lemma unit_complex_four_pairing (lam : Fin 4 → ℂ)
    (hnorm : ∀ i, ‖lam i‖ = 1)
    (hprod : lam 0 * lam 1 * lam 2 * lam 3 = 1)
    (him : (lam 0 + lam 1 + lam 2 + lam 3).im = 0) :
    (lam 0 * lam 3 = 1 ∧ lam 1 * lam 2 = 1) ∨
    (lam 0 * lam 1 = 1 ∧ lam 2 * lam 3 = 1) ∨
    (lam 0 * lam 2 = 1 ∧ lam 1 * lam 3 = 1) := by
  have hstar : ∀ i, star (lam i) * lam i = 1 := fun i => by
    rw [Complex.star_def, Complex.conj_mul', hnorm i]; simp
  have hne : ∀ i, lam i ≠ 0 := fun i h => by
    have := hnorm i; rw [h, norm_zero] at this; norm_num at this
  have hconj_eq_inv : ∀ i, star (lam i) = (lam i)⁻¹ := fun i =>
    mul_right_cancel₀ (hne i) (by rw [hstar i, inv_mul_cancel₀ (hne i)])
  have hreal : star (lam 0 + lam 1 + lam 2 + lam 3) = lam 0 + lam 1 + lam 2 + lam 3 := by
    apply Complex.ext
    · simp
    · simp only [Complex.star_def, Complex.conj_im, him, neg_zero]
  have hsum_inv : (lam 0)⁻¹ + (lam 1)⁻¹ + (lam 2)⁻¹ + (lam 3)⁻¹ = lam 0 + lam 1 + lam 2 + lam 3 := by
    have h1 : star (lam 0 + lam 1 + lam 2 + lam 3) =
        (lam 0)⁻¹ + (lam 1)⁻¹ + (lam 2)⁻¹ + (lam 3)⁻¹ := by
      simp only [star_add, hconj_eq_inv]
    rw [← h1, hreal]
  have hfact : (lam 0 * lam 1 - 1) * (lam 0 * lam 2 - 1) * (lam 0 * lam 3 - 1) = 0 := by
    have h123 : lam 1 * lam 2 * lam 3 = (lam 0)⁻¹ :=
      mul_left_cancel₀ (hne 0) (by rw [mul_inv_cancel₀ (hne 0)]; linear_combination hprod)
    have h12 : lam 0 * lam 1 * lam 2 = (lam 3)⁻¹ :=
      mul_right_cancel₀ (hne 3) (by rw [inv_mul_cancel₀ (hne 3)]; exact hprod)
    have h13 : lam 0 * lam 1 * lam 3 = (lam 2)⁻¹ :=
      mul_right_cancel₀ (hne 2) (by rw [inv_mul_cancel₀ (hne 2)]; linear_combination hprod)
    have h23 : lam 0 * lam 2 * lam 3 = (lam 1)⁻¹ :=
      mul_right_cancel₀ (hne 1) (by rw [inv_mul_cancel₀ (hne 1)]; linear_combination hprod)
    have hexp : (lam 0 * lam 1 - 1) * (lam 0 * lam 2 - 1) * (lam 0 * lam 3 - 1) =
        lam 0 * ((lam 0 + lam 1 + lam 2 + lam 3) -
          ((lam 0)⁻¹ + (lam 1)⁻¹ + (lam 2)⁻¹ + (lam 3)⁻¹)) := by
      have h00 : lam 0 * (lam 0)⁻¹ = 1 := mul_inv_cancel₀ (hne 0)
      linear_combination
        lam 0 ^ 3 * h123 - lam 0 * (h12 + h13 + h23) + (lam 0 ^ 2 + 1) * h00
    rw [hexp, hsum_inv, sub_self, mul_zero]
  rcases mul_eq_zero.mp hfact with h012 | h03
  · rcases mul_eq_zero.mp h012 with h01 | h02
    · have h01' : lam 0 * lam 1 = 1 := sub_eq_zero.mp h01
      right; left
      exact ⟨h01', by linear_combination hprod - h01' * (lam 2 * lam 3)⟩
    · have h02' : lam 0 * lam 2 = 1 := sub_eq_zero.mp h02
      right; right
      exact ⟨h02', by linear_combination hprod - h02' * (lam 1 * lam 3)⟩
  · have h03' : lam 0 * lam 3 = 1 := sub_eq_zero.mp h03
    left
    exact ⟨h03', by linear_combination hprod - h03' * (lam 1 * lam 2)⟩

private def permMat (σ : Equiv.Perm (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private lemma permMat_orth (σ : Equiv.Perm (Fin 4)) :
    (permMat σ)ᵀ * permMat σ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp [σ.injective.eq_iff]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ (σ i)) h

private lemma permMat_det (σ : Equiv.Perm (Fin 4)) :
    (permMat σ).det = (Equiv.Perm.sign σ : ℝ) := by
  have h : permMat σ = (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id σ := by
    ext i j; simp [permMat, Matrix.one_apply]
  rw [h, Matrix.det_permute', Matrix.det_one, mul_one]

private lemma permMat_conj_diag (σ : Equiv.Perm (Fin 4)) (lam : Fin 4 → ℂ) :
    ((permMat σ).map Complex.ofReal)ᵀ * Matrix.diagonal lam * (permMat σ).map Complex.ofReal =
      Matrix.diagonal (lam ∘ σ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, permMat, Matrix.of_apply,
    Matrix.diagonal_apply, Function.comp_apply]
  rw [Finset.sum_eq_single (σ j)]
  · rw [Finset.sum_eq_single (σ j)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : σ j ≠ σ i := fun h => hij (σ.injective h.symm)
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ (σ j)) h
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ (σ j)) h

private lemma exists_even_perm_pairing (lam : Fin 4 → ℂ)
    (hnorm : ∀ i, ‖lam i‖ = 1)
    (hprod : lam 0 * lam 1 * lam 2 * lam 3 = 1)
    (him : (lam 0 + lam 1 + lam 2 + lam 3).im = 0) :
    ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (lam' : Fin 4 → ℂ),
      Pᵀ * P = 1 ∧ P.det = 1 ∧
      (∀ i, ‖lam' i‖ = 1) ∧
      lam' 0 * lam' 3 = 1 ∧ lam' 1 * lam' 2 = 1 ∧
      Matrix.diagonal lam =
        (P.map Complex.ofReal) * Matrix.diagonal lam' * (P.map Complex.ofReal)ᵀ := by
  rcases unit_complex_four_pairing lam hnorm hprod him with ⟨h03, h12⟩ | ⟨h01, h23⟩ | ⟨h02, h13⟩
  · refine ⟨1, lam, by simp, by simp, hnorm, h03, h12, by simp⟩
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 1 2
    have hσ0 : σ 0 = 0 := by decide
    have hσ1 : σ 1 = 2 := by decide
    have hσ2 : σ 2 = 3 := by decide
    have hσ3 : σ 3 = 1 := by decide
    have hdetP : (permMat σ).det = 1 := by
      rw [permMat_det]
      simp [σ, Equiv.Perm.sign_swap]
    have hPmul : (permMat σ).map Complex.ofReal * ((permMat σ).map Complex.ofReal)ᵀ = 1 := by
      have h1 : permMat σ * (permMat σ)ᵀ = 1 := mat_mul_eq_one_comm (permMat_orth σ)
      have h2 : ((permMat σ).map Complex.ofReal)ᵀ = (permMat σ)ᵀ.map Complex.ofReal := by ext i j; rfl
      rw [h2, ← map_ofReal_mul, h1]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    refine ⟨permMat σ, lam ∘ σ, permMat_orth σ, hdetP, fun i => hnorm (σ i), ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, hσ0, hσ3, h01]
    · simp only [Function.comp_apply, hσ1, hσ2, h23]
    · rw [← permMat_conj_diag σ lam]
      calc Matrix.diagonal lam
          = 1 * Matrix.diagonal lam * 1 := by simp
        _ = ((permMat σ).map Complex.ofReal * ((permMat σ).map Complex.ofReal)ᵀ) *
              Matrix.diagonal lam *
              ((permMat σ).map Complex.ofReal * ((permMat σ).map Complex.ofReal)ᵀ) := by
              rw [hPmul]
        _ = _ := by simp only [Matrix.mul_assoc]
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3 * Equiv.swap 1 2
    have hσ0 : σ 0 = 0 := by decide
    have hσ1 : σ 1 = 3 := by decide
    have hσ2 : σ 2 = 1 := by decide
    have hσ3 : σ 3 = 2 := by decide
    have hdetP : (permMat σ).det = 1 := by
      rw [permMat_det]
      simp [σ, Equiv.Perm.sign_swap]
    have hPmul : (permMat σ).map Complex.ofReal * ((permMat σ).map Complex.ofReal)ᵀ = 1 := by
      have h1 : permMat σ * (permMat σ)ᵀ = 1 := mat_mul_eq_one_comm (permMat_orth σ)
      have h2 : ((permMat σ).map Complex.ofReal)ᵀ = (permMat σ)ᵀ.map Complex.ofReal := by ext i j; rfl
      rw [h2, ← map_ofReal_mul, h1]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    refine ⟨permMat σ, lam ∘ σ, permMat_orth σ, hdetP, fun i => hnorm (σ i), ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, hσ0, hσ3, h02]
    · simp only [Function.comp_apply, hσ1, hσ2, mul_comm (lam 3), h13]
    · rw [← permMat_conj_diag σ lam]
      calc Matrix.diagonal lam
          = 1 * Matrix.diagonal lam * 1 := by simp
        _ = ((permMat σ).map Complex.ofReal * ((permMat σ).map Complex.ofReal)ᵀ) *
              Matrix.diagonal lam *
              ((permMat σ).map Complex.ofReal * ((permMat σ).map Complex.ofReal)ᵀ) := by
              rw [hPmul]
        _ = _ := by simp only [Matrix.mul_assoc]

/-! ### Part 6: Putting everything together for Theorem 14 -/

private lemma ry_mem_unitaryGroup (α : ℝ) : ry α ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hcs : ((Real.cos (α / 2) : ℝ) : ℂ) * ((Real.cos (α / 2) : ℝ) : ℂ) +
      ((Real.sin (α / 2) : ℝ) : ℂ) * ((Real.sin (α / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq (α / 2)] :
      Real.cos (α / 2) * Real.cos (α / 2) + Real.sin (α / 2) * Real.sin (α / 2) = 1)
  ext a b
  cases a <;> cases b <;>
    simp only [ry, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_bool,
      Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.star_def,
      Complex.ofReal_neg, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
  · rw [add_comm]; exact hcs
  · ring
  · ring
  · exact hcs

private lemma cnot_mem_unitaryGroup : cnot ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]

private lemma kron_mem_unitaryGroup {a b : Matrix Bool Bool ℂ}
    (ha : a ∈ Matrix.unitaryGroup Bool ℂ) (hb : b ∈ Matrix.unitaryGroup Bool ℂ) :
    a ⊗ₖ b ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have ha' : aᴴ * a = 1 := Matrix.mem_unitaryGroup_iff'.mp ha
  have hb' : bᴴ * b = 1 := Matrix.mem_unitaryGroup_iff'.mp hb
  have hct : (a ⊗ₖ b)ᴴ = aᴴ ⊗ₖ bᴴ := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [hct, ← Matrix.mul_kronecker_mul, ha', hb', Matrix.one_kronecker_one]

private lemma diagonal_mem_unitaryGroup {d : Bool × Bool → ℂ} (hd : ∀ p, ‖d p‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext p q
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
      hd p, one_pow, Complex.ofReal_one]
  · simp [hpq]

end SolTwoQubitDiag

theorem solution :
    (∀ U ∈ Matrix.unitaryGroup (Bool × Bool) ℂ,
      ∃ d : Bool × Bool → ℂ, (∀ p, ‖d p‖ = 1) ∧
      ∃ a ∈ Matrix.unitaryGroup Bool ℂ, ∃ b ∈ Matrix.unitaryGroup Bool ℂ,
      ∃ c ∈ Matrix.unitaryGroup Bool ℂ, ∃ e ∈ Matrix.unitaryGroup Bool ℂ, ∃ θ₁ θ₂ : ℝ,
        U = (c ⊗ₖ e) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot * (a ⊗ₖ b) * Matrix.diagonal d) ∧
    (∀ d : Bool × Bool → ℂ, (∀ p, ‖d p‖ = 1) →
      ∀ a ∈ Matrix.unitaryGroup Bool ℂ, ∀ b ∈ Matrix.unitaryGroup Bool ℂ,
      ∀ c ∈ Matrix.unitaryGroup Bool ℂ, ∀ e ∈ Matrix.unitaryGroup Bool ℂ, ∀ θ₁ θ₂ : ℝ,
        (c ⊗ₖ e) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot * (a ⊗ₖ b) * Matrix.diagonal d ∈
          Matrix.unitaryGroup (Bool × Bool) ℂ) := by
  constructor
  · intro U hU
    obtain ⟨d, hd_norm, W, hW_u, hW_det, hUW, htr_im⟩ :=
      SolTwoQubitDiag.choose_diagonal_real_trace U hU
    let W' : Matrix (Fin 4) (Fin 4) ℂ := SolTwoQubitDiag.magicMᴴ * W * SolTwoQubitDiag.magicM
    have hW'_u : W' ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      have hWu : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW_u
      calc W'ᴴ * W'
          = SolTwoQubitDiag.magicMᴴ * Wᴴ *
              (SolTwoQubitDiag.magicM * SolTwoQubitDiag.magicMᴴ) * W *
              SolTwoQubitDiag.magicM := by
              simp only [W', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
                Matrix.mul_assoc]
        _ = SolTwoQubitDiag.magicMᴴ * (Wᴴ * W) * SolTwoQubitDiag.magicM := by
              rw [SolTwoQubitDiag.magicM_mul_conjTranspose, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hWu, Matrix.mul_one, SolTwoQubitDiag.magicM_conjTranspose_mul]
    have hW'_det : W'.det = 1 := by
      dsimp only [W']
      rw [SolTwoQubitDiag.det_magicM_conj, hW_det]
    let S : Matrix (Fin 4) (Fin 4) ℂ := W'ᵀ * W'
    have hS_symm : Sᵀ = S := by
      simp [S, Matrix.transpose_mul]
    have hW't_u : W'ᵀ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      have h1 : W' * W'ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hW'_u
      have htr := congrArg Matrix.transpose h1
      rw [Matrix.transpose_mul, Matrix.transpose_one] at htr
      have hct : (W'ᵀ)ᴴ = W'ᴴᵀ := by ext i j; simp [Matrix.conjTranspose_apply]
      rw [Matrix.star_eq_conjTranspose, hct]
      exact htr
    have hS_u : S ∈ Matrix.unitaryGroup (Fin 4) ℂ := Submonoid.mul_mem _ hW't_u hW'_u
    have hS_det : S.det = 1 := by
      simp [S, Matrix.det_mul, Matrix.det_transpose, hW'_det]
    obtain ⟨O0, lam, hO0_o, hO0_det, hlam_norm, hS_diag⟩ :=
      SolTwoQubitDiag.real_orth_diag_symm_unitary S hS_symm hS_u
    have hO0_map_o : (O0.map Complex.ofReal)ᵀ * O0.map Complex.ofReal = 1 := by
      have h2 : (O0.map Complex.ofReal)ᵀ = O0ᵀ.map Complex.ofReal := by ext i j; rfl
      rw [h2, ← SolTwoQubitDiag.map_ofReal_mul, hO0_o]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hO0_map_o' : O0.map Complex.ofReal * (O0.map Complex.ofReal)ᵀ = 1 :=
      SolTwoQubitDiag.mat_mul_eq_one_comm hO0_map_o
    have hlam_prod : lam 0 * lam 1 * lam 2 * lam 3 = 1 := by
      have hdet := congrArg Matrix.det hS_diag
      rw [hS_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four] at hdet
      have hOdet : (O0.map Complex.ofReal).det = 1 := by
        rw [SolTwoQubitDiag.det_map_ofReal, hO0_det]; simp
      rw [Matrix.det_transpose, hOdet, one_mul, mul_one] at hdet
      exact hdet.symm
    have hlam_tr_im : (lam 0 + lam 1 + lam 2 + lam 3).im = 0 := by
      have htr_eq : S.trace = lam 0 + lam 1 + lam 2 + lam 3 := by
        rw [hS_diag]
        calc ((O0.map Complex.ofReal)ᵀ * Matrix.diagonal lam * O0.map Complex.ofReal).trace
            = (O0.map Complex.ofReal * ((O0.map Complex.ofReal)ᵀ * Matrix.diagonal lam)).trace :=
                Matrix.trace_mul_comm _ _
          _ = (Matrix.diagonal lam).trace := by
                rw [← Matrix.mul_assoc, hO0_map_o', Matrix.one_mul]
          _ = lam 0 + lam 1 + lam 2 + lam 3 := by
                simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four]
      rw [← htr_eq]
      exact htr_im
    obtain ⟨P, lam', hP_o, hP_det, hlam'_norm, h03, h12, hlam_perm⟩ :=
      SolTwoQubitDiag.exists_even_perm_pairing lam hlam_norm hlam_prod hlam_tr_im
    let O2 : Matrix (Fin 4) (Fin 4) ℝ := Pᵀ * O0
    have hO2_o : O2ᵀ * O2 = 1 := by
      simp only [O2, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P, SolTwoQubitDiag.mat_mul_eq_one_comm hP_o, Matrix.one_mul, hO0_o]
    have hO2_det : O2.det = 1 := by
      simp [O2, Matrix.det_mul, Matrix.det_transpose, hP_det, hO0_det]
    have hO2_map : O2.map Complex.ofReal = (P.map Complex.ofReal)ᵀ * O0.map Complex.ofReal := by
      dsimp only [O2]
      rw [SolTwoQubitDiag.map_ofReal_mul]
      rfl
    have hS_diag2 : S = (O2.map Complex.ofReal)ᵀ * Matrix.diagonal lam' * O2.map Complex.ofReal := by
      rw [hS_diag, hlam_perm, hO2_map]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    -- Choose square roots `μ = ![e^{iφ}, e^{iψ}, e^{-iψ}, e^{-iφ}]` of `lam'`.
    let φ : ℝ := Complex.arg (lam' 0) / 2
    let ψ : ℝ := Complex.arg (lam' 1) / 2
    let μ : Fin 4 → ℂ := fun i =>
      match i.val with
      | 0 => Complex.exp ((φ : ℂ) * Complex.I)
      | 1 => Complex.exp ((ψ : ℂ) * Complex.I)
      | 2 => Complex.exp (-(ψ : ℂ) * Complex.I)
      | _ => Complex.exp (-(φ : ℂ) * Complex.I)
    have hμ_sq : ∀ i : Fin 4, μ i * μ i = lam' i := by
      have h0 : Complex.exp ((Complex.arg (lam' 0) : ℂ) * Complex.I) = lam' 0 := by
        have h := Complex.norm_mul_exp_arg_mul_I (lam' 0)
        rw [hlam'_norm 0, Complex.ofReal_one, one_mul] at h
        exact h
      have h1 : Complex.exp ((Complex.arg (lam' 1) : ℂ) * Complex.I) = lam' 1 := by
        have h := Complex.norm_mul_exp_arg_mul_I (lam' 1)
        rw [hlam'_norm 1, Complex.ofReal_one, one_mul] at h
        exact h
      have hne0 : lam' 0 ≠ 0 := by
        intro h; have := hlam'_norm 0; rw [h, norm_zero] at this; norm_num at this
      have hne1 : lam' 1 ≠ 0 := by
        intro h; have := hlam'_norm 1; rw [h, norm_zero] at this; norm_num at this
      intro i
      fin_cases i
      · change Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((φ : ℂ) * Complex.I) = lam' 0
        rw [← Complex.exp_add]
        rw [show (φ : ℂ) * Complex.I + (φ : ℂ) * Complex.I =
            (Complex.arg (lam' 0) : ℂ) * Complex.I by dsimp only [φ]; push_cast; ring, h0]
      · change Complex.exp ((ψ : ℂ) * Complex.I) * Complex.exp ((ψ : ℂ) * Complex.I) = lam' 1
        rw [← Complex.exp_add]
        rw [show (ψ : ℂ) * Complex.I + (ψ : ℂ) * Complex.I =
            (Complex.arg (lam' 1) : ℂ) * Complex.I by dsimp only [ψ]; push_cast; ring, h1]
      · change Complex.exp (-(ψ : ℂ) * Complex.I) * Complex.exp (-(ψ : ℂ) * Complex.I) = lam' 2
        rw [← Complex.exp_add]
        have he : -(ψ : ℂ) * Complex.I + -(ψ : ℂ) * Complex.I =
            -((Complex.arg (lam' 1) : ℂ) * Complex.I) := by dsimp only [ψ]; push_cast; ring
        rw [he, Complex.exp_neg, h1]
        exact mul_left_cancel₀ hne1 (by rw [mul_inv_cancel₀ hne1, h12])
      · change Complex.exp (-(φ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) = lam' 3
        rw [← Complex.exp_add]
        have he : -(φ : ℂ) * Complex.I + -(φ : ℂ) * Complex.I =
            -((Complex.arg (lam' 0) : ℂ) * Complex.I) := by dsimp only [φ]; push_cast; ring
        rw [he, Complex.exp_neg, h0]
        exact mul_left_cancel₀ hne0 (by rw [mul_inv_cancel₀ hne0, h03])
    have hμ_norm : ∀ i : Fin 4, ‖μ i‖ = 1 := by
      intro i
      fin_cases i <;>
        simp [μ, Complex.norm_exp_ofReal_mul_I, ← Complex.ofReal_neg]
    have hμ_prod : μ 0 * μ 1 * μ 2 * μ 3 = 1 := by
      change Complex.exp ((φ : ℂ) * Complex.I) * Complex.exp ((ψ : ℂ) * Complex.I) *
        Complex.exp (-(ψ : ℂ) * Complex.I) * Complex.exp (-(φ : ℂ) * Complex.I) = 1
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      rw [show (φ : ℂ) * Complex.I + (ψ : ℂ) * Complex.I + -(ψ : ℂ) * Complex.I +
          -(φ : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]
    let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal μ
    have hD_u : D ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal]
      ext i j
      simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
          hμ_norm i, one_pow, Complex.ofReal_one]
      · simp [hij]
    have hD_det : D.det = 1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_four]; exact hμ_prod
    have hD_sq : D * D = Matrix.diagonal lam' := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact hμ_sq i
    let O1C : Matrix (Fin 4) (Fin 4) ℂ := W' * (O2.map Complex.ofReal)ᵀ * Dᴴ
    have hO2C_o : (O2.map Complex.ofReal)ᵀ * O2.map Complex.ofReal = 1 := by
      have h2 : (O2.map Complex.ofReal)ᵀ = O2ᵀ.map Complex.ofReal := by ext i j; rfl
      rw [h2, ← SolTwoQubitDiag.map_ofReal_mul, hO2_o]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hO2C_o' : O2.map Complex.ofReal * (O2.map Complex.ofReal)ᵀ = 1 :=
      SolTwoQubitDiag.mat_mul_eq_one_comm hO2C_o
    have hO2C_u : (O2.map Complex.ofReal)ᵀ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      have hct : ((O2.map Complex.ofReal)ᵀ)ᴴ = O2.map Complex.ofReal := by
        ext i j; simp [Matrix.conjTranspose_apply]
      rw [hct, hO2C_o']
    have hO1C_u : O1C ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
      Submonoid.mul_mem _ (Submonoid.mul_mem _ hW'_u hO2C_u) (Unitary.star_mem hD_u)
    have hO1C_orth : O1Cᵀ * O1C = 1 := by
      have hDh : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD_u
      have hDh' : D * Dᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD_u
      have hDt : Dᴴᵀ = Dᴴ := by simp [D, Matrix.diagonal_conjTranspose]
      calc O1Cᵀ * O1C
          = Dᴴᵀ * O2.map Complex.ofReal * (W'ᵀ * W') * (O2.map Complex.ofReal)ᵀ * Dᴴ := by
              simp only [O1C, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Dᴴ * (O2.map Complex.ofReal * (O2.map Complex.ofReal)ᵀ) * Matrix.diagonal lam' *
              (O2.map Complex.ofReal * (O2.map Complex.ofReal)ᵀ) * Dᴴ := by
              rw [hDt]; change Dᴴ * O2.map Complex.ofReal * S * (O2.map Complex.ofReal)ᵀ * Dᴴ = _
              rw [hS_diag2]; simp only [Matrix.mul_assoc]
        _ = Dᴴ * (D * D) * Dᴴ := by rw [hO2C_o', Matrix.mul_one, Matrix.mul_one, ← hD_sq]
        _ = (Dᴴ * D) * (D * Dᴴ) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hDh, hDh', Matrix.mul_one]
    have hO1C_real : ∀ i j, (O1C i j).im = 0 := by
      have heq : O1Cᴴ = O1Cᵀ := by
        have h1 : O1Cᴴ * O1C = 1 := Matrix.mem_unitaryGroup_iff'.mp hO1C_u
        have h2 : O1C * O1Cᵀ = 1 := SolTwoQubitDiag.mat_mul_eq_one_comm hO1C_orth
        calc O1Cᴴ = O1Cᴴ * (O1C * O1Cᵀ) := by rw [h2, Matrix.mul_one]
          _ = (O1Cᴴ * O1C) * O1Cᵀ := by rw [← Matrix.mul_assoc]
          _ = O1Cᵀ := by rw [h1, Matrix.one_mul]
      intro i j
      have hij := congrFun (congrFun heq j) i
      simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Complex.star_def] at hij
      have him := congrArg Complex.im hij
      simp only [Complex.conj_im] at him
      linarith
    let O1 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => (O1C i j).re
    have hO1_map : O1.map Complex.ofReal = O1C := by
      ext i j; apply Complex.ext <;> simp [O1, hO1C_real]
    have hO1_o : O1ᵀ * O1 = 1 := by
      ext i j
      have hij := congrFun (congrFun hO1C_orth i) j
      rw [← hO1_map] at hij
      have h2 : (O1.map Complex.ofReal)ᵀ = O1ᵀ.map Complex.ofReal := by ext p q; rfl
      rw [h2, ← SolTwoQubitDiag.map_ofReal_mul] at hij
      have hre := congrArg Complex.re hij
      by_cases h : i = j <;> simpa [Matrix.one_apply, h] using hre
    have hO1_det : O1.det = 1 := by
      have hdetC : O1C.det = 1 := by
        have hO2det : (O2.map Complex.ofReal).det = 1 := by
          rw [SolTwoQubitDiag.det_map_ofReal, hO2_det]; simp
        simp only [O1C, Matrix.det_mul, Matrix.det_transpose, Matrix.det_conjTranspose,
          hW'_det, hO2det, hD_det, star_one, mul_one]
      have h2 : ((O1.det : ℝ) : ℂ) = 1 := by
        rw [← SolTwoQubitDiag.det_map_ofReal, hO1_map, hdetC]
      exact_mod_cast h2
    have hW'_factor : W' = O1.map Complex.ofReal * D * O2.map Complex.ofReal := by
      rw [hO1_map]
      have hDh : Dᴴ * D = 1 := Matrix.mem_unitaryGroup_iff'.mp hD_u
      symm
      calc O1C * D * O2.map Complex.ofReal
          = W' * (O2.map Complex.ofReal)ᵀ * (Dᴴ * D) * O2.map Complex.ofReal := by
              simp only [O1C, Matrix.mul_assoc]
        _ = W' * ((O2.map Complex.ofReal)ᵀ * O2.map Complex.ofReal) := by
              rw [hDh, Matrix.mul_one, Matrix.mul_assoc]
        _ = W' := by rw [hO2C_o, Matrix.mul_one]
    obtain ⟨c', hc', e', he', hO1_kron⟩ := SolTwoQubitDiag.so4_eq_magicM_kron O1 hO1_o hO1_det
    obtain ⟨a', ha', b', hb', hO2_kron⟩ := SolTwoQubitDiag.so4_eq_magicM_kron O2 hO2_o hO2_det
    let θ₁ : ℝ := φ + ψ
    let θ₂ : ℝ := ψ - φ
    have hD_cnot : D =
        SolTwoQubitDiag.magicMᴴ *
          ((SolTwoQubitDiag.u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot *
            (SolTwoQubitDiag.u1ᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ))) *
        SolTwoQubitDiag.magicM := by
      rw [SolTwoQubitDiag.magicM_cnot_ry_ry_cnot θ₁ θ₂]
      dsimp only [D]
      congr 1
      funext i
      fin_cases i
      · change Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp (((θ₁ - θ₂) / 2 : ℝ) * Complex.I)
        congr 1; dsimp only [θ₁, θ₂]; push_cast; ring
      · change Complex.exp ((ψ : ℂ) * Complex.I) = Complex.exp (((θ₁ + θ₂) / 2 : ℝ) * Complex.I)
        congr 1; dsimp only [θ₁, θ₂]; push_cast; ring
      · change Complex.exp (-(ψ : ℂ) * Complex.I) = Complex.exp ((-((θ₁ + θ₂) / 2) : ℝ) * Complex.I)
        congr 1; dsimp only [θ₁, θ₂]; push_cast; ring
      · change Complex.exp (-(φ : ℂ) * Complex.I) = Complex.exp ((-((θ₁ - θ₂) / 2) : ℝ) * Complex.I)
        congr 1; dsimp only [θ₁, θ₂]; push_cast; ring
    have hW_eq :
        W = ((c' * SolTwoQubitDiag.u1) ⊗ₖ e') * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot *
          ((SolTwoQubitDiag.u1ᴴ * a') ⊗ₖ b') := by
      have hMM : SolTwoQubitDiag.magicM * SolTwoQubitDiag.magicMᴴ = 1 :=
        SolTwoQubitDiag.magicM_mul_conjTranspose
      have h1 : W = SolTwoQubitDiag.magicM * W' * SolTwoQubitDiag.magicMᴴ := by
        simp only [W', Matrix.mul_assoc]
        calc W = 1 * W * 1 := by simp
          _ = (SolTwoQubitDiag.magicM * SolTwoQubitDiag.magicMᴴ) * W *
                (SolTwoQubitDiag.magicM * SolTwoQubitDiag.magicMᴴ) := by rw [hMM]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [h1, hW'_factor, hO1_kron, hD_cnot, hO2_kron]
      have hce : (c' ⊗ₖ e') * (SolTwoQubitDiag.u1 ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
          (c' * SolTwoQubitDiag.u1) ⊗ₖ e' := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hab : (SolTwoQubitDiag.u1ᴴ ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (a' ⊗ₖ b') =
          (SolTwoQubitDiag.u1ᴴ * a') ⊗ₖ b' := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
      calc SolTwoQubitDiag.magicM *
            (SolTwoQubitDiag.magicMᴴ * (c' ⊗ₖ e') * SolTwoQubitDiag.magicM *
              (SolTwoQubitDiag.magicMᴴ *
                ((SolTwoQubitDiag.u1 ⊗ₖ 1) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot *
                  (SolTwoQubitDiag.u1ᴴ ⊗ₖ 1)) * SolTwoQubitDiag.magicM) *
              (SolTwoQubitDiag.magicMᴴ * (a' ⊗ₖ b') * SolTwoQubitDiag.magicM)) *
            SolTwoQubitDiag.magicMᴴ
          = (SolTwoQubitDiag.magicM * SolTwoQubitDiag.magicMᴴ) * (c' ⊗ₖ e') *
            (SolTwoQubitDiag.magicM * SolTwoQubitDiag.magicMᴴ) *
            ((SolTwoQubitDiag.u1 ⊗ₖ 1) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot *
              (SolTwoQubitDiag.u1ᴴ ⊗ₖ 1)) *
            (SolTwoQubitDiag.magicM * SolTwoQubitDiag.magicMᴴ) * (a' ⊗ₖ b') *
            (SolTwoQubitDiag.magicM * SolTwoQubitDiag.magicMᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = (c' ⊗ₖ e') * (SolTwoQubitDiag.u1 ⊗ₖ 1) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot *
            ((SolTwoQubitDiag.u1ᴴ ⊗ₖ 1) * (a' ⊗ₖ b')) := by
              rw [hMM]; simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
        _ = ((c' * SolTwoQubitDiag.u1) ⊗ₖ e') * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot *
            ((SolTwoQubitDiag.u1ᴴ * a') ⊗ₖ b') := by
              rw [hce, hab]
    refine ⟨d, hd_norm,
      SolTwoQubitDiag.u1ᴴ * a', Submonoid.mul_mem _ (Unitary.star_mem SolTwoQubitDiag.u1_mem_unitaryGroup) ha',
      b', hb',
      c' * SolTwoQubitDiag.u1, Submonoid.mul_mem _ hc' SolTwoQubitDiag.u1_mem_unitaryGroup,
      e', he', θ₁, θ₂, ?_⟩
    rw [hUW, hW_eq]
  · intro d hd a ha b hb c hc e he θ₁ θ₂
    refine Submonoid.mul_mem _ ?_ (SolTwoQubitDiag.diagonal_mem_unitaryGroup hd)
    refine Submonoid.mul_mem _ ?_ (SolTwoQubitDiag.kron_mem_unitaryGroup ha hb)
    refine Submonoid.mul_mem _ ?_ SolTwoQubitDiag.cnot_mem_unitaryGroup
    refine Submonoid.mul_mem _ ?_ (SolTwoQubitDiag.kron_mem_unitaryGroup
      (SolTwoQubitDiag.ry_mem_unitaryGroup θ₁) (SolTwoQubitDiag.ry_mem_unitaryGroup θ₂))
    refine Submonoid.mul_mem _ ?_ SolTwoQubitDiag.cnot_mem_unitaryGroup
    exact SolTwoQubitDiag.kron_mem_unitaryGroup hc he
