-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.lemma_6_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:12:22.430854+00:00
-- url     : https://prove2.me/submissions/7c27e5b8-b82f-4f31-a56c-0a94d5e97ccf

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Theorems.hex_cd.hex_60.Thm_QuantumCycleColoring_FourColor_lemma_4_2
import Theorems.hex_56.hex_ed.Thm_QuantumCycleColoring_FourColor_theorem_5_1
import Theorems.hex_4b.hex_91.Thm_QuantumCycleColoring_FourColor_Supplement_theorem_B_1

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

open scoped Kronecker ComplexOrder
open QuantumCycleColoring.FourColor
open Matrix

namespace QuantumCycleColoring.FourColor.L67

variable {m : Type} [Fintype m] [DecidableEq m]

/-- The projection matrix acts as the orthogonal projection. -/
lemma projMat_mulVec (U : Submodule ℂ (EuclideanSpace ℂ m)) (x : m → ℂ) :
    projMat U *ᵥ x = (U.starProjection (WithLp.toLp 2 x)).ofLp := by
  have hx : (WithLp.toLp 2 x : EuclideanSpace ℂ m) = ∑ j, x j • EuclideanSpace.single j 1 := by
    ext i
    simp [Pi.single_apply]
  rw [hx, map_sum]
  funext i
  simp only [projMat, Matrix.mulVec, dotProduct, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma projMat_col (U : Submodule ℂ (EuclideanSpace ℂ m)) (j : m) :
    (fun i => projMat U i j) = (U.starProjection (EuclideanSpace.single j 1)).ofLp := by
  funext i
  rfl

lemma projMat_herm (U : Submodule ℂ (EuclideanSpace ℂ m)) : (projMat U)ᴴ = projMat U := by
  ext i j
  simp only [Matrix.conjTranspose_apply, projMat]
  have h := U.inner_starProjection_left_eq_right (EuclideanSpace.single i (1 : ℂ))
    (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right, map_one,
    one_mul] at h
  rw [← h]
  simp

lemma projMat_idem (U : Submodule ℂ (EuclideanSpace ℂ m)) : projMat U * projMat U = projMat U := by
  ext i j
  have h := congrFun (projMat_mulVec U (fun i => projMat U i j)) i
  simp only [Matrix.mulVec, dotProduct] at h
  rw [Matrix.mul_apply, h]
  have : (WithLp.toLp 2 (fun i => projMat U i j) : EuclideanSpace ℂ m) =
      U.starProjection (EuclideanSpace.single j 1) := by
    rw [projMat_col]
  rw [this, Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem _)]
  rfl

lemma projMat_mul_of_orth (V W : Submodule ℂ (EuclideanSpace ℂ m)) (h : V ⟂ W) :
    projMat V * projMat W = 0 := by
  ext i j
  have h1 := congrFun (projMat_mulVec V (fun i => projMat W i j)) i
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Matrix.mul_apply, h1]
  have : (WithLp.toLp 2 (fun i => projMat W i j) : EuclideanSpace ℂ m) =
      W.starProjection (EuclideanSpace.single j 1) := by
    rw [projMat_col]
  rw [this, (Submodule.starProjection_apply_eq_zero_iff V).mpr]
  · rfl
  · exact h.symm (W.starProjection_apply_mem _)

lemma projMat_mul_self_of_mem (U : Submodule ℂ (EuclideanSpace ℂ m)) (N : Matrix m m ℂ)
    (hN : ∀ j, (WithLp.toLp 2 (fun i => N i j) : EuclideanSpace ℂ m) ∈ U) :
    projMat U * N = N := by
  ext i j
  have h1 := congrFun (projMat_mulVec U (fun i => N i j)) i
  simp only [Matrix.mulVec, dotProduct] at h1
  rw [Matrix.mul_apply, h1, Submodule.starProjection_eq_self_iff.mpr (hN j)]

lemma projMat_psd (U : Submodule ℂ (EuclideanSpace ℂ m)) : (projMat U).PosSemidef := by
  have h : projMat U = (projMat U)ᴴ * projMat U := by
    rw [projMat_herm, projMat_idem]
  rw [h]
  exact posSemidef_conjTranspose_mul_self _


lemma trace_mul_psd {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have h1 : (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h1]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1

lemma conjM_psd {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (conjM A).PosSemidef := by
  have h : conjM A = Aᵀ := by
    ext i j
    simp only [conjM, Matrix.map_apply, Matrix.transpose_apply]
    exact hA.1.apply j i
  rw [h]
  exact hA.transpose

lemma conjM_mul {n : Type} [Fintype n] (A B : Matrix n n ℂ) :
    conjM (A * B) = conjM A * conjM B := by
  ext i j
  simp [conjM, Matrix.mul_apply, map_sum]

lemma conjM_one {n : Type} [Fintype n] [DecidableEq n] : conjM (1 : Matrix n n ℂ) = 1 := by
  ext i j
  simp [conjM, Matrix.one_apply]

lemma conjM_herm {n : Type} [Fintype n] (A : Matrix n n ℂ) (hA : Aᴴ = A) :
    (conjM A)ᴴ = conjM A := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.conjTranspose_apply] at this
  simp only [conjM, Matrix.conjTranspose_apply, Matrix.map_apply, this]

lemma trace_conjM {n : Type} [Fintype n] (A : Matrix n n ℂ) :
    (conjM A).trace = star A.trace := by
  simp [conjM, Matrix.trace, map_sum]

variable {d : Type} [Fintype d] [DecidableEq d]

lemma kron_mulVec_vec (A B X : Matrix d d ℂ) :
    (A ⊗ₖ conjM B) *ᵥ vecM X = vecM (A * X * Bᴴ) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, vecM,
    conjM, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma frob_eq_zero {n : Type} [Fintype n] (X : Matrix n n ℂ) (h : frobNorm X ^ 2 = 0) : X = 0 := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖X i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobNorm, Real.sq_sqrt h0] at h
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X i j‖ ^ 2))).mp h i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X i j‖ ^ 2))).mp h1 j (Finset.mem_univ _)
  simpa using h2

lemma trace_self_mul (Λ : Matrix d d ℂ) (hΛh : Λᴴ = Λ) :
    (Λ * Λ).trace.re = frobNorm Λ ^ 2 := by
  have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
  rw [frobNorm, Real.sq_sqrt h0]
  conv_lhs => rw [show Λ * Λ = Λ * Λᴴ by rw [hΛh]]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]


/-! ### Additional facts for the equality case -/

lemma psd_mul_eq_zero {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : (A * B).trace.re = 0) : A * B = 0 := by
  obtain ⟨r, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hB
  have hterm : ∀ i, (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    intro i
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hv, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at h
  have hnn : ∀ i, 0 ≤ (A * vecMulVec (v i) (star (v i))).trace.re := fun i => by
    rw [hterm]; exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h
  rw [hv, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : star (v i) ⬝ᵥ (A *ᵥ v i) = 0 := by
    have h1 := Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))
    have h2 := hz i (Finset.mem_univ _)
    rw [hterm] at h2
    apply Complex.ext
    · simpa using h2
    · simpa using h1.2.symm
  have h3 : A *ᵥ v i = 0 := (hA.dotProduct_mulVec_zero_iff (v i)).mp h0
  rw [Matrix.mul_vecMulVec, h3]
  ext p q
  simp

lemma ctm_tr_eq_zero {n : Type} [Fintype n] (X : Matrix n n ℂ)
    (h : (Xᴴ * X).trace.re = 0) : X = 0 := by
  have h1 : (Xᴴ * X).trace.re = ∑ i, ∑ j, ‖X j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [h1] at h
  ext a b
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X j i‖ ^ 2))).mp h b (Finset.mem_univ _)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    (by positivity : (0:ℝ) ≤ ‖X j b‖ ^ 2))).mp h2 a (Finset.mem_univ _)
  simpa using h3

lemma projMat_orth (U : Submodule ℂ (EuclideanSpace ℂ m)) : projMat Uᗮ = 1 - projMat U := by
  ext i j
  simp only [projMat, Submodule.starProjection_orthogonal_val, Matrix.sub_apply, Matrix.one_apply,
    WithLp.ofLp_sub, Pi.sub_apply]
  simp [EuclideanSpace.single_apply, eq_comm]


lemma idem_herm {n : Type} [Fintype n] [DecidableEq n] (E : Matrix n n ℂ) (hidem : E * E = E)
    (hD : (1 - Eᴴ * E).PosSemidef) : Eᴴ = E := by
  set D := 1 - Eᴴ * E with hDdef
  have hEE : Eᴴ * Eᴴ = Eᴴ := by rw [← Matrix.conjTranspose_mul, hidem]
  have h0 : Eᴴ * D * E = 0 := by
    rw [hDdef, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc Eᴴ (Eᴴ * E) E,
      Matrix.mul_assoc Eᴴ E E, hidem, ← Matrix.mul_assoc Eᴴ Eᴴ E, hEE, sub_self]
  have hEEh : (E * Eᴴ).PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self Eᴴ
    rwa [Matrix.conjTranspose_conjTranspose] at this
  have h1 : D * (E * Eᴴ) = 0 := by
    apply psd_mul_eq_zero D (E * Eᴴ) hD hEEh
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h0]
    simp
  have h2 : D * E = 0 := by
    have h3 : ((D * E)ᴴ)ᴴ * (D * E)ᴴ = D * (E * Eᴴ) * D := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, hD.1.eq]
      simp only [Matrix.mul_assoc]
    have h4 : (D * E)ᴴ = 0 := by
      apply ctm_tr_eq_zero
      rw [h3, h1, Matrix.zero_mul]
      simp
    have := congrArg Matrix.conjTranspose h4
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have h5 : E = Eᴴ * E := by
    have : D * E = E - Eᴴ * E := by
      rw [hDdef, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hidem]
    rw [this] at h2
    exact sub_eq_zero.mp h2
  calc Eᴴ = (Eᴴ * E)ᴴ := by rw [← h5]
    _ = Eᴴ * E := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = E := h5.symm

section sqrt
open scoped MatrixOrder

lemma commute_of_sq {n : Type} [Fintype n] [DecidableEq n] (Λ Pi : Matrix n n ℂ)
    (hΛ : Λ.PosSemidef) (h : Pi * (Λ * Λ) = (Λ * Λ) * Pi) : Pi * Λ = Λ * Pi := by
  have h0 : (0 : Matrix n n ℂ) ≤ Λ := Matrix.nonneg_iff_posSemidef.mpr hΛ
  have hc : Commute (Λ * Λ) Pi := h.symm
  have := hc.cfc_nnreal NNReal.sqrt
  rw [← CFC.sqrt_eq_cfc, CFC.sqrt_mul_self Λ h0] at this
  exact this.eq.symm

end sqrt


lemma mem_of_commute (U : Submodule ℂ (EuclideanSpace ℂ m)) (M : Matrix m m ℂ)
    (hM : projMat U * M = M * projMat U) (v : EuclideanSpace ℂ m) (hv : v ∈ U) :
    Matrix.toEuclideanLin M v ∈ U := by
  rw [← Submodule.starProjection_eq_self_iff]
  have hv' : U.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
  have h1 := projMat_mulVec U (M *ᵥ v.ofLp)
  have h2 := projMat_mulVec U v.ofLp
  rw [WithLp.toLp_ofLp, hv'] at h2
  rw [Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec, h2] at h1
  simp only [Matrix.toEuclideanLin_apply]
  have h3 := congrArg (WithLp.toLp 2) h1
  rw [WithLp.toLp_ofLp] at h3
  exact h3.symm

lemma map_eq_of_commute (Λ : Matrix m m ℂ) (hdet : IsUnit Λ.det)
    (U : Submodule ℂ (EuclideanSpace ℂ m)) (hc : projMat U * Λ = Λ * projMat U) :
    U.map (Matrix.toEuclideanLin Λ) = U := by
  have hc' : projMat U * Λ⁻¹ = Λ⁻¹ * projMat U := by
    calc projMat U * Λ⁻¹ = Λ⁻¹ * (Λ * projMat U) * Λ⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = Λ⁻¹ * (projMat U * Λ) * Λ⁻¹ := by rw [hc]
      _ = Λ⁻¹ * projMat U := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mem_of_commute U Λ hc v hv
  · intro hx
    refine ⟨Matrix.toEuclideanLin Λ⁻¹ x, mem_of_commute U Λ⁻¹ hc' x hx, ?_⟩
    simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, WithLp.toLp_ofLp]


lemma projMat_mulVec_mem (U : Submodule ℂ (EuclideanSpace ℂ m)) (x : EuclideanSpace ℂ m)
    (hx : x ∈ U) : projMat U *ᵥ x.ofLp = x.ofLp := by
  rw [projMat_mulVec, WithLp.toLp_ofLp, Submodule.starProjection_eq_self_iff.mpr hx]

lemma inner_zero_of_fixed {n : Type} [Fintype n] (E : Matrix n n ℂ) (hEh : Eᴴ = E)
    (a : EuclideanSpace ℂ n) (ha : E *ᵥ a.ofLp = 0) (g : n → ℂ) (hg : E *ᵥ g = g) :
    inner ℂ a (WithLp.toLp 2 g : EuclideanSpace ℂ n) = 0 := by
  have h1 : inner ℂ a (WithLp.toLp 2 g : EuclideanSpace ℂ n) = star a.ofLp ⬝ᵥ g := by
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [h1, ← hg, Matrix.dotProduct_mulVec, ← hEh, ← Matrix.star_mulVec, ha, star_zero,
    zero_dotProduct]

lemma projMat_cut (V : Submodule ℂ (EuclideanSpace ℂ d)) :
    projMat (cutSpace V) = projMat V ⊗ₖ conjM (projMat Vᗮ) := by
  set E : Matrix (d × d) (d × d) ℂ := projMat V ⊗ₖ conjM (projMat Vᗮ) with hEdef
  have hEh : Eᴴ = E := by
    rw [hEdef, Matrix.conjTranspose_kronecker, projMat_herm, conjM_herm _ (projMat_herm _)]
  have hEE : E * E = E := by
    rw [hEdef, ← Matrix.mul_kronecker_mul, projMat_idem, ← conjM_mul, projMat_idem]
  -- the generators are fixed
  have hgen : ∀ x ∈ V, ∀ y ∈ Vᗮ,
      E *ᵥ (fun p : d × d => x p.1 * star (y p.2)) = (fun p => x p.1 * star (y p.2)) := by
    intro x hx y hy
    have h1 := kron_mulVec_vec (projMat V) (projMat Vᗮ) (vecMulVec x.ofLp (star y.ofLp))
    have h2 : projMat V * vecMulVec x.ofLp (star y.ofLp) * (projMat Vᗮ)ᴴ =
        vecMulVec x.ofLp (star y.ofLp) := by
      rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
        projMat_mulVec_mem V x hx, projMat_mulVec_mem Vᗮ y hy]
    rw [h2] at h1
    exact h1
  -- the columns of `E` are in the cut space
  have hmem : ∀ u : d × d → ℂ, (WithLp.toLp 2 (E *ᵥ u) : EuclideanSpace ℂ (d × d)) ∈ cutSpace V := by
    intro u
    have hu : u = ∑ k, u k • Pi.single k 1 := by
      ext p
      simp [Pi.single_apply]
    rw [hu, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, WithLp.toLp_sum, WithLp.toLp_smul]
    refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨V.starProjection (EuclideanSpace.single k.1 1),
      V.starProjection_apply_mem _, Vᗮ.starProjection (EuclideanSpace.single k.2 1),
      Vᗮ.starProjection_apply_mem _, ?_⟩
    congr 1
    funext p
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hEdef, Matrix.kroneckerMap_apply, conjM,
      Matrix.map_apply]
    rfl
  ext p q
  have key : (cutSpace V).starProjection (EuclideanSpace.single q 1) =
      WithLp.toLp 2 (E *ᵥ (EuclideanSpace.single q (1 : ℂ)).ofLp) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmem _)
    intro w hw
    have hfix : E *ᵥ (EuclideanSpace.single q (1 : ℂ) -
        WithLp.toLp 2 (E *ᵥ (EuclideanSpace.single q (1 : ℂ)).ofLp)).ofLp = 0 := by
      rw [WithLp.ofLp_sub, WithLp.ofLp_toLp, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hEE, sub_self]
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hw
      exact inner_zero_of_fixed E hEh _ hfix _ (hgen x hx y hy)
    | zero => exact inner_zero_right _
    | add w1 w2 _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
    | smul c w _ h => rw [inner_smul_right, h, mul_zero]
  have := congrArg (fun v : EuclideanSpace ℂ (d × d) => v p) key
  simp only at this
  rw [projMat, this]
  simp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    simp [EuclideanSpace.single_apply, hb]
  · simp


lemma dot_vec (u w a : d → ℂ) :
    star (vecM (vecMulVec u (star w))) ⬝ᵥ vecM (vecMulVec a (star w)) =
      (star u ⬝ᵥ a) * (star w ⬝ᵥ w) := by
  simp only [dotProduct, vecM, Matrix.vecMulVec_apply, Pi.star_apply, star_mul', star_star,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring


lemma dot_conj {n : Type} [Fintype n] (A : Matrix n n ℂ) (x : n → ℂ) :
    star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) = star (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]


/-- `Re Tr(K W) ≤ Re Tr K` for `K ⪰ 0` and `W ⪯ I`. -/
lemma trace_mul_le {n : Type} [Fintype n] [DecidableEq n] (K W : Matrix n n ℂ)
    (hK : K.PosSemidef) (hW1 : (1 - W).PosSemidef) : (K * W).trace.re ≤ K.trace.re := by
  have h := trace_mul_psd (1 - W) K hW1 hK
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, Matrix.trace_mul_comm W K] at h
  linarith

lemma lin_norm_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →ₗ[ℂ] E) (hT : T.IsPositive) (hS : (1 - T).IsPositive) (v : E) :
    ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hsymm := hT.isSymmetric
  have ha := hT.re_inner_nonneg_left (v - T v)
  have hb := hS.re_inner_nonneg_left (T v)
  have hc := hS.re_inner_nonneg_left v
  simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub, inner_sub_left,
    inner_sub_right] at ha hb hc
  have e1 : inner ℂ (T (T v)) v = inner ℂ (T v) (T v) := hsymm _ _
  have e2 : inner ℂ (T v) v = inner ℂ v (T v) := hsymm _ _
  rw [e1, e2] at ha
  rw [e2] at hc
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  linarith

lemma op_bound {ι : Type} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℂ) (hT : T.PosSemidef)
    (hT1 : (1 - T).PosSemidef) (v : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanLin T v‖ ≤ ‖v‖ := by
  have hL : (Matrix.toEuclideanLin T).IsPositive := Matrix.isPositive_toEuclideanLin_iff.mpr hT
  have hS : (Matrix.toEuclideanLin (1 - T)).IsPositive :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hT1
  have h1 : Matrix.toEuclideanLin (1 - T) = 1 - Matrix.toEuclideanLin T := by
    rw [map_sub]
    congr 1
    ext w i
    simp
  rw [h1] at hS
  have := lin_norm_sq_le _ hL hS v
  nlinarith [norm_nonneg (Matrix.toEuclideanLin T v), norm_nonneg v]

/-- Trace-norm duality (Hölder): `|Tr(X W)| ≤ ‖X‖₁` for `0 ⪯ W ⪯ I`. -/
lemma trace_dual {n : Type} [Fintype n] [DecidableEq n] (X W : Matrix n n ℂ)
    (hW : W.PosSemidef) (hW1 : (1 - W).PosSemidef) :
    ‖(X * W).trace‖ ≤ traceNorm X := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self X with hHdef
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  set v : n → (n → ℂ) := fun i => (hH.eigenvectorBasis i).ofLp with hv
  have hUv : ∀ j i, U j i = v i j := fun j i => hH.eigenvectorUnitary_apply j i
  have htr : (X * W).trace = ∑ i, star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i)) := by
    have h1 : (X * W).trace = (star U * (W * X) * U).trace := by
      rw [trace_mul_cycle, hU, Matrix.one_mul, trace_mul_comm]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.star_apply, hUv,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  have hterm : ∀ i, ‖star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖ ≤ Real.sqrt (hH.eigenvalues i) := by
    intro i
    set y : n → ℂ := X *ᵥ v i with hy
    have hnv : ‖(WithLp.toLp 2 (v i) : EuclideanSpace ℂ n)‖ = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 i
      simpa [hv] using this
    have hin : star (v i) ⬝ᵥ (W *ᵥ y) = inner ℂ (WithLp.toLp 2 (v i) : EuclideanSpace ℂ n)
        (Matrix.toEuclideanLin W (WithLp.toLp 2 y)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp
    have hny : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖ ^ 2 = hH.eigenvalues i := by
      rw [hH.eigenvalues_eq i]
      have e1 : ‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖ ^ 2 =
          RCLike.re (inner ℂ (WithLp.toLp 2 y : EuclideanSpace ℂ n) (WithLp.toLp 2 y)) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [e1, EuclideanSpace.inner_eq_star_dotProduct]
      congr 1
      simp only [hy, hv]
      rw [dotProduct_comm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    calc ‖star (v i) ⬝ᵥ (W *ᵥ y)‖
        ≤ ‖(WithLp.toLp 2 (v i) : EuclideanSpace ℂ n)‖ *
            ‖Matrix.toEuclideanLin W (WithLp.toLp 2 y)‖ := by
          rw [hin]; exact norm_inner_le_norm _ _
      _ ≤ 1 * ‖(WithLp.toLp 2 y : EuclideanSpace ℂ n)‖ := by
          rw [hnv]; gcongr; exact op_bound W hW hW1 _
      _ = Real.sqrt (hH.eigenvalues i) := by
          rw [one_mul, ← hny, Real.sqrt_sq (norm_nonneg _)]
  rw [htr]
  calc ‖∑ i, star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖
      ≤ ∑ i, ‖star (v i) ⬝ᵥ (W *ᵥ (X *ᵥ v i))‖ := norm_sum_le _ _
    _ ≤ ∑ i, Real.sqrt (hH.eigenvalues i) := Finset.sum_le_sum fun i _ => hterm i
    _ = traceNorm X := rfl

/-! ### Index identities for the energy -/

lemma ptraceA_apply' (M : Matrix (d × d) (d × d) ℂ) (j j' : d) :
    ptraceA M j j' = ∑ i, M (i, j) (i, j') := rfl

lemma ptraceB_apply' (M : Matrix (d × d) (d × d) ℂ) (i i' : d) :
    ptraceB M i i' = ∑ j, M (i, j) (i', j) := rfl

lemma sum_ite_cc {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℂ) :
    ∑ i, (if c then f i else 0) = if c then ∑ i, f i else 0 := by
  split_ifs <;> simp

lemma energyA_apply (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) (b c : d) :
    energyA Λ X b c = ∑ i, ∑ k, ∑ j, Λ i j * Λ j k * X (k, c) (i, b) := by
  simp only [energyA, Matrix.transpose_apply, ptraceA_apply', Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul]

lemma energyB_apply (Λ : Matrix d d ℂ) (Y : Matrix (d × d) (d × d) ℂ) (e e' : d) :
    energyB Λ Y e e' = ∑ j, ∑ q, ∑ s, conjM Λ j s * conjM Λ s q * Y (e, q) (e', j) := by
  simp only [energyB, ptraceB_apply', Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, one_mul, sum_ite_cc, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_mul]

lemma trace_ptraceA_mul (M : Matrix (d × d) (d × d) ℂ) (W : Matrix d d ℂ) :
    (ptraceA M * W).trace = (M * ((1 : Matrix d d ℂ) ⊗ₖ W)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceA_apply', Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_mul]
  have h : ∀ x x₁ : d, (∑ x₂ : d, ∑ x₃ : d,
      if x₂ = x then M (x, x₁) (x₂, x₃) * W x₃ x₁ else 0) = ∑ x₃, M (x, x₁) (x, x₃) * W x₃ x₁ := by
    intro x x₁
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x₁ _ => h x x₁))]
  calc ∑ i, ∑ j, ∑ a, M (a, i) (a, j) * W j i = ∑ i, ∑ a, ∑ j, M (a, i) (a, j) * W j i :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ a, ∑ i, ∑ j, M (a, i) (a, j) * W j i := Finset.sum_comm

lemma trace_ptraceB_mul (M : Matrix (d × d) (d × d) ℂ) (W : Matrix d d ℂ) :
    (ptraceB M * W).trace = (M * (W ⊗ₖ (1 : Matrix d d ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptraceB_apply', Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

lemma sum5 {α : Type} [Fintype α] (f : α → α → α → α → α → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ e, ∑ g, f a b c e g) =
      ∑ t : α × α × α × α × α, f t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 := by
  simp only [Fintype.sum_prod_type]

/-- index permutation for `lam_energyB` -/
def permB (α : Type) : (α × α × α × α × α) ≃ (α × α × α × α × α) where
  toFun t := (t.2.2.2.2, t.1, t.2.2.1, t.2.1, t.2.2.2.1)
  invFun s := (s.2.1, s.2.2.2.1, s.2.2.1, s.2.2.2.2, s.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- index permutation for `lam_energyA` -/
def permA (α : Type) : (α × α × α × α × α) ≃ (α × α × α × α × α) where
  toFun t := (t.2.2.2.2, t.2.2.1, t.2.1, t.2.2.2.1, t.1)
  invFun s := (s.2.2.2.2, s.2.2.1, s.2.1, s.2.2.2.1, s.1)
  left_inv _ := rfl
  right_inv _ := rfl

lemma conjM_herm_apply (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (i j : d) : conjM Λ i j = Λ j i := by
  have := congrFun (congrFun hΛ j) i
  rw [Matrix.conjTranspose_apply] at this
  simpa [conjM] using this

/-- `Λ B Λ = Tr_ℬ((Λ ⊗ Λ̄) Y (Λ ⊗ Λ̄))`. -/
lemma lam_energyB (Λ : Matrix d d ℂ) (Y : Matrix (d × d) (d × d) ℂ) :
    Λ * energyB Λ Y * Λ = ptraceB ((Λ ⊗ₖ conjM Λ) * Y * (Λ ⊗ₖ conjM Λ)) := by
  ext a a'
  simp only [Matrix.mul_apply, energyB_apply, ptraceB_apply', Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum]
  rw [sum5, sum5]
  refine Fintype.sum_equiv (permB d) _ _ (fun t => ?_)
  simp only [permB, Equiv.coe_fn_mk]
  ring

/-- `Λ A Λ = Tr_𝒜((Λ ⊗ Λ̄) X (Λ ⊗ Λ̄))ᵀ` for Hermitian `Λ`. -/
lemma lam_energyA (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (X : Matrix (d × d) (d × d) ℂ) :
    Λ * energyA Λ X * Λ = (ptraceA ((Λ ⊗ₖ conjM Λ) * X * (Λ ⊗ₖ conjM Λ)))ᵀ := by
  ext b c
  simp only [Matrix.mul_apply, energyA_apply, ptraceA_apply', Matrix.transpose_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul, Finset.mul_sum,
    conjM_herm_apply Λ hΛ]
  rw [sum5, sum5]
  refine Fintype.sum_equiv (permA d) _ _ (fun t => ?_)
  simp only [permA, Equiv.coe_fn_mk]
  ring

/-- The weighted operator `X̃ = (Λ ⊗ Λ̄) X (Λ ⊗ Λ̄)`. -/
noncomputable abbrev tl (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    Matrix (d × d) (d × d) ℂ := (Λ ⊗ₖ conjM Λ) * X * (Λ ⊗ₖ conjM Λ)

/-- The bilinear energy form `Tr(Λ A_X Λ B_Y)`. -/
noncomputable abbrev bil (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) : ℂ :=
  (Λ * energyA Λ X * Λ * energyB Λ Y).trace

lemma bil_eq_B (Λ : Matrix d d ℂ) (hΛ : Λᴴ = Λ) (X Y : Matrix (d × d) (d × d) ℂ) :
    bil Λ X Y = (tl Λ X * ((1 : Matrix d d ℂ) ⊗ₖ (energyB Λ Y)ᵀ)).trace := by
  rw [← trace_ptraceA_mul, bil, lam_energyA Λ hΛ X, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm]

lemma bil_eq_A (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    bil Λ X Y = (tl Λ Y * (energyA Λ X ⊗ₖ (1 : Matrix d d ℂ))).trace := by
  rw [← trace_ptraceB_mul, ← lam_energyB, bil]
  rw [show Λ * energyA Λ X * Λ * energyB Λ Y = Λ * (energyA Λ X * Λ * energyB Λ Y) by
    simp only [Matrix.mul_assoc]]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]


/-! ### Linearity and positivity of `A`, `B` -/

lemma energyA_add (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyA Λ (X + Y) = energyA Λ X + energyA Λ Y := by
  ext b c
  simp only [energyA_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma energyB_add (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyB Λ (X + Y) = energyB Λ X + energyB Λ Y := by
  ext b c
  simp only [energyB_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

lemma energyA_sub (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyA Λ (X - Y) = energyA Λ X - energyA Λ Y := by
  ext b c
  simp only [energyA_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma energyB_sub (Λ : Matrix d d ℂ) (X Y : Matrix (d × d) (d × d) ℂ) :
    energyB Λ (X - Y) = energyB Λ X - energyB Λ Y := by
  ext b c
  simp only [energyB_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma energyA_smul (Λ : Matrix d d ℂ) (a : ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    energyA Λ (a • X) = a • energyA Λ X := by
  ext b c
  simp only [energyA_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma energyB_smul (Λ : Matrix d d ℂ) (a : ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    energyB Λ (a • X) = a • energyB Λ X := by
  ext b c
  simp only [energyB_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma sq_psd {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (A * A).PosSemidef := by
  have : A * A = Aᴴ * A := by rw [hA.1.eq]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self A

lemma povm_le_one {q : ℕ} (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P)
    (i : Fin q) : (1 - P i).PosSemidef := by
  have h : 1 - P i = ∑ k ∈ Finset.univ.erase i, P k := by
    rw [← hP.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    abel
  rw [h]
  exact Matrix.posSemidef_sum _ (fun k _ => hP.1 k)

lemma energy_nonneg (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef)
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) : 0 ≤ energy Λ P := by
  obtain ⟨hform, K, M, hdec⟩ := QuantumCycleColoring.FourColor.lemma_4_2 P hP Λ hΛ
  rw [hform K M hdec]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _

lemma kr_herm (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) :
    (Λ ⊗ₖ conjM Λ)ᴴ = Λ ⊗ₖ conjM Λ := by
  rw [Matrix.conjTranspose_kronecker, hΛ.1.eq, (conjM_psd Λ hΛ).1.eq]

lemma tl_psd (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (X : Matrix (d × d) (d × d) ℂ)
    (hX : X.PosSemidef) : (tl Λ X).PosSemidef := by
  have h := hX.conjTranspose_mul_mul_same (Λ ⊗ₖ conjM Λ)
  rwa [kr_herm Λ hΛ] at h

lemma tl_trace (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    (tl Λ X).trace.re = mass Λ X := by
  rw [tl, Matrix.trace_mul_cycle, Matrix.trace_mul_comm, ← Matrix.mul_kronecker_mul]
  rfl


/-! ### Frobenius-norm facts -/

lemma frob_sq_c {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    ((frobNorm X ^ 2 : ℝ) : ℂ) = Matrix.trace (X * Xᴴ) := by
  unfold frobNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

lemma frob_sq_re {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) :
    frobNorm X ^ 2 = (Matrix.trace (X * Xᴴ)).re := by
  rw [← frob_sq_c, Complex.ofReal_re]

lemma frob_nonneg {m k : Type} [Fintype m] [Fintype k] (X : Matrix m k ℂ) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

lemma frob_eq_of_sq {m k m' k' : Type} [Fintype m] [Fintype k] [Fintype m'] [Fintype k']
    (X : Matrix m k ℂ) (Y : Matrix m' k' ℂ) (h : frobNorm X ^ 2 = frobNorm Y ^ 2) :
    frobNorm X = frobNorm Y := by
  have hx := frob_nonneg X
  have hy := frob_nonneg Y
  nlinarith [sq_nonneg (frobNorm X - frobNorm Y), sq_nonneg (frobNorm X + frobNorm Y)]

/-- Compression by an orthogonal projector does not increase the Frobenius norm. -/
lemma frob_proj_le (Q : Matrix d d ℂ) (hQh : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hQ1 : (1 - Q).PosSemidef) (Y : Matrix d d ℂ) :
    frobNorm (Q * Y * Q) ≤ frobNorm Y := by
  have hQQ' : ∀ X : Matrix d d ℂ, Q * (Q * X) = Q * X := fun X => by
    rw [← Matrix.mul_assoc, hQQ]
  have e1 : (Q * Y * Q) * (Q * Y * Q)ᴴ = Q * (Y * Q * Yᴴ) * Q := by
    simp only [Matrix.conjTranspose_mul, hQh, Matrix.mul_assoc, hQQ']
  have hK1 : (Y * Q * Yᴴ).PosSemidef := by
    have : Y * Q * Yᴴ = (Y * Q) * (Y * Q)ᴴ := by
      simp only [Matrix.conjTranspose_mul, hQh, Matrix.mul_assoc, hQQ']
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have hK2 : (Yᴴ * Y).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have h1 : frobNorm (Q * Y * Q) ^ 2 ≤ frobNorm Y ^ 2 := by
    rw [frob_sq_re, frob_sq_re, e1, Matrix.trace_mul_cycle, hQQ, Matrix.trace_mul_comm]
    have a1 := trace_mul_le (Y * Q * Yᴴ) Q hK1 hQ1
    have a2 : (Y * Q * Yᴴ).trace = (Yᴴ * Y * Q).trace := by
      rw [Matrix.trace_mul_cycle]
    have a3 := trace_mul_le (Yᴴ * Y) Q hK2 hQ1
    have a4 : (Yᴴ * Y).trace = (Y * Yᴴ).trace := Matrix.trace_mul_comm _ _
    rw [a2] at a1
    rw [a4] at a3
    linarith
  have := frob_nonneg (Q * Y * Q)
  have := frob_nonneg Y
  nlinarith

/-! ### Homogeneity of the energy in the weight -/

lemma conjM_smul_real (t : ℝ) (Λ : Matrix d d ℂ) : conjM ((t : ℂ) • Λ) = (t : ℂ) • conjM Λ := by
  ext i j
  simp [conjM, Matrix.smul_apply]

lemma energy_smul_weight (t : ℝ) (Λ : Matrix d d ℂ) (X : Matrix (d × d) (d × d) ℂ) :
    energy ((t : ℂ) • Λ) X = t ^ 6 * energy Λ X := by
  have hA : energyA ((t : ℂ) • Λ) X = ((t : ℂ) ^ 2) • energyA Λ X := by
    ext b c
    simp only [energyA_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hB : energyB ((t : ℂ) • Λ) X = ((t : ℂ) ^ 2) • energyB Λ X := by
    ext b c
    simp only [energyB_apply, conjM_smul_real, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  unfold energy
  rw [hA, hB]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [← Complex.re_ofReal_mul]
  congr 1
  push_cast
  ring

/-! ### The vanishing of a POVM vector -/

lemma mulVec_zero_of_trace {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.PosSemidef) {r : ℕ} (v : Fin r → n → ℂ)
    (h : (A * ∑ k, vecMulVec (v k) (star (v k))).trace.re = 0) (k : Fin r) :
    A *ᵥ v k = 0 := by
  have hterm : ∀ i, (A * vecMulVec (v i) (star (v i))).trace = star (v i) ⬝ᵥ (A *ᵥ v i) := by
    intro i
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at h
  have hnn : ∀ i, 0 ≤ (A * vecMulVec (v i) (star (v i))).trace.re := fun i => by
    rw [hterm]; exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v i))).1
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h k (Finset.mem_univ _)
  have h0 : star (v k) ⬝ᵥ (A *ᵥ v k) = 0 := by
    have h1 := Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg (v k))
    rw [hterm] at hz
    apply Complex.ext
    · simpa using hz
    · simpa using h1.2.symm
  exact (hA.dotProduct_mulVec_zero_iff (v k)).mp h0

/-! ### Lemma 6.7 for a positive definite weight -/

theorem pd_case (P : Fin 4 → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P)
    (Λ : Matrix d d ℂ) (hΛpos : Λ.PosDef) (hΛF : frobNorm Λ = 1)
    (hm : mass Λ (P 0) = 1 / 4) (hE : energy Λ (P 0) = 0) :
    1 / 23328 ≤ ∑ i, energy Λ (P i) := by
  have hΛ : Λ.PosSemidef := hΛpos.posSemidef
  have hΛh : Λᴴ = Λ := hΛ.1.eq
  obtain ⟨U, hP0, ⟨hTrU, -⟩, ⟨hmapU, hmapU'⟩⟩ :=
    QuantumCycleColoring.FourColor.theorem_5_1 (P 0) (hP.1 0) (povm_le_one P hP 0) Λ hΛF hΛpos
      hm hE
  set Q := projMat U with hQ
  set R := projMat Uᗮ with hR
  have hQh : Qᴴ = Q := projMat_herm U
  have hQQ : Q * Q = Q := projMat_idem U
  have hRQ : R = 1 - Q := projMat_orth U
  have hRh : Rᴴ = R := projMat_herm Uᗮ
  have hQ1 : (1 - Q).PosSemidef := by rw [← hRQ]; exact projMat_psd _
  -- `U` and `U^⊥` are `Λ`-invariant, so `Λ` commutes with `Q`
  have hcol : ∀ (W : Submodule ℂ (EuclideanSpace ℂ d)),
      W.map (Matrix.toEuclideanLin Λ) = W → projMat W * (Λ * projMat W) = Λ * projMat W := by
    intro W hW
    apply projMat_mul_self_of_mem
    intro j
    have : (WithLp.toLp 2 (fun i => (Λ * projMat W) i j) : EuclideanSpace ℂ d) =
        Matrix.toEuclideanLin Λ (W.starProjection (EuclideanSpace.single j 1)) := by
      ext i
      simp only [Matrix.mul_apply, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct,
        PiLp.toLp_apply]
      rfl
    have hmem : Matrix.toEuclideanLin Λ (W.starProjection (EuclideanSpace.single j 1)) ∈
        W.map (Matrix.toEuclideanLin Λ) := Submodule.mem_map_of_mem (W.starProjection_apply_mem _)
    rw [hW] at hmem
    rw [this]
    exact hmem
  have hA : Q * (Λ * Q) = Λ * Q := hcol U hmapU
  have hB : R * (Λ * R) = Λ * R := hcol Uᗮ hmapU'
  rw [hRQ] at hB
  have hB' : Q * Λ - Q * (Λ * Q) = 0 := by
    have e : (1 - Q) * (Λ * (1 - Q)) - Λ * (1 - Q) = -(Q * Λ - Q * (Λ * Q)) := by noncomm_ring
    rw [hB, sub_self] at e
    exact neg_eq_zero.mp e.symm
  have hcomm : Q * Λ = Λ * Q := by rw [← hA]; exact sub_eq_zero.mp hB'
  have hΛR : Λ * R = R * Λ := by
    rw [hRQ, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hcomm]
  have hQR : Q * R = 0 := by rw [hRQ, Matrix.mul_sub, Matrix.mul_one, hQQ, sub_self]
  -- the reduced weight `Λ̂ = √2 Λ Π_U`
  have hLQ : (Λ * Q).PosSemidef := by
    have : Λ * Q = Qᴴ * Λ * Q := by
      rw [hQh, hcomm, Matrix.mul_assoc, hQQ]
    rw [this]; exact hΛ.conjTranspose_mul_mul_same Q
  set s : ℝ := Real.sqrt 2 with hs
  have hs0 : (0 : ℂ) ≤ (s : ℂ) := by exact_mod_cast Real.sqrt_nonneg 2
  set Lh : Matrix d d ℂ := (s : ℂ) • (Λ * Q) with hLhdef
  have hLh : Lh.PosSemidef := hLQ.smul hs0
  have hLhF : frobNorm Lh = 1 := by
    have h2 : frobNorm Lh ^ 2 = 1 := by
      rw [frob_sq_re, hLhdef, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hQh, hΛh]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        Complex.star_def, Complex.conj_ofReal]
      have : (Λ * Q * (Q * Λ)).trace = 1 / 2 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q Q, hQQ, ← Matrix.mul_assoc,
          Matrix.trace_mul_cycle]
        exact hTrU
      rw [this]
      have hs2 : (s : ℂ) * (s : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, hs, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
      rw [← mul_assoc, hs2]
      norm_num
    have h0 := frob_nonneg Lh
    nlinarith
  -- `P_0` has zero weighted operator for `Λ̂`
  have htl0 : tl Lh (P 0) = 0 := by
    rw [tl, hP0, projMat_cut, ← hQ, ← hR, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← conjM_mul, ← conjM_mul]
    have : Lh * R = 0 := by rw [hLhdef, Matrix.smul_mul, Matrix.mul_assoc, hQR]; simp
    rw [this, Matrix.zero_mul]
    have hc0 : conjM (0 : Matrix d d ℂ) = 0 := by ext; simp [conjM]
    rw [hc0, Matrix.kronecker_zero]
  have hE01 : energy Lh (P 0 + P 1) = energy Lh (P 1) := by
    have hLhh : Lhᴴ = Lh := hLh.1.eq
    have key : bil Lh (P 0 + P 1) (P 0 + P 1) =
        bil Lh (P 0) (P 0) + bil Lh (P 0) (P 1) + bil Lh (P 1) (P 0) + bil Lh (P 1) (P 1) := by
      simp only [bil, energyA_add, energyB_add, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
      ring
    have z1 : ∀ Y, bil Lh (P 0) Y = 0 := fun Y => by
      rw [bil_eq_B Lh hLhh, htl0, Matrix.zero_mul, Matrix.trace_zero]
    have z2 : ∀ X, bil Lh X (P 0) = 0 := fun X => by
      rw [bil_eq_A, htl0, Matrix.zero_mul, Matrix.trace_zero]
    show (bil Lh (P 0 + P 1) (P 0 + P 1)).re = (bil Lh (P 1) (P 1)).re
    rw [key, z1, z1, z2]
    simp
  -- compression to `U ⊗ Ū` lowers the energy
  have hcomp : ∀ i : Fin 4, i ≠ 0 → energy (Λ * Q) (P i) ≤ energy Λ (P i) := by
    intro i hi
    obtain ⟨hform, K, M, hdec⟩ := QuantumCycleColoring.FourColor.lemma_4_2 (P i) (hP.1 i) Λ hΛ
    have hform' := (QuantumCycleColoring.FourColor.lemma_4_2 (P i) (hP.1 i) (Λ * Q) hLQ).1
    rw [hform K M hdec, hform' K M hdec]
    -- every `M_k` satisfies `Q M_k R = 0`
    have htr : (P 0 * P i).trace.re = 0 := by
      have hrest : (1 - P 0 - P i).PosSemidef := by
        have h : 1 - P 0 - P i = ∑ k ∈ (Finset.univ.erase 0).erase i, P k := by
          rw [← hP.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 4)),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
          abel
        rw [h]; exact Matrix.posSemidef_sum _ (fun k _ => hP.1 k)
      have h1 := trace_mul_psd (P 0) (1 - P 0 - P i) (hP.1 0) hrest
      have h2 := trace_mul_psd (P 0) (P i) (hP.1 0) (hP.1 i)
      have hidem : P 0 * P 0 = P 0 := by rw [hP0]; exact projMat_idem _
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, hidem, sub_self, zero_sub,
        Matrix.trace_neg, Complex.neg_re] at h1
      linarith
    have hMk : ∀ k, Q * M k * R = 0 := by
      intro k
      have hv : P 0 *ᵥ vecM (M k) = 0 := by
        rw [hdec] at htr
        exact mulVec_zero_of_trace (P 0) (hP.1 0) (fun k => vecM (M k)) htr k
      rw [hP0, projMat_cut, ← hQ, ← hR] at hv
      have := kron_mulVec_vec Q R (M k)
      rw [this, hRh] at hv
      ext a b
      have := congrFun hv (a, b)
      simpa [vecM] using this
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    have hid : (Λ * Q) * M k * (Λ * Q) * M l * (Λ * Q) = Q * (Λ * M k * Λ * M l * Λ) * Q := by
      have hsplit : Λ = Λ * Q + Λ * R := by
        rw [← Matrix.mul_add, hRQ, add_sub_cancel, Matrix.mul_one]
      have hzero : (Λ * Q) * M k * (Λ * R) = 0 := by
        rw [hΛR]
        calc Λ * Q * M k * (R * Λ) = Λ * (Q * M k * R) * Λ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hMk k]; simp
      have h1 : Q * (Λ * M k * Λ * M l * Λ) * Q = (Λ * Q) * M k * Λ * M l * (Λ * Q) := by
        simp only [← Matrix.mul_assoc]
        rw [hcomm]
      rw [h1]
      conv_rhs => rw [show (Λ * Q) * M k * Λ * M l * (Λ * Q) =
        (Λ * Q) * M k * (Λ * Q + Λ * R) * M l * (Λ * Q) by rw [← hsplit]]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hzero, Matrix.zero_mul, Matrix.zero_mul,
        add_zero]
    rw [hid]
    have hle := frob_proj_le Q hQh hQQ hQ1 (Λ * M k * Λ * M l * Λ)
    have h0 := frob_nonneg (Q * (Λ * M k * Λ * M l * Λ) * Q)
    nlinarith
  -- Theorem B.1 for the 3-outcome POVM `(P_0 + P_1, P_2, P_3)` and the weight `Λ̂`
  set P3 : Fin 3 → Matrix (d × d) (d × d) ℂ := ![P 0 + P 1, P 2, P 3] with hP3
  have hP3p : FuchsVdGraaf.IsPOVM P3 := by
    refine ⟨fun x => ?_, ?_⟩
    · fin_cases x
      · exact (hP.1 0).add (hP.1 1)
      · exact hP.1 2
      · exact hP.1 3
    · rw [Fin.sum_univ_three, ← hP.2, Fin.sum_univ_four]
      rfl
  have hB1 := (QuantumCycleColoring.FourColor.Supplement.theorem_B_1 Lh hLh hLhF).2 P3 hP3p
  rw [Fin.sum_univ_three] at hB1
  have e0 : P3 0 = P 0 + P 1 := rfl
  have e1 : P3 1 = P 2 := rfl
  have e2 : P3 2 = P 3 := rfl
  rw [e0, e1, e2, hE01, hLhdef, energy_smul_weight, energy_smul_weight, energy_smul_weight] at hB1
  have hs6 : s ^ 6 = 8 := by
    have : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = 8 := by rw [this]; norm_num
  rw [hs6] at hB1
  have c1 := hcomp 1 (by decide)
  have c2 := hcomp 2 (by decide)
  have c3 := hcomp 3 (by decide)
  rw [Fin.sum_univ_four, hE]
  linarith

/-! ### Reduction to a positive definite weight -/

lemma conjM_conjTranspose {m n : Type} (A : Matrix m n ℂ) : conjM Aᴴ = (conjM A)ᴴ := by
  ext i j; simp [conjM, Matrix.conjTranspose_apply]

lemma conjM_mul' {m n p : Type} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    conjM (A * B) = conjM A * conjM B := by
  ext i j
  simp [conjM, Matrix.mul_apply, map_sum]

lemma kron_mulVec_vec' {m n : Type} [Fintype n] (A B : Matrix m n ℂ) (X : Matrix n n ℂ) :
    (A ⊗ₖ conjM B) *ᵥ vecM X = vecM (A * X * Bᴴ) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, vecM,
    conjM, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma frob_iso {d' : Type} [Fintype d'] [DecidableEq d'] (V : Matrix d d' ℂ) (hV : Vᴴ * V = 1)
    (X : Matrix d' d' ℂ) : frobNorm (V * X * Vᴴ) = frobNorm X := by
  apply frob_eq_of_sq
  rw [frob_sq_re, frob_sq_re]
  congr 1
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (V * X * Vᴴ * (V * (Xᴴ * Vᴴ))).trace = (V * (X * (Vᴴ * V) * Xᴴ) * Vᴴ).trace := by
        simp only [Matrix.mul_assoc]
    _ = (V * (X * Xᴴ) * Vᴴ).trace := by rw [hV, Matrix.mul_one]
    _ = (Vᴴ * V * (X * Xᴴ)).trace := Matrix.trace_mul_cycle _ _ _
    _ = (X * Xᴴ).trace := by rw [hV, Matrix.one_mul]

lemma mass_sum_lin {K : ℕ} (Λ : Matrix d d ℂ) (X : Fin K → Matrix (d × d) (d × d) ℂ) :
    mass Λ (∑ k, X k) = ∑ k, mass Λ (X k) := by
  simp only [mass, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

lemma mass_ketBra (Λ : Matrix d d ℂ) (hΛh : Λᴴ = Λ) (M : Matrix d d ℂ) :
    mass Λ (ketBra (vecM M)) = frobNorm (Λ * M * Λ) ^ 2 := by
  rw [← tl_trace, frob_sq_re]
  congr 1
  have hkr : (Λ ⊗ₖ conjM Λ)ᴴ = Λ ⊗ₖ conjM Λ := by
    rw [Matrix.conjTranspose_kronecker, hΛh, conjM_herm _ hΛh]
  have hw : (Λ ⊗ₖ conjM Λ) *ᵥ vecM M = vecM (Λ * M * Λ) := by rw [kron_mulVec_vec, hΛh]
  have h1 : tl Λ (ketBra (vecM M)) =
      vecMulVec (vecM (Λ * M * Λ)) (star (vecM (Λ * M * Λ))) := by
    rw [tl, ketBra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hw, ← hw, Matrix.star_mulVec, hkr]
  rw [h1]
  simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, vecM, Pi.star_apply]

lemma transfer {d' : Type} [Fintype d'] [DecidableEq d'] (V : Matrix d d' ℂ) (hV : Vᴴ * V = 1)
    (L : Matrix d' d' ℂ) (hL : L.PosSemidef) (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef)
    (hΛV : Λ = V * L * Vᴴ) (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) :
    energy L ((V ⊗ₖ conjM V)ᴴ * P * (V ⊗ₖ conjM V)) = energy Λ P ∧
    mass L ((V ⊗ₖ conjM V)ᴴ * P * (V ⊗ₖ conjM V)) = mass Λ P := by
  set W := V ⊗ₖ conjM V with hW
  obtain ⟨hform, K, M, hdec⟩ := QuantumCycleColoring.FourColor.lemma_4_2 P hP Λ hΛ
  set M' : Fin K → Matrix d' d' ℂ := fun k => Vᴴ * M k * V with hM'
  have hWv : ∀ X : Matrix d d ℂ, Wᴴ *ᵥ vecM X = vecM (Vᴴ * X * V) := by
    intro X
    rw [hW, Matrix.conjTranspose_kronecker, ← conjM_conjTranspose, kron_mulVec_vec',
      Matrix.conjTranspose_conjTranspose]
  have hket : ∀ X : Matrix d d ℂ, Wᴴ * ketBra (vecM X) * W = ketBra (vecM (Vᴴ * X * V)) := by
    intro X
    rw [ketBra, ketBra, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hWv, ← hWv,
      Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  have hdec' : Wᴴ * P * W = ∑ k, ketBra (vecM (M' k)) := by
    rw [hdec, Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => hket (M k)
  have hP' : (Wᴴ * P * W).PosSemidef := hP.conjTranspose_mul_mul_same W
  have hform' := (QuantumCycleColoring.FourColor.lemma_4_2 _ hP' L hL).1 K M' hdec'
  have hprod : ∀ X Y : Matrix d d ℂ, Λ * X * Λ * Y * Λ =
      V * (L * (Vᴴ * X * V) * L * (Vᴴ * Y * V) * L) * Vᴴ := by
    intro X Y; rw [hΛV]; simp only [Matrix.mul_assoc]
  have hprod2 : ∀ X : Matrix d d ℂ, Λ * X * Λ = V * (L * (Vᴴ * X * V) * L) * Vᴴ := by
    intro X; rw [hΛV]; simp only [Matrix.mul_assoc]
  constructor
  · rw [hform', hform K M hdec]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hprod, frob_iso V hV]
  · rw [hdec', mass_sum_lin, hdec, mass_sum_lin]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mass_ketBra L hL.1.eq, mass_ketBra Λ hΛ.1.eq, hprod2, frob_iso V hV]

lemma support_decomp (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) :
    ∃ (d' : Type) (_ : Fintype d') (_ : DecidableEq d') (V : Matrix d d' ℂ)
      (L : Matrix d' d' ℂ), Vᴴ * V = 1 ∧ Λ = V * L * Vᴴ ∧ L.PosDef := by
  classical
  set hH := hΛ.1 with hHdef
  set U : Matrix d d ℂ := (hH.eigenvectorUnitary : Matrix d d ℂ) with hU
  set ev := hH.eigenvalues with hev
  refine ⟨{i : d // 0 < ev i}, inferInstance, inferInstance, Matrix.of fun a i => U a i.1,
    Matrix.diagonal (fun i => ((ev i.1 : ℝ) : ℂ)), ?_, ?_, ?_⟩
  · have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    ext i j
    have := congrFun (congrFun hUU i.1) j.1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Subtype.ext_iff,
      Matrix.of_apply]
    exact this
  · have hspec : Λ = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * star U := by
      have := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      exact this
    ext a b
    have e1 : Λ a b = ∑ i, U a i * ((ev i : ℝ) : ℂ) * star (U b i) := by
      rw [hspec, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.star_apply, Function.comp_apply]
      rfl
    rw [e1, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hzero : ∀ i ∈ (Finset.univ : Finset d), U a i * ((ev i : ℝ) : ℂ) * star (U b i) ≠ 0 →
        0 < ev i := by
      intro i _ hi
      rcases lt_or_eq_of_le (hΛ.eigenvalues_nonneg i) with h | h
      · exact h
      · exfalso; apply hi; rw [hev, ← h]; simp
    rw [← Finset.sum_filter_of_ne hzero]
    exact Finset.sum_subtype _ (fun i => by simp) _
  · exact Matrix.PosDef.diagonal (fun i => by exact_mod_cast i.2)

end QuantumCycleColoring.FourColor.L67

open QuantumCycleColoring.FourColor.L67

/-- Lemma 6.7, p.44 (Gur–Li, STOC 2027 #515). There is a universal `c > 0` such that: for
every 4-outcome POVM `{P_i}` on `ℂ^d ⊗ ℂ^d` and PSD `Λ` with `‖Λ‖_F = 1`, if `m_Λ(P_1) = 1/4` and
`E_Λ(P_1) = 0`, then `∑_{i=1}^4 E_Λ(P_i) ≥ c`. Outcome `1` of the paper is `0 : Fin 4`. -/
theorem solution : ∃ c : ℝ, 0 < c ∧
    ∀ (d : Type) [Fintype d] [DecidableEq d] (P : Fin 4 → Matrix (d × d) (d × d) ℂ),
      FuchsVdGraaf.IsPOVM P →
      ∀ (Λ : Matrix d d ℂ), Λ.PosSemidef → frobNorm Λ = 1 →
      mass Λ (P 0) = 1 / 4 → energy Λ (P 0) = 0 →
      c ≤ ∑ i, energy Λ (P i) := by
  refine ⟨1 / 23328, by norm_num, ?_⟩
  intro d _ _ P hP Λ hΛ hΛF hm hE
  obtain ⟨d', _, _, V, L, hV, hΛV, hLpos⟩ := support_decomp Λ hΛ
  set W := V ⊗ₖ conjM V with hW
  set P' : Fin 4 → Matrix (d' × d') (d' × d') ℂ := fun i => Wᴴ * P i * W with hP'def
  have hWW : Wᴴ * W = 1 := by
    rw [hW, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hV, ← conjM_conjTranspose,
      ← conjM_mul', hV, conjM_one, Matrix.one_kronecker_one]
  have hP' : FuchsVdGraaf.IsPOVM P' := by
    refine ⟨fun i => (hP.1 i).conjTranspose_mul_mul_same W, ?_⟩
    simp only [hP'def]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, hP.2, Matrix.mul_one, hWW]
  have hLF : frobNorm L = 1 := by rw [← frob_iso V hV L, ← hΛV, hΛF]
  have htr := fun i => transfer V hV L hLpos.posSemidef Λ hΛ hΛV (P i) (hP.1 i)
  have h := pd_case P' hP' L hLpos hLF (by rw [(htr 0).2, hm]) (by rw [(htr 0).1, hE])
  calc (1 / 23328 : ℝ) ≤ ∑ i, energy L (P' i) := h
    _ = ∑ i, energy Λ (P i) := Finset.sum_congr rfl fun i _ => (htr i).1
