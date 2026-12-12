-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Information100.P60.product_stein
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T11:13:22.810781+00:00
-- url     : https://prove2.me/submissions/7d532d77-001b-4d75-a44a-2ee2ac903aeb

import Definitions.hex_41.hex_28.Def_QAlgorithms_Papers_Independent_Information100_P60
import Theorems.hex_24.hex_80.Thm_QAlgorithms_Papers_Independent_Intakenext100_P45_traceInequality

noncomputable section

open QAlgorithms QAlgorithms.Papers.Independent.Information100.P60 Matrix
open scoped Matrix ComplexConjugate MatrixOrder ComplexOrder ENNReal

namespace ProductStein

set_option backward.isDefEq.respectTransparency false

attribute [local instance] Classical.propDecidable Classical.decEq

local instance (priority := 2000) {V I : Type*} : DecidableEq (V → I) := Classical.decEq _

section Tensor

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]

/-- The entrywise tensor construction in a chosen indexing of the tensor register. -/
private def matTensor (e : J ≃ (V → I)) (A : V → Mat I) : Mat J :=
  Matrix.of fun x y => ∏ i, A i (e x i) (e y i)

private theorem mul_matTensor (e : J ≃ (V → I)) (A B : V → Mat I) :
    matTensor e A * matTensor e B = matTensor e (fun i => A i * B i) := by
  ext x z
  simp only [matTensor, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  trans ∑ y : V → I, ∏ i, A i (e x i) (y i) * B i (y i) (e z i)
  · exact e.sum_comp (fun y => ∏ i, A i (e x i) (y i) * B i (y i) (e z i))
  · exact (Fintype.prod_sum (fun i j => A i (e x i) j * B i j (e z i))).symm

private theorem star_matTensor (e : J ≃ (V → I)) (A : V → Mat I) :
    (matTensor e A)ᴴ = matTensor e (fun i => (A i)ᴴ) := by
  ext x z
  simp [matTensor, Matrix.conjTranspose_apply]

private theorem diag_matTensor (e : J ≃ (V → I)) (a : V → I → ℝ) :
    matTensor e (fun i => diagonal fun x => (a i x : ℂ)) =
      diagonal fun x => ((∏ i, a i (e x i) : ℝ) : ℂ) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [matTensor, Complex.ofReal_prod]
  · have hy : ∃ i, e x i ≠ e y i := by
      by_contra! heq
      exact h (e.injective (funext heq))
    obtain ⟨i, hi⟩ := hy
    simp only [Matrix.diagonal_apply_ne _ h, matTensor, Matrix.of_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

private theorem one_matTensor (e : J ≃ (V → I)) : matTensor e (fun _ => (1 : Mat I)) = 1 := by
  simpa [← Matrix.diagonal_one] using diag_matTensor e (fun _ _ => 1)

private theorem trace_matTensor (e : J ≃ (V → I)) (A : V → Mat I) :
    (matTensor e A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, matTensor, Matrix.of_apply]
  rw [Fintype.prod_sum (fun i x => A i x x)]
  exact e.sum_comp (fun x => ∏ i, A i (x i) (x i))

set_option backward.isDefEq.respectTransparency false in
private theorem psdFactor {K : Type*} [Fintype K] {X : Mat K} (hX : X.PosSemidef) :
    ∃ B : Mat K, X = Bᴴ * B := by
  refine ⟨CFC.sqrt X, ?_⟩
  have hs : IsSelfAdjoint (CFC.sqrt X) := (CFC.sqrt_nonneg X).isSelfAdjoint
  rw [← Matrix.star_eq_conjTranspose, hs.star_eq, CFC.sqrt_mul_sqrt_self X hX.nonneg]

private theorem psd_matTensor (e : J ≃ (V → I)) {A : V → Mat I}
    (hA : ∀ i, (A i).PosSemidef) : (matTensor e A).PosSemidef := by
  choose B hB using fun i => psdFactor (hA i)
  have heq : matTensor e A = (matTensor e B)ᴴ * matTensor e B := by
    rw [star_matTensor, mul_matTensor]
    congr 1
    exact funext hB
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem density_matTensor (e : J ≃ (V → I)) {A : V → Mat I}
    (hA : ∀ i, IsDensityMatrix (A i)) : IsDensityMatrix (matTensor e A) :=
  ⟨psd_matTensor e (fun i => (hA i).1), by rw [trace_matTensor]; simp [(hA _).2]⟩

private def tensorUnitary (e : J ≃ (V → I)) (U : V → Matrix.unitaryGroup I ℂ) :
    Matrix.unitaryGroup J ℂ :=
  ⟨matTensor e (fun i => U i), Matrix.mem_unitaryGroup_iff.mpr (by
    rw [Matrix.star_eq_conjTranspose, star_matTensor, mul_matTensor, ← one_matTensor e]
    congr 1
    funext i
    exact Matrix.mem_unitaryGroup_iff.mp (U i).2)⟩

end Tensor

/-- Combining reference and input indices at each use. -/
private def groupRegisters {r a k : ℕ} : Reg r a k ≃ (Fin k → Fin r × Fin a) :=
  (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin r) (fun _ => Fin a)).symm

private theorem probe_density {r a k : ℕ} {tau : Fin k → Mat (Fin r × Fin a)}
    (ht : ∀ i, IsDensityMatrix (tau i)) : IsDensityMatrix (productProbe tau) :=
  density_matTensor groupRegisters ht

section Channels

variable {a b r k : ℕ}

private theorem channel_entry (Φ : Maps a b) (A : Mat (Fin a)) (y y' : Fin b) :
    Φ A y y' = ∑ z, ∑ z', A z z' * Φ (Matrix.single z z' 1) y y' := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ => ?_
  rw [show Matrix.single z z' (A z z') = A z z' • Matrix.single z z' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

private theorem output_probe (Φ : Maps a b) (tau : Fin k → Mat (Fin r × Fin a)) :
    output r k Φ (productProbe tau) =
      productProbe (fun i => idTensorSuperop (R := Fin r) (Φ : Superop (Fin a) (Fin b)) (tau i)) := by
  ext x y
  let term (i : Fin k) (u v : Fin a) :=
    tau i (x.1 i,u) (y.1 i,v) * Φ (Matrix.single u v 1) (x.2 i) (y.2 i)
  change (∑ u : Fin k → Fin a, ∑ v : Fin k → Fin a,
      (∏ i, tau i (x.1 i,u i) (y.1 i,v i)) *
      ∏ i, Φ (Matrix.single (u i) (v i) 1) (x.2 i) (y.2 i)) =
    ∏ i, Φ (Matrix.of fun u v => tau i (x.1 i,u) (y.1 i,v)) (x.2 i) (y.2 i)
  simp only [channel_entry Φ (Matrix.of fun u v => tau _ (_,u) (_,v)), Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  change (∑ u : Fin k → Fin a, ∑ v : Fin k → Fin a, ∏ i, term i (u i) (v i)) =
    ∏ i, ∑ u, ∑ v, term i u v
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u _ => (Fintype.prod_sum _).symm

end Channels

section Spectral

open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I]

private def realDiag (a : I → ℝ) : Mat I := diagonal (fun i => (a i : ℂ))

private def conjU (U : Matrix.unitaryGroup I ℂ) (X : Mat I) : Mat I :=
  (U : Mat I) * X * (U : Mat I)ᴴ

private theorem unitary_left (U : Matrix.unitaryGroup I ℂ) : (U : Mat I)ᴴ * U = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

private theorem unitary_right (U : Matrix.unitaryGroup I ℂ) : (U : Mat I) * (U : Mat I)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

private theorem trace_conjU (U : Matrix.unitaryGroup I ℂ) (X : Mat I) : (conjU U X).trace = X.trace := by
  rw [conjU, Matrix.trace_mul_comm, ← mul_assoc, unitary_left, one_mul]

private theorem conjU_psd (U : Matrix.unitaryGroup I ℂ) {X : Mat I} (hX : X.PosSemidef) :
    (conjU U X).PosSemidef := hX.mul_mul_conjTranspose_same _

private theorem diag_psd {a : I → ℝ} (ha : ∀ i, 0 ≤ a i) : (realDiag a).PosSemidef := by
  rw [realDiag, Matrix.posSemidef_diagonal_iff]
  exact fun i => RCLike.ofReal_nonneg.mpr (ha i)

private def diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I where
  toFun := realDiag
  map_one' := by simp [realDiag, ← Matrix.diagonal_one]
  map_mul' a b := by simp [realDiag, Matrix.diagonal_mul_diagonal, Pi.mul_apply]
  map_zero' := by simp [realDiag]
  map_add' a b := by simp [realDiag, ← Matrix.diagonal_add, Pi.add_apply]
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [realDiag, Matrix.diagonal, Matrix.algebraMap_matrix_apply, h]
  map_star' a := by simp [realDiag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Pi.star_apply]

private theorem cfc_diag (a : I → ℝ) (f : ℝ → ℝ) :
    cfc f (realDiag a) = realDiag (fun i => f (a i)) := by
  let A := realDiag a
  have hA : IsSelfAdjoint A := by
    simp [A, IsSelfAdjoint, realDiag, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  have ha (i : I) : a i ∈ spectrum ℝ A := by
    apply spectrum.of_algebraMap_mem ℂ
    change (a i : ℂ) ∈ spectrum ℂ (diagonal fun j => (a j : ℂ))
    rw [spectrum_diagonal]
    exact ⟨i, rfl⟩
  let ev : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] (I → ℝ) :=
    { toFun := fun f i => f ⟨a i, ha i⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  let F : C(spectrum ℝ A, ℝ) →⋆ₐ[ℝ] Mat I := diagHom.comp ev
  have hF : Continuous F := by
    change Continuous (fun f : C(spectrum ℝ A, ℝ) => realDiag (fun i => f ⟨a i, ha i⟩))
    have hdiag : Continuous (diagHom : (I → ℝ) →⋆ₐ[ℝ] Mat I) := by
      change Continuous (diagHom (I := I)).toAlgHom.toLinearMap
      exact LinearMap.continuous_of_finiteDimensional _
    exact hdiag.comp (continuous_pi fun i => continuous_eval_const (⟨a i, ha i⟩ : spectrum ℝ A))
  rw [cfc_apply f A hA ((Set.toFinite _).continuousOn _),
    cfcHom_eq_of_continuous_of_map_id hA F hF rfl]
  rfl

private theorem cfc_conjDiag (U : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (f : ℝ → ℝ) :
    cfc f (conjU U (realDiag a)) = conjU U (realDiag (fun i => f (a i))) := by
  let F := (Unitary.conjStarAlgAut ℝ (Mat I) U).toStarAlgHom
  have hx : (realDiag a).IsHermitian := by
    simp [realDiag, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  have hy : (conjU U (realDiag a)).IsHermitian := Matrix.isHermitian_mul_mul_conjTranspose _ hx
  rw [← cfc_diag]
  exact (F.map_cfc f (realDiag a) ((Set.toFinite _).continuousOn _) (by
    change Continuous F.toAlgHom.toLinearMap
    exact LinearMap.continuous_of_finiteDimensional _) hx.isSelfAdjoint hy.isSelfAdjoint).symm

private def weightDiag (U : Matrix.unitaryGroup I ℂ) (A : Mat I) (i : I) : ℝ :=
  (((U : Mat I)ᴴ * A * (U : Mat I)) i i).re

private theorem weight_nonneg (U : Matrix.unitaryGroup I ℂ) {A : Mat I} (hA : A.PosSemidef) (i : I) :
    0 ≤ weightDiag U A i :=
  (Complex.nonneg_iff.mp (hA.conjTranspose_mul_mul_same (U : Mat I)).diag_nonneg).1

private theorem weight_sum (U : Matrix.unitaryGroup I ℂ) (A : Mat I) :
    ∑ i, weightDiag U A i = A.trace.re := by
  rw [show ∑ i, weightDiag U A i = (((U : Mat I)ᴴ * A * (U : Mat I)).trace).re by
    exact (map_sum Complex.reCLM _ _).symm]
  rw [Matrix.trace_mul_comm, ← mul_assoc, unitary_right, one_mul]

private theorem trace_conjDiag (U : Matrix.unitaryGroup I ℂ) (A : Mat I) (a : I → ℝ) :
    (A * conjU U (realDiag a)).trace.re = ∑ i, weightDiag U A i * a i := by
  have heq : A * conjU U (realDiag a) = (A * (U : Mat I) * realDiag a) * (U : Mat I)ᴴ := by
    simp only [conjU, mul_assoc]
  rw [heq, Matrix.trace_mul_comm (A * (U : Mat I) * realDiag a) (U : Mat I)ᴴ,
    show (U : Mat I)ᴴ * (A * (U : Mat I) * realDiag a) =
      ((U : Mat I)ᴴ * A * (U : Mat I)) * realDiag a by simp only [mul_assoc]]
  simp [Matrix.trace, Matrix.diag, realDiag, Matrix.mul_diagonal, weightDiag, Complex.mul_re]

private theorem trace_cfc_basis (U : Matrix.unitaryGroup I ℂ) (A : Mat I) (b : I → ℝ) (f : ℝ → ℝ) :
    (A * cfc f (conjU U (realDiag b))).trace.re = ∑ i, weightDiag U A i * f (b i) := by
  rw [cfc_conjDiag, trace_conjDiag]

private lemma weight_self (U : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (i : I) :
    weightDiag U (conjU U (realDiag a)) i = a i := by
  unfold weightDiag conjU
  have h : (U : Mat I)ᴴ * ((U : Mat I) * realDiag a * (U : Mat I)ᴴ) * (U : Mat I) =
      ((U : Mat I)ᴴ * (U : Mat I)) * realDiag a * ((U : Mat I)ᴴ * (U : Mat I)) := by
    noncomm_ring
  rw [h, unitary_left, one_mul, mul_one]
  simp [realDiag]

private lemma kernel_weight (U : Matrix.unitaryGroup I ℂ) (b : I → ℝ) {A : Mat I}
    (hA : A.PosSemidef) :
    LinearMap.ker (conjU U (realDiag b)).mulVecLin ≤ LinearMap.ker A.mulVecLin ↔
      ∀ j, b j = 0 → weightDiag U A j = 0 := by
  let W := (U : Mat I)
  have basis_mul (v : I → ℂ) : (conjU U (realDiag b)) *ᵥ (W *ᵥ v) = W *ᵥ (realDiag b *ᵥ v) := by
    rw [conjU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec v Wᴴ W,
      unitary_left, Matrix.one_mulVec]
  have w_inv (x : I → ℂ) : W *ᵥ (Wᴴ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, unitary_right, Matrix.one_mulVec]
  have winj : Function.Injective (fun x : I → ℂ => W *ᵥ x) := by
    intro x y h
    have heq := congrArg (fun v => Wᴴ *ᵥ v) h
    simpa [Matrix.mulVec_mulVec, W, unitary_left] using heq
  have weight_coord (j : I) :
      Matrix.vecMul (star (W *ᵥ Pi.single j (1 : ℂ))) A ⬝ᵥ (W *ᵥ Pi.single j (1 : ℂ)) =
        (Wᴴ * A * W) j j := by
    rw [Matrix.star_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    simp
  have hw_eq (j : I) : weightDiag U A j = 0 ↔ A *ᵥ (W *ᵥ Pi.single j (1 : ℂ)) = 0 := by
    have key : (Wᴴ * A * W) j j = (weightDiag U A j : ℂ) := by
      have hp := (hA.conjTranspose_mul_mul_same W).diag_nonneg (i := j)
      exact ((Complex.nonneg_iff.mp hp).2 ▸ Complex.re_add_im _).symm.trans (by simp [weightDiag, W])
    rw [← Complex.ofReal_inj, Complex.ofReal_zero, ← key, ← weight_coord,
      ← Matrix.dotProduct_mulVec]
    exact hA.dotProduct_mulVec_zero_iff _
  change (∀ ⦃x : I → ℂ⦄, x ∈ LinearMap.ker (conjU U (realDiag b)).mulVecLin →
    x ∈ LinearMap.ker A.mulVecLin) ↔ _
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h j hj
    apply (hw_eq j).mpr
    apply h
    rw [basis_mul]
    have hzero : realDiag b *ᵥ Pi.single j (1 : ℂ) = 0 := by
      ext i
      by_cases hi : i = j
      · subst i; simp [realDiag, Matrix.mulVec_diagonal, hj]
      · simp [realDiag, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hi]
    simp [hzero]
  · intro h x hx
    let v := Wᴴ *ᵥ x
    have hx' : realDiag b *ᵥ v = 0 := by
      apply winj
      simpa only [← basis_mul, v, w_inv, Matrix.mulVec_zero] using hx
    have hcol (j : I) : (A * W) *ᵥ Pi.single j (1 : ℂ) = 0 ∨ v j = 0 := by
      by_cases hj : b j = 0
      · exact Or.inl (by rw [← Matrix.mulVec_mulVec]; exact (hw_eq j).mp (h j hj))
      · apply Or.inr
        have := congrFun hx' j
        simp [realDiag, Matrix.mulVec_diagonal, hj] at this
        exact this
    rw [← w_inv x, Matrix.mulVec_mulVec]
    change (A * W) *ᵥ v = 0
    ext i
    apply Finset.sum_eq_zero
    intro j _
    rcases hcol j with hzero | hzero
    · have hj := congrFun hzero i
      simpa using congrArg (fun z : ℂ => z * v j) (by simpa using hj : (A * W) i j = 0)
    · simp [hzero]

end Spectral

section Entropy

variable {I : Type*} [Fintype I]

private def entropyTrace (A B : Mat I) : ℝ :=
  (cfc (fun x : ℝ => x * Real.log x) A - A * cfc Real.log B).trace.re

private theorem cfc_xlog (A : Mat I) (hA : A.IsHermitian) :
    cfc (fun x : ℝ => x * Real.log x) A = A * cfc Real.log A := by
  have hh (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := by
    rw [hA.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range _).continuousOn _
  rw [cfc_mul (fun x : ℝ => x) Real.log A (hh _) (hh _), cfc_id' ℝ A hA.isSelfAdjoint]

private def overlap (U W : Matrix.unitaryGroup I ℂ) (j i : I) : ℝ :=
  Complex.normSq (((W : Mat I)ᴴ * (U : Mat I)) j i)

private lemma overlap_nonneg (U W : Matrix.unitaryGroup I ℂ) (j i : I) :
    0 ≤ overlap U W j i := Complex.normSq_nonneg _

private lemma overlap_col (U W : Matrix.unitaryGroup I ℂ) (i : I) :
    ∑ j, overlap U W j i = 1 := by
  let V := (W : Mat I)ᴴ * (U : Mat I)
  have huv : Vᴴ * V = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      mul_assoc, ← mul_assoc (W : Mat I), unitary_right, one_mul, unitary_left]
  have h := congrArg (fun m : Mat I => (m i i).re) huv
  change ∑ j, Complex.normSq (V j i) = 1
  rw [Matrix.mul_apply (M := Vᴴ)] at h
  simpa only [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h

private lemma overlap_row (U W : Matrix.unitaryGroup I ℂ) (j : I) :
    ∑ i, overlap U W j i = 1 := by
  let V := (W : Mat I)ᴴ * (U : Mat I)
  have huv : V * Vᴴ = 1 := by
    dsimp [V]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      mul_assoc, ← mul_assoc (U : Mat I), unitary_right, one_mul, unitary_left]
  have h := congrArg (fun m : Mat I => (m j j).re) huv
  change ∑ i, Complex.normSq (V j i) = 1
  rw [Matrix.mul_apply (M := V)] at h
  simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h

private lemma weight_overlap (U W : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (j : I) :
    weightDiag W (conjU U (realDiag a)) j = ∑ i, overlap U W j i * a i := by
  let V := (W : Mat I)ᴴ * (U : Mat I)
  have heq : (W : Mat I)ᴴ * conjU U (realDiag a) * (W : Mat I) = V * realDiag a * Vᴴ := by
    rw [conjU, show Vᴴ = (U : Mat I)ᴴ * (W : Mat I) by simp [V, Matrix.conjTranspose_mul]]
    dsimp only [V]
    noncomm_ring
  rw [weightDiag, heq, Matrix.mul_apply]
  simp only [realDiag, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.re_sum,
    Complex.star_def, overlap, V]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_right_comm, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma trace_log_weight (U : Matrix.unitaryGroup I ℂ) (a : I → ℝ) (A : Mat I) :
    (A * cfc Real.log (conjU U (realDiag a))).trace.re =
      ∑ i, weightDiag U A i * Real.log (a i) := trace_cfc_basis U A a _

private lemma entropy_spectral (U W : Matrix.unitaryGroup I ℂ) (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    entropyTrace (conjU U (realDiag a)) (conjU W (realDiag b)) =
      ∑ j, ∑ i, (overlap U W j i * a i) * (Real.log (a i) - Real.log (b j)) := by
  let A := conjU U (realDiag a)
  unfold entropyTrace
  rw [Matrix.trace_sub, Complex.sub_re, cfc_xlog A (conjU_psd U (diag_psd ha)).isHermitian,
    trace_log_weight, trace_log_weight]
  dsimp only [A]
  simp only [weight_self, weight_overlap, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun j i => overlap U W j i * a i * Real.log (a i))]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [mul_assoc (overlap U W _ i)]
  rw [← Finset.sum_mul, overlap_col, one_mul]

private lemma entropyTrace_nonneg {A B : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) : 0 ≤ entropyTrace A B := by
  let U := hA.1.isHermitian.eigenvectorUnitary
  let W := hB.1.isHermitian.eigenvectorUnitary
  let a := hA.1.isHermitian.eigenvalues
  let b := hB.1.isHermitian.eigenvalues
  have ea : A = conjU U (realDiag a) := hA.1.isHermitian.spectral_theorem
  have eb : B = conjU W (realDiag b) := hB.1.isHermitian.spectral_theorem
  have ha : ∀ i, 0 ≤ a i := hA.1.eigenvalues_nonneg
  have hb : ∀ j, 0 ≤ b j := hB.1.eigenvalues_nonneg
  have hsum_a : ∑ i, a i = 1 := by
    rw [← Complex.one_re, ← hA.2, ea, trace_conjU]
    simp [realDiag, Matrix.trace_diagonal]
  have hsum_b : ∑ j, b j = 1 := by
    rw [← Complex.one_re, ← hB.2, eb, trace_conjU]
    simp [realDiag, Matrix.trace_diagonal]
  have hp (j i : I) (hj : b j = 0) : overlap U W j i * a i = 0 := by
    have hz := (kernel_weight W b hA.1).mp (eb ▸ h) j hj
    rw [ea, weight_overlap] at hz
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (overlap_nonneg U W j i) (ha i))).mp
      hz i (Finset.mem_univ i)
  rw [ea, eb, entropy_spectral U W a b ha]
  have hterm (i j : I) : overlap U W j i * a i - overlap U W j i * b j ≤
      (overlap U W j i * a i) * (Real.log (a i) - Real.log (b j)) := by
    rcases (ha i).eq_or_lt with hi | hi
    · simp only [← hi, mul_zero, zero_mul, zero_sub, neg_nonpos]
      exact mul_nonneg (overlap_nonneg U W j i) (hb j)
    rcases (hb j).eq_or_lt with hj | hj
    · simp [← hj, hp j i hj.symm]
    have hh := Real.log_le_sub_one_of_pos (div_pos hj hi)
    rw [Real.log_div hj.ne' hi.ne'] at hh
    have hh' := (le_div_iff₀ hi).mp (show Real.log (b j) - Real.log (a i) + 1 ≤ b j / a i by linarith)
    have ht : a i - b j ≤ a i * (Real.log (a i) - Real.log (b j)) := by nlinarith
    simpa only [mul_sub, mul_assoc] using mul_le_mul_of_nonneg_left ht (overlap_nonneg U W j i)
  have hsum : ∑ j, ∑ i, (overlap U W j i * a i - overlap U W j i * b j) = 0 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [show ∑ j, (∑ i, overlap U W j i) * b j = 1 by simp [overlap_row, hsum_b]]
    rw [Finset.sum_comm (f := fun j i => overlap U W j i * a i)]
    simp [← Finset.sum_mul, overlap_col, hsum_a]
  rw [← hsum]
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => hterm i j

end Entropy

section TensorEntropy

variable {V I J : Type*} [Fintype V] [Fintype I] [Fintype J]

private lemma tensor_conjDiag (e : J ≃ (V → I)) (U : V → Matrix.unitaryGroup I ℂ) (a : V → I → ℝ) :
    matTensor e (fun i => conjU (U i) (realDiag (a i))) =
      conjU (tensorUnitary e U) (realDiag (fun x => ∏ i, a i (e x i))) := by
  unfold conjU
  change _ = matTensor e (fun i => U i) * realDiag (fun x => ∏ i, a i (e x i)) *
    (matTensor e (fun i => U i))ᴴ
  rw [show realDiag (fun x => ∏ i, a i (e x i)) = matTensor e (fun i => realDiag (a i)) from
    (diag_matTensor e a).symm, star_matTensor, mul_matTensor, mul_matTensor]

private lemma tensor_weight (e : J ≃ (V → I)) (U : V → Matrix.unitaryGroup I ℂ)
    {A : V → Mat I} (hA : ∀ i, (A i).PosSemidef) (x : J) :
    weightDiag (tensorUnitary e U) (matTensor e A) x = ∏ i, weightDiag (U i) (A i) (e x i) := by
  unfold weightDiag
  change (((matTensor e (fun i => U i))ᴴ * matTensor e A * matTensor e (fun i => U i)) x x).re = _
  rw [star_matTensor, mul_matTensor, mul_matTensor]
  have hreal (i : V) :
      (((U i : Mat I)ᴴ * A i * (U i : Mat I)) (e x i) (e x i)).im = 0 :=
    (Complex.nonneg_iff.mp ((hA i).conjTranspose_mul_mul_same (U i : Mat I)).diag_nonneg).2.symm
  change (∏ i, ((U i : Mat I)ᴴ * A i * (U i : Mat I)) (e x i) (e x i)).re = _
  let z (i : V) : ℂ := ((U i : Mat I)ᴴ * A i * (U i : Mat I)) (e x i) (e x i)
  change (∏ i, z i).re = ∏ i, (z i).re
  calc
    _ = (∏ i, ((z i).re : ℂ)).re := congrArg Complex.re ((Finset.prod_congr (f := z) rfl fun i _ =>
      Complex.ext rfl (by simpa [z] using hreal i)) : (∏ i, z i) = ∏ i, ((z i).re : ℂ))
    _ = _ := by rw [← Complex.ofReal_prod, Complex.ofReal_re]

private lemma sum_weight_log_prod (w b : V → I → ℝ)
    (hw : ∀ i, ∑ x, w i x = 1) (hs : ∀ i x, b i x = 0 → w i x = 0) :
    ∑ x : V → I, (∏ i, w i (x i)) * Real.log (∏ i, b i (x i)) =
      ∑ i, ∑ x, w i x * Real.log (b i x) := by
  have he (x : V → I) : (∏ i, w i (x i)) * Real.log (∏ i, b i (x i)) =
      ∑ j, ∏ i, (Function.update (w ·) j (fun z => w j z * Real.log (b j z))) i (x i) := by
    have hf (j : V) : (∏ i, (Function.update w j (fun z => w j z * Real.log (b j z))) i (x i)) =
        (∏ i, w i (x i)) * Real.log (b j (x j)) := by
      simp_rw [Function.update_apply]
      rw [← Finset.prod_ite_eq_of_mem' Finset.univ j (fun _ => Real.log (b j (x j))) (Finset.mem_univ j)]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = j
      · subst i; simp
      · simp [hi]
    simp_rw [hf, ← Finset.mul_sum]
    by_cases hz : ∃ i, b i (x i) = 0
    · obtain ⟨i, hi⟩ := hz
      have hv : ∏ i, w i (x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (hs i _ hi)
      simp [hv]
    · push Not at hz
      rw [Real.log_prod fun i _ => hz i]
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Fintype.prod_sum]
  have hp : (fun i => ∑ x, Function.update w j (fun z => w j z * Real.log (b j z)) i x) =
      Function.update (fun i => ∑ x, w i x) j (∑ x, w j x * Real.log (b j x)) := by
    funext i
    by_cases hi : i = j
    · subst i; simp
    · simp [hi]
  rw [hp, Finset.prod_update_of_mem (Finset.mem_univ j)]
  simp [hw]

private lemma trace_log_tensor (e : J ≃ (V → I)) {A : V → Mat I}
    (hA : ∀ i, IsDensityMatrix (A i)) (U : V → Matrix.unitaryGroup I ℂ) (b : V → I → ℝ)
    (hs : ∀ i j, b i j = 0 → weightDiag (U i) (A i) j = 0) :
    (matTensor e A * cfc Real.log (matTensor e (fun i => conjU (U i) (realDiag (b i))))).trace.re =
      ∑ i, (A i * cfc Real.log (conjU (U i) (realDiag (b i)))).trace.re := by
  rw [tensor_conjDiag, trace_log_weight]
  simp_rw [tensor_weight e U (fun i => (hA i).1), trace_log_weight]
  rw [e.sum_comp (fun x => (∏ i, weightDiag (U i) (A i) (x i)) * Real.log (∏ i, b i (x i)))]
  exact sum_weight_log_prod _ _ (fun i => by rw [weight_sum, (hA i).2, Complex.one_re]) hs

private lemma ker_tensor_iff (e : J ≃ (V → I)) {A B : V → Mat I}
    (hA : ∀ i, IsDensityMatrix (A i)) (hB : ∀ i, IsDensityMatrix (B i)) :
    LinearMap.ker (matTensor e B).mulVecLin ≤ LinearMap.ker (matTensor e A).mulVecLin ↔
      ∀ i, LinearMap.ker (B i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin := by
  let U (i : V) := (hB i).1.isHermitian.eigenvectorUnitary
  let b (i : V) := (hB i).1.isHermitian.eigenvalues
  have hspec (i : V) : B i = conjU (U i) (realDiag (b i)) := (hB i).1.isHermitian.spectral_theorem
  have hspecT := congrArg (matTensor e) (funext hspec)
  rw [tensor_conjDiag] at hspecT
  rw [hspecT, kernel_weight _ _ (density_matTensor e hA).1]
  simp_rw [tensor_weight e U (fun i => (hA i).1)]
  have hi (i : V) :
      LinearMap.ker (B i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin ↔
      ∀ j, b i j = 0 → weightDiag (U i) (A i) j = 0 := by
    rw [hspec i, kernel_weight _ _ (hA i).1]
  simp_rw [hi]
  constructor
  · intro h i j hj
    have hw (l : V) : ∃ x, weightDiag (U l) (A l) x ≠ 0 := by
      by_contra! hz
      have heq := weight_sum (U l) (A l)
      simp [hz, (hA l).2] at heq
    choose x hx using hw
    let y : V → I := Function.update x i j
    have hzero : (∏ l, b l (y l)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [y] using hj)
    have := h (e.symm y) (by simpa using hzero)
    simp only [Equiv.apply_symm_apply] at this
    obtain ⟨l, _, hl⟩ := Finset.prod_eq_zero_iff.mp this
    by_cases hli : l = i
    · subst l; simpa [y] using hl
    · exact False.elim (hx l (by simpa [y, Function.update_of_ne hli] using hl))
  · intro h x hx
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (h i _ hi)

private lemma entropyTrace_tensor (e : J ≃ (V → I)) {A B : V → Mat I}
    (hA : ∀ i, IsDensityMatrix (A i)) (hB : ∀ i, IsDensityMatrix (B i))
    (hs : ∀ i, LinearMap.ker (B i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin) :
    entropyTrace (matTensor e A) (matTensor e B) = ∑ i, entropyTrace (A i) (B i) := by
  have step (C : V → Mat I) (hC : ∀ i, IsDensityMatrix (C i))
      (h : ∀ i, LinearMap.ker (C i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin) :
      (matTensor e A * cfc Real.log (matTensor e C)).trace.re = ∑ i, (A i * cfc Real.log (C i)).trace.re := by
    let U (i : V) := (hC i).1.isHermitian.eigenvectorUnitary
    let c (i : V) := (hC i).1.isHermitian.eigenvalues
    have hspec (i : V) : C i = conjU (U i) (realDiag (c i)) := (hC i).1.isHermitian.spectral_theorem
    have hx (i : V) := (kernel_weight (U i) (c i) (hA i).1).mp (hspec i ▸ h i)
    conv_lhs => rw [funext hspec]
    exact (trace_log_tensor e hA U c hx).trans (Finset.sum_congr rfl fun i _ => by rw [← hspec i])
  unfold entropyTrace
  simp_rw [Matrix.trace_sub, Complex.sub_re, cfc_xlog _ (density_matTensor e hA).1.isHermitian]
  have hlog (i : V) := cfc_xlog (A i) (hA i).1.isHermitian
  rw [step A hA (fun _ => le_rfl), step B hB hs]
  simp_rw [hlog, Finset.sum_sub_distrib]

private lemma relativeBits_supportedDef {K : Type*} [Fintype K] {X Y : Mat K}
    (hX : IsDensityMatrix X) (hY : IsDensityMatrix Y) :
    relativeBits X Y =
      (if LinearMap.ker Y.mulVecLin ≤ LinearMap.ker X.mulVecLin then ENNReal.ofReal (entropyTrace X Y)
        else ⊤) / ENNReal.ofReal (Real.log 2) := by
  simp only [relativeBits, hX, hY, and_self, ↓reduceDIte, QuantumLoss.umegakiEntropy, entropyTrace]

private lemma relativeBits_tensor (e : J ≃ (V → I)) {A B : V → Mat I}
    (hA : ∀ i, IsDensityMatrix (A i)) (hB : ∀ i, IsDensityMatrix (B i)) :
    relativeBits (matTensor e A) (matTensor e B) = ∑ i, relativeBits (A i) (B i) := by
  have hc : ENNReal.ofReal (Real.log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [relativeBits_supportedDef (density_matTensor e hA) (density_matTensor e hB), ker_tensor_iff e hA hB]
  simp_rw [fun i => relativeBits_supportedDef (hA i) (hB i)]
  by_cases hs : ∀ i, LinearMap.ker (B i).mulVecLin ≤ LinearMap.ker (A i).mulVecLin
  · simp only [hs, if_true]
    rw [entropyTrace_tensor e hA hB hs, ENNReal.ofReal_sum_of_nonneg (fun i _ => entropyTrace_nonneg (hA i) (hB i) (hs i))]
    simp [div_eq_mul_inv, Finset.sum_mul]
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    rw [if_neg (fun h => hi (h i)), ENNReal.top_div_of_ne_top hc, eq_comm, ENNReal.sum_eq_top]
    exact ⟨i, Finset.mem_univ i, by simp [hi, ENNReal.top_div_of_ne_top hc]⟩

end TensorEntropy

section Minimum

open scoped Matrix.Norms.L2Operator
open Filter Set Topology

variable {I : Type*} [Fintype I]

private lemma continuous_spectral {X : Type*} [TopologicalSpace X] {M : X → Mat I}
    (hM : Continuous M) (hM' : ∀ x, (M x).IsHermitian) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous (fun x => cfc f (M x)) := by
  rw [← continuousOn_univ] at hM ⊢
  exact ContinuousOn.cfc_of_mem_nhdsSet _ (s := Set.univ) (by simp) hM
    (fun x _ => (hM' x).isSelfAdjoint) hf.continuousOn

private lemma continuous_entropyTrace {X : Type*} [TopologicalSpace X] {M : X → Mat I}
    (hM : Continuous M) (hM' : ∀ x, (M x).IsHermitian) (B : Mat I) :
    Continuous (fun x => entropyTrace (M x) B) := by
  exact Complex.continuous_re.comp (Continuous.matrix_trace
    ((continuous_spectral hM hM' _ Real.continuous_mul_log).sub (hM.matrix_mul continuous_const)))

private lemma closed_support {X : Type*} [TopologicalSpace X] {M : X → Mat I}
    (hM : Continuous M) (B : Mat I) : IsClosed {x | LinearMap.ker B.mulVecLin ≤ LinearMap.ker (M x).mulVecLin} := by
  have hEq : {x | LinearMap.ker B.mulVecLin ≤ LinearMap.ker (M x).mulVecLin} =
      ⋂ v : LinearMap.ker B.mulVecLin, {x | (M x) *ᵥ (v : I → ℂ) = 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    exact ⟨fun h v => h v.2, fun h v hv => h ⟨v,hv⟩⟩
  rw [hEq]
  exact isClosed_iInter fun v => isClosed_eq (continuous_pi fun i =>
    continuous_finsetSum _ fun j _ => (continuous_apply_apply i j |>.comp hM).mul continuous_const)
    continuous_const

private lemma lsc_relativeBits {X : Type*} [TopologicalSpace X] {M : X → Mat I}
    (hM : Continuous M) (hM' : ∀ x, IsDensityMatrix (M x)) {B : Mat I} (hB : IsDensityMatrix B) :
    LowerSemicontinuous (fun x => relativeBits (M x) B) := by
  let c := ENNReal.ofReal (Real.log 2)
  let g := fun x => ENNReal.ofReal (entropyTrace (M x) B) / c
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))).ne'
  have hcTop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hg : Continuous g := by
    exact (ENNReal.continuous_div_const c hc0).comp
      (ENNReal.continuous_ofReal.comp (continuous_entropyTrace hM (fun x => (hM' x).1.isHermitian) B))
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro y
  by_cases hy : y = ⊤
  · subst y; simp
  have hEq : {x | y < relativeBits (M x) B} =
      {x | y < g x} ∪ {x | LinearMap.ker B.mulVecLin ≤ LinearMap.ker (M x).mulVecLin}ᶜ := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff, relativeBits_supportedDef (hM' x) hB]
    by_cases hh : LinearMap.ker B.mulVecLin ≤ LinearMap.ker (M x).mulVecLin
    · simp [hh, g, c]
    · simp [hh, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, lt_top_iff_ne_top.mpr hy]
  change IsOpen {x | y < relativeBits (M x) B}
  rw [hEq]
  exact (isOpen_lt continuous_const hg).union (closed_support hM B).isOpen_compl

end Minimum


section ChannelDensity

open scoped Kronecker

private lemma id_tensor_kraus {R I J : Type} [Fintype R] [Fintype I] [Fintype J] [DecidableEq R]
    {m : ℕ} (K : Fin m → Matrix J I ℂ) (X : Mat (R × I)) :
    idTensorSuperop (krausApply K) X =
      krausApply (fun k => Matrix.kronecker (1 : Mat R) (K k)) X := by
  ext ⟨a,j⟩ ⟨b,j'⟩
  simp only [idTensorSuperop, krausApply, Matrix.of_apply, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  let L := Matrix.kronecker (1 : Mat R) (K k)
  have hleft (c : R) (i : I) : (L * X) (a,j) (c,i) = ∑ l, K k j l * X (a,l) (c,i) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [L, Matrix.one_apply, ite_mul, Finset.sum_ite_eq', eq_comm (a := a)]
  change ((K k * Matrix.of (fun i i' => X (a,i) (b,i'))) * (K k)ᴴ) j j' = (L * X * Lᴴ) (a,j) (b,j')
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hleft, conjTranspose_apply, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [L, Matrix.one_apply, apply_ite, eq_comm (a := b)]

private lemma kraus_trace_eq {R I J : Type} [Fintype R] [Fintype I] [Fintype J]
    (K : R → Matrix J I ℂ) (X : Mat I) :
    (krausApply K X).trace = (X * ∑ k, (K k)ᴴ * K k).trace := by
  simp only [krausApply, Matrix.trace_sum, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.trace_mul_comm (K k * X) (K k)ᴴ, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm ((K k)ᴴ * K k) X]

private lemma lifted_kraus_sum {R I J : Type} [Fintype R] [Fintype I] [Fintype J] [DecidableEq I]
    {m : ℕ} {K : Fin m → Matrix J I ℂ} (hK : IsKrausFamily K) :
    IsKrausFamily (fun k => Matrix.kronecker (1 : Mat R) (K k)) := by
  unfold IsKrausFamily at hK ⊢
  rw [← Matrix.one_kronecker_one (m := R) (n := I) (α := ℂ)]
  change ∑ k, ((1 : Mat R) ⊗ₖ K k)ᴴ * ((1 : Mat R) ⊗ₖ K k) = (1 : Mat R) ⊗ₖ (1 : Mat I)
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  ext p q
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, ← Finset.mul_sum]
  rw [← Matrix.sum_apply, hK]

private lemma tensor_density {R I J : Type} [Fintype R] [Fintype I] [Fintype J] [DecidableEq I]
    {N : Superop I J} (hN : IsChannel N) {X : Mat (R × I)} (hX : IsDensityMatrix X) :
    IsDensityMatrix (idTensorSuperop N X) := by
  obtain ⟨m, K, hK, hN⟩ := hN
  constructor
  · rw [show N = krausApply K from funext hN, id_tensor_kraus]
    exact Matrix.posSemidef_sum _ fun i _ => hX.1.mul_mul_conjTranspose_same _
  · rw [show N = krausApply K from funext hN, id_tensor_kraus, kraus_trace_eq,
      show ∑ k, (Matrix.kronecker (1 : Mat R) (K k))ᴴ * (Matrix.kronecker (1 : Mat R) (K k)) = 1 from lifted_kraus_sum hK,
      mul_one, hX.2]

end ChannelDensity


section CompactChannels

open Filter Set Topology
open scoped Matrix.Norms.L2Operator

variable {a b r k : ℕ}

private def ker (Φ : Superop (Fin a) (Fin b)) (u u' : Fin a) (v v' : Fin b) : ℂ :=
  Φ (Matrix.single u u' 1) v v'

private lemma ker_kraus {Φ : Superop (Fin a) (Fin b)} {m : ℕ}
    {E : Fin m → Matrix (Fin b) (Fin a) ℂ} (hΦ : ∀ X, Φ X = krausApply E X)
    (u u' : Fin a) (v v' : Fin b) :
    ker Φ u u' v v' = ∑ j, E j v u * star (E j v' u') := by
  simp only [ker, hΦ, krausApply, Matrix.sum_apply, Matrix.mul_apply, Matrix.single_apply,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single u']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro y _ hy; simp [Ne.symm hy]
    · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

private def coord : Maps a b →ₗ[ℂ] (Fin a × Fin a × Fin b × Fin b → ℂ) where
  toFun Φ p := Φ (Matrix.single p.1 p.2.1 1) p.2.2.1 p.2.2.2
  map_add' Φ Ψ := by ext p; simp
  map_smul' c Φ := by ext p; simp

private lemma coord_inj : (coord : Maps a b →ₗ[ℂ] _).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro Φ hΦ
  ext A y y'
  rw [channel_entry Φ A y y']
  refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_
  have := congrFun hΦ (z, z', y, y')
  simp only [coord, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
  rw [this, mul_zero]

private lemma kraus_entry_bound {m : ℕ} {E : Fin m → Matrix (Fin b) (Fin a) ℂ} (hE : IsKrausFamily E)
    (u u' : Fin a) (v v' : Fin b) : ‖∑ j, E j v u * star (E j v' u')‖ ≤ 1 := by
  have hcol : ∀ u : Fin a, ∑ j, ∑ w, ‖E j w u‖ ^ 2 = 1 := by
    intro u
    have := congrFun (congrFun hE u) u
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at this
    have h2 : ∀ j w, star (E j w u) * E j w u = ((‖E j w u‖ ^ 2 : ℝ) : ℂ) := fun j w => by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp only [h2] at this
    exact_mod_cast this
  have hle : ∀ u : Fin a, ∀ w : Fin b, ∑ j, ‖E j w u‖ ^ 2 ≤ 1 := by
    intro u w
    rw [← hcol u, Finset.sum_comm]
    exact Finset.single_le_sum (f := fun w => ∑ j, ‖E j w u‖ ^ 2)
      (fun w _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ w)
  calc ‖∑ j, E j v u * star (E j v' u')‖ ≤ ∑ j, ‖E j v u‖ * ‖E j v' u'‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_mul, norm_star]
    _ ≤ ∑ j, (‖E j v u‖ ^ 2 + ‖E j v' u'‖ ^ 2) / 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        nlinarith [sq_nonneg (‖E j v u‖ - ‖E j v' u'‖)]
    _ ≤ 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
        linarith [hle u v, hle u' v']

private lemma R_compact {R : Set (Maps a b)} (hR : IsClosed R)
    (hch : ∀ Φ ∈ R, IsChannel (Φ : Superop (Fin a) (Fin b))) : IsCompact R := by
  have hemb := LinearMap.isClosedEmbedding_of_injective (𝕜 := ℂ) (coord_inj (a := a) (b := b))
  have hK : IsCompact (coord '' R) := by
    refine Metric.isCompact_of_isClosed_isBounded (hemb.isClosedMap _ hR) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin a × Fin a × Fin b × Fin b → ℂ)) (r := 1)).subset ?_
    rintro _ ⟨Φ, hΦ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro p
    obtain ⟨m, E, hE, hEq⟩ := hch Φ hΦ
    have := kraus_entry_bound hE p.1 p.2.1 p.2.2.1 p.2.2.2
    rw [← ker_kraus hEq] at this
    exact this
  have := hemb.isCompact_preimage hK
  rwa [Set.preimage_image_eq _ hemb.injective] at this

private lemma cont_entry (A : Mat (Fin a)) (y y' : Fin b) : Continuous fun Φ : Maps a b => Φ A y y' := by
  let f : Maps a b →ₗ[ℂ] ℂ :=
    { toFun := fun Φ => Φ A y y', map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
  exact LinearMap.continuous_of_finiteDimensional f

private lemma cont_output {r k : ℕ} (X : Mat (Reg r a k)) :
    Continuous fun Φ : Maps a b => output r k Φ X := by
  refine continuous_matrix fun p q => ?_
  change Continuous (fun Φ : Maps a b => (∑ x : Fin k → Fin a, ∑ x' : Fin k → Fin a,
    X (p.1,x) (q.1,x') * ∏ i, Φ (Matrix.single (x i) (x' i) 1) (p.2 i) (q.2 i)))
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun x' _ => ?_
  exact continuous_const.mul (continuous_finsetProd _ fun i _ => cont_entry _ _ _)


end CompactChannels

section Moment

open Filter Set Topology SignType
open scoped Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Claimed50.P15 (positiveMatrixRpow)
open QAlgorithms.Papers.Independent.Information100.P07 (positiveProjection operatorRange positivePart)

variable {I : Type*} [Fintype I]

private lemma trace_two_cfc (U W : Matrix.unitaryGroup I ℂ) (a b : I → ℝ) (f g : ℝ → ℝ) :
    (cfc f (conjU U (realDiag a)) * cfc g (conjU W (realDiag b))).trace.re =
      ∑ j, ∑ i, overlap U W j i * f (a i) * g (b j) := by
  rw [trace_cfc_basis, cfc_conjDiag]
  simp only [weight_overlap, Finset.sum_mul]

private def moment (A B : Mat I) (s : ℝ) : ℝ :=
  (positiveMatrixRpow A (1 - s) * positiveMatrixRpow B s).trace.re

private lemma density_eigen_sum {A : Mat I} (hA : IsDensityMatrix A) :
    ∑ i, hA.1.isHermitian.eigenvalues i = 1 := by
  let U := hA.1.isHermitian.eigenvectorUnitary
  let a := hA.1.isHermitian.eigenvalues
  have hdiag : A = conjU U (realDiag a) := hA.1.isHermitian.spectral_theorem
  change ∑ i, a i = 1
  have h := congrArg (fun X : Mat I => X.trace.re) hdiag
  rw [hA.2, Complex.one_re, trace_conjU] at h
  simpa [realDiag, Matrix.trace_diagonal] using h.symm

private lemma spectral_mass (U W : Matrix.unitaryGroup I ℂ) (a : I → ℝ) :
    ∑ j, ∑ i, overlap U W j i * a i = ∑ i, a i := by
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, overlap_col]

private lemma psd_power_cont {X : Type*} [TopologicalSpace X] {M : X → Mat I}
    (hM : Continuous M) (hp : ∀ x, (M x).PosSemidef) {s : ℝ} (hs : 0 ≤ s) :
    Continuous (fun x => positiveMatrixRpow (M x) s) := by
  let f := fun t : ℝ => (max t 0) ^ s
  have hf : Continuous f := (Real.continuous_rpow_const hs).comp (continuous_id.max continuous_const)
  have heq (x : X) : positiveMatrixRpow (M x) s = cfc f (M x) := by
    apply cfc_congr
    rw [(hp x).isHermitian.spectrum_real_eq_range_eigenvalues]
    rintro _ ⟨i, rfl⟩
    simp [f, max_eq_left ((hp x).eigenvalues_nonneg i)]
  simp_rw [heq]
  exact continuous_spectral hM (fun x => (hp x).isHermitian) f hf

private lemma moment_nonneg {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) (s : ℝ) :
    0 ≤ moment A B s := by
  have ha (i : I) := hA.eigenvalues_nonneg i
  have hb (i : I) := hB.eigenvalues_nonneg i
  unfold moment positiveMatrixRpow
  let U := hA.isHermitian.eigenvectorUnitary
  let W := hB.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  let b := hB.isHermitian.eigenvalues
  have eA : A = conjU U (realDiag a) := hA.isHermitian.spectral_theorem
  have eB : B = conjU W (realDiag b) := hB.isHermitian.spectral_theorem
  rw [eA, eB]
  rw [trace_two_cfc]
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (overlap_nonneg _ _ _ _) (Real.rpow_nonneg (ha i) _)) (Real.rpow_nonneg (hb j) _)

/-- A Chernoff moment strictly below one after the exponential tilt. -/
private lemma moment_below_one {A B : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (u : ℝ) (hu : 0 ≤ u) (hLt : ENNReal.ofReal (u / Real.log 2) < relativeBits A B) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, Real.exp (s * u) * moment A B s < 1 := by
  let U := hA.1.isHermitian.eigenvectorUnitary
  let W := hB.1.isHermitian.eigenvectorUnitary
  let a := hA.1.isHermitian.eigenvalues
  let b := hB.1.isHermitian.eigenvalues
  have ha : ∀ i, 0 ≤ a i := hA.1.eigenvalues_nonneg
  have hb : ∀ j, 0 ≤ b j := hB.1.eigenvalues_nonneg
  have ea : A = conjU U (realDiag a) := hA.1.isHermitian.spectral_theorem
  have eb : B = conjU W (realDiag b) := hB.1.isHermitian.spectral_theorem
  let p (j i : I) := overlap U W j i * a i
  let w (j i : I) := if b j = 0 then 0 else p j i
  let logDiff (j i : I) := u - (Real.log (a i) - Real.log (b j))
  let f (s : ℝ) := ∑ j, ∑ i, w j i * Real.exp (s * logDiff j i)
  have pp (j i : I) : 0 ≤ p j i := mul_nonneg (overlap_nonneg _ _ _ _) (ha i)
  have psum : ∑ j, ∑ i, p j i = 1 := (spectral_mass U W a).trans (density_eigen_sum hA)
  have hD : HasDerivAt f (∑ j, ∑ i, w j i * logDiff j i) 0 := by
    apply HasDerivAt.fun_sum
    intro j _
    apply HasDerivAt.fun_sum
    intro i _
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (logDiff j i)).exp.const_mul (w j i))
  have hf (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) : f s = Real.exp (s * u) * moment A B s := by
    unfold moment positiveMatrixRpow
    rw [ea, eb, trace_two_cfc]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    by_cases hj : b j = 0
    · simp [w, hj, Real.zero_rpow hs.1.ne']
    by_cases hi : a i = 0
    · simp [w, p, hi, Real.zero_rpow (sub_pos.mpr hs.2).ne']
    have ha' := (ha i).lt_of_ne' hi
    have hb' := (hb j).lt_of_ne' hj
    rw [Real.rpow_def_of_pos ha', Real.rpow_def_of_pos hb']
    simp only [w, if_neg hj, logDiff, p]
    rw [show s * (u - (Real.log (a i) - Real.log (b j))) =
      (s * u + Real.log (a i) * (1 - s) + Real.log (b j) * s) - Real.log (a i) by ring,
      Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log ha']
    field_simp
  have hfs : ∃ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 := by
    have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
        with s hs h1
      exact ⟨hs,h1⟩
    exact ev.frequently
  have hval (h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin) :
      ∀ j i, w j i = p j i := by
    intro j i
    by_cases hj : b j = 0
    · have hz := (kernel_weight W b hA.1).mp (eb ▸ h) j hj
      rw [ea, weight_overlap] at hz
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => pp j i)).mp hz i (Finset.mem_univ i)
      simp [w, hj, hh]
    · simp [w, hj]
  have hevent : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s < 1 := by
    by_cases hsupp : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
    · have hf0 : f 0 = 1 := by simp [f, hval hsupp, psum]
      have huD : u < entropyTrace A B := by
        have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [relativeBits_supportedDef hA hB, if_pos hsupp, ← ENNReal.ofReal_div_of_pos hln] at hLt
        exact (div_lt_div_iff_of_pos_right hln).mp (ENNReal.ofReal_lt_ofReal_iff'.mp hLt).1
      have hderiv : deriv f 0 < 0 := by
        rw [hD.deriv]
        simp only [hval hsupp, logDiff, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, psum, one_mul]
        have e := entropy_spectral U W a b ha
        rw [← ea, ← eb] at e
        change entropyTrace A B = ∑ j, ∑ i, p j i * (Real.log (a i) - Real.log (b j)) at e
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at e
        linarith
      have hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg (f := fun x => f x - 1) (x₀ := 0)
        (by simpa [deriv_sub_const] using hderiv) (by simp [hf0])
      filter_upwards [hsign.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hpos
      have hs' : 0 < s := hpos
      have ht : sign (f s - 1) = -1 := by simpa [sign_neg (neg_lt_zero.mpr hs')] using hs
      exact sub_lt_zero.mp (sign_eq_neg_one_iff.mp ht)
    · have hz : ∃ j, b j = 0 ∧ weightDiag W A j ≠ 0 := by
        by_contra! h
        exact hsupp ((eb.symm) ▸ (kernel_weight W b hA.1).mpr h)
      obtain ⟨j, hj, hj'⟩ := hz
      have hstrict : ∑ j, ∑ i, w j i < 1 := by
        rw [← psum]
        refine Finset.sum_lt_sum (fun l _ => Finset.sum_le_sum fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
        · dsimp only [w]; split_ifs <;> first | exact pp l i | exact le_rfl
        · simp only [w, hj, if_true, Finset.sum_const_zero]
          have hpos := (weight_nonneg W hA.1 j).lt_of_ne' hj'
          rw [ea, weight_overlap] at hpos
          exact hpos
      exact (hD.continuousAt.eventually_lt continuousAt_const (show f 0 < 1 by simpa [f] using hstrict)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hf1⟩ := (hfs.and_eventually hevent).exists
  exact ⟨s, hs, hf s hs ▸ hf1⟩

end Moment

section Effects

open scoped Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Information100.P07 (positiveProjection operatorRange positivePart)

variable {I : Type*} [Fintype I]

private lemma effect_prob_nonneg {X P : Mat I} (hX : X.PosSemidef) (hP : P.PosSemidef) :
    0 ≤ effectProb P X := by
  obtain ⟨Z, hZ⟩ := psdFactor hP
  unfold effectProb
  rw [hZ, Matrix.mul_assoc, Matrix.trace_mul_comm Zᴴ (Z * X)]
  exact (Complex.nonneg_iff.mp (hX.mul_mul_conjTranspose_same Z).trace_nonneg).1

private lemma ep_sub (P Q X : Mat I) : effectProb (P - Q) X = effectProb P X - effectProb Q X := by
  simp [effectProb, sub_mul]

private lemma ep_one {X : Mat I} (hX : IsDensityMatrix X) : effectProb 1 X = 1 := by
  simp [effectProb, hX.2]

private lemma ep_mono_left {X P Q : Mat I} (hX : X.PosSemidef) (hPQ : P ≤ Q) :
    effectProb P X ≤ effectProb Q X := by
  have h := effect_prob_nonneg hX (Matrix.le_iff.mp hPQ)
  rw [ep_sub] at h
  exact sub_nonneg.mp h

private lemma ep_mono_right {X Y P : Mat I} (hP : P.PosSemidef) (hXY : X ≤ Y) :
    effectProb P X ≤ effectProb P Y := by
  have h := effect_prob_nonneg (Matrix.le_iff.mp hXY) hP
  simp only [effectProb, mul_sub, Matrix.trace_sub, Complex.sub_re] at h ⊢
  exact sub_nonneg.mp h

private lemma ep_smul (c : ℝ) (P X : Mat I) : effectProb (c • P) X = c * effectProb P X := by
  simp [effectProb, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]

private lemma ep_sum {K : Type*} [Fintype K] (P : K → Mat I) (X : Mat I) :
    effectProb (∑ i, P i) X = ∑ i, effectProb (P i) X := by
  simp [effectProb, Matrix.sum_mul, Matrix.trace_sum]

private lemma projection_effect (D : Mat I) :
    IsEffect (positiveProjection D) ∧ positiveProjection D * positiveProjection D = positiveProjection D := by
  let S := operatorRange (positivePart D)
  let P := positiveProjection D
  have hp_apply (v : EuclideanSpace ℂ I) : P.toEuclideanLin v = S.starProjection v := by
    change toEuclideanLin (toEuclideanLin.symm _) v = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hPh : P.IsHermitian := by
    apply isSymmetric_toEuclideanLin_iff.mp
    intro x y
    simpa only [hp_apply] using S.inner_starProjection_left_eq_right x y
  have hPP : P * P = P := by
    apply toEuclideanLin.injective
    apply LinearMap.ext
    intro v
    rw [show (P * P).toEuclideanLin v = P.toEuclideanLin (P.toEuclideanLin v) by
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec], hp_apply, hp_apply]
    exact Submodule.starProjection_eq_self_iff.mpr (S.starProjection_apply_mem v)
  refine ⟨⟨?_, ?_⟩, hPP⟩
  · have h := posSemidef_conjTranspose_mul_self P
    rwa [hPh.eq, hPP] at h
  · have hQ : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hPh
    have h := posSemidef_conjTranspose_mul_self (1 - P)
    simpa only [hQ.eq, sub_mul, mul_sub, one_mul, mul_one, hPP, sub_self, sub_zero] using h

private lemma cfc_one_add_inv (A : Mat I) (hA : 0 ≤ A) :
    Ring.inverse (1 + A) = cfc (fun t : ℝ => (1 + t)⁻¹) A := by
  have hs := IsStrictlyPositive.add_nonneg (a := (1 : Mat I)) isStrictlyPositive_one hA
  have hh : ContinuousOn (fun t : ℝ => 1 + t) (spectrum ℝ A) := (continuous_const.add continuous_id).continuousOn
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) ((fun t : ℝ => 1 + t) '' spectrum ℝ A) := by
    refine continuousOn_inv₀.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ne_of_gt (by linarith [spectrum_nonneg_of_nonneg hA hx])
  rw [cfc_comp' (fun x : ℝ => x⁻¹) (fun x : ℝ => 1 + x) A hi hh hA.isSelfAdjoint,
    cfc_const_add (1 : ℝ) (fun x : ℝ => x) A continuousOn_id hA.isSelfAdjoint, map_one, cfc_id' ℝ A hA.isSelfAdjoint]
  exact (cfc_ringInverse_id (R := ℝ) (a := 1 + A) hs.isUnit (hs.nonneg.isSelfAdjoint)).symm

private lemma merge_projections {K : Type*} [Fintype K] [Nonempty I] (P : K → Mat I)
    (hP : ∀ i, IsEffect (P i) ∧ P i * P i = P i) (c : ℝ) (hc : 0 < c) :
    ∃ T : Mat I, IsEffect T ∧ T ≤ c • ∑ i, P i ∧ ∀ i, (c / (1 + c)) • P i ≤ T := by
  let S : Mat I := c • ∑ i, P i
  have hS : 0 ≤ S := smul_nonneg hc.le (Finset.sum_nonneg fun i _ => (hP i).1.1.nonneg)
  let T : Mat I := 1 - Ring.inverse (1 + S)
  have hs : IsStrictlyPositive (1 + S) := IsStrictlyPositive.add_nonneg isStrictlyPositive_one hS
  have hInv : 0 ≤ Ring.inverse (1 + S) := by
    rw [cfc_one_add_inv S hS]
    exact cfc_nonneg fun t ht => inv_nonneg.mpr (by linarith [spectrum_nonneg_of_nonneg hS ht])
  have hT : 0 ≤ T := by
    apply sub_nonneg.mpr
    have h := CStarAlgebra.ringInverse_le_ringInverse (show (1 : Mat I) ≤ 1 + S by exact le_add_of_nonneg_right hS)
      isStrictlyPositive_one
    simpa using h
  refine ⟨T, ⟨hT.posSemidef, ?_⟩, ?_, ?_⟩
  · simpa [T] using hInv.posSemidef
  · have hEq : T = cfc (fun t : ℝ => 1 - (1 + t)⁻¹) S := by
      change 1 - Ring.inverse (1 + S) = _
      rw [cfc_one_add_inv S hS, cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun t : ℝ => (1+t)⁻¹) S continuousOn_const ((Set.toFinite _).continuousOn _),
        cfc_const_one ℝ S hS.isSelfAdjoint]
    conv_lhs => rw [hEq]
    conv_rhs => change S; rw [← cfc_id' ℝ S hS.isSelfAdjoint]
    apply (cfc_le_iff _ _ S ((Set.toFinite _).continuousOn _) continuousOn_id hS.isSelfAdjoint).mpr
    intro t ht
    have ht' := spectrum_nonneg_of_nonneg hS ht
    have hp : 0 < 1 + t := by linarith
    have hmul : (1 - (1 + t)⁻¹) * (1 + t) ≤ t * (1 + t) := by
      rw [sub_mul, inv_mul_cancel₀ hp.ne']
      nlinarith
    exact le_of_mul_le_mul_right hmul hp
  · intro i
    have hsub : c • P i ≤ S := by
      apply smul_le_smul_of_nonneg_left _ hc.le
      exact Finset.single_le_sum (fun j _ => (hP j).1.1.nonneg) (Finset.mem_univ i)
    have hsmall : IsStrictlyPositive (1 + c • P i) :=
      IsStrictlyPositive.add_nonneg isStrictlyPositive_one (smul_nonneg hc.le (hP i).1.1.nonneg)
    have hm := CStarAlgebra.ringInverse_le_ringInverse
      (show (1 : Mat I) + c • P i ≤ 1 + S from add_le_add_right hsub 1) hsmall
    have hform : Ring.inverse (1 + c • P i) = 1 - (c / (1 + c)) • P i := by
      refine (Eq.trans ?_ (Ring.inverse_mul_cancel_left _ _ hsmall.isUnit))
      conv_lhs => rw [← mul_one (Ring.inverse (1 + c • P i))]
      congr 1
      symm
      have hscalar : c - c / (1 + c) - c * (c / (1 + c)) = 0 := by
        field_simp
        <;> ring
      simp only [add_mul, mul_sub, one_mul, mul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        (hP i).2, smul_smul]
      rw [show 1 + c • P i - (c / (1 + c)) • (P i + c • P i) =
          1 + (c - c / (1 + c) - c * (c / (1 + c))) • P i by
        simp only [sub_smul, smul_add, smul_smul, mul_comm c (c / (1 + c))]; abel]
      simp [hscalar]
    rw [hform] at hm
    simpa [T] using sub_le_sub_left hm (1 : Mat I)

end Effects

section AsymptoticTests

open Filter Set Topology
open scoped Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Claimed50.P15 (positiveMatrixRpow)
open QAlgorithms.Papers.Independent.Information100.P07 (positiveProjection)
open QAlgorithms.Papers.Independent.Intakenext100.P45 (traceInequality)

variable {I : Type} [Fintype I]

private lemma copies_eq_tensor (n : ℕ) (A : Mat I) :
    copies n A = matTensor (Equiv.refl (Fin n → I)) (fun _ => A) := rfl

private lemma copies_density (n : ℕ) {A : Mat I} (hA : IsDensityMatrix A) :
    IsDensityMatrix (copies n A) := density_matTensor (Equiv.refl _) (fun _ => hA)

private lemma copies_psd (n : ℕ) {A : Mat I} (hA : A.PosSemidef) :
    (copies n A).PosSemidef := psd_matTensor (Equiv.refl _) (fun _ => hA)

private lemma copies_rel (n : ℕ) {A B : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B) :
    relativeBits (copies n A) (copies n B) = (n : ℝ≥0∞) * relativeBits A B := by
  erw [copies_eq_tensor, copies_eq_tensor, relativeBits_tensor (Equiv.refl (Fin n → I)) (fun _ => hA) (fun _ => hB)]
  simp [nsmul_eq_mul]

private lemma update_tensor_sub {V : Type*} [Fintype V] [DecidableEq V] {J : Type*} [Fintype J]
    (e : J ≃ (V → I)) (f : V → Mat I) (i : V) (B : Mat I) :
    matTensor e (Function.update f i B) - matTensor e f =
      matTensor e (Function.update f i (B - f i)) := by
  ext x y
  simp only [Matrix.sub_apply, matTensor, Matrix.of_apply]
  let X (t : V) := f t (e x t) (e y t)
  have upd (M : Mat I) :
      (fun t => Function.update f i M t (e x t) (e y t)) = Function.update X i (M (e x i) (e y i)) := by
    funext t
    by_cases h : t = i
    · subst t; simp
    · simp [Function.update_of_ne h, X]
  rw [upd, upd, Finset.prod_update_of_mem (Finset.mem_univ i), Finset.prod_update_of_mem (Finset.mem_univ i)]
  change _ - ∏ j, X j = _
  rw [← Finset.mul_prod_erase _ X (Finset.mem_univ i)]
  simp [sub_mul, X, Finset.sdiff_singleton_eq_erase]

private lemma copies_mono (n : ℕ) {A B : Mat I} (hA : A.PosSemidef) (hab : A ≤ B) :
    copies n A ≤ copies n B := by
  let e := Equiv.refl (Fin n → I)
  let f (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then B else A
  have hf (s : Finset (Fin n)) : matTensor e (fun _ => A) ≤ matTensor e (f s) := by
    induction s using Finset.induction_on with
    | empty => simpa [f]
    | @insert i s hi ih =>
      apply ih.trans
      apply Matrix.le_iff.mpr
      have hEq : f (insert i s) = Function.update (f s) i B := by
        funext j
        by_cases hj : j = i
        · subst j; simp [f]
        · simp [f, hj, Function.update_of_ne hj]
      erw [hEq, update_tensor_sub e (f s) i B]
      apply psd_matTensor
      intro j
      by_cases hj : j = i
      · subst j; simpa [f, hi] using Matrix.le_iff.mp hab
      · simpa only [Function.update_of_ne hj, f] using
          (show (if j ∈ s then B else A).PosSemidef from by split <;> first | exact hA | exact (hA.nonneg.trans hab).posSemidef)
  simpa [copies_eq_tensor, e, f] using hf Finset.univ

private lemma power_copies (n : ℕ) {A : Mat I} (hA : A.PosSemidef) (s : ℝ) :
    positiveMatrixRpow (copies n A) s = copies n (positiveMatrixRpow A s) := by
  let U := hA.isHermitian.eigenvectorUnitary
  let a := hA.isHermitian.eigenvalues
  let e := Equiv.refl (Fin n → I)
  have ea : A = conjU U (realDiag a) := hA.isHermitian.spectral_theorem
  have hB : copies n A = conjU (tensorUnitary e (fun _ => U)) (realDiag fun x => ∏ j, a (x j)) := by
    rw [copies_eq_tensor, ea]
    exact tensor_conjDiag e (fun _ => U) (fun _ => a)
  unfold positiveMatrixRpow
  erw [hB, cfc_conjDiag (tensorUnitary e (fun _ => U)) (fun x => ∏ j, a (x j)) (fun x => x ^ s),
    ea, cfc_conjDiag U a (fun x => x ^ s), copies_eq_tensor, tensor_conjDiag e (fun _ => U)]
  congr 2
  funext x
  exact (Real.finsetProd_rpow Finset.univ (fun j => a (x j)) (fun _ _ => hA.eigenvalues_nonneg _) s).symm

private lemma power_smul {A : Mat I} (hA : A.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    positiveMatrixRpow (c • A) s = c ^ s • positiveMatrixRpow A s := by
  unfold positiveMatrixRpow
  have hcon (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := (Set.toFinite _).continuousOn _
  rw [← cfc_const_mul_id c A hA.isHermitian.isSelfAdjoint, ← cfc_comp' _ _ A _ (hcon _)
      hA.isHermitian.isSelfAdjoint, ← cfc_const_mul _ _ A (hcon _)]
  · apply cfc_congr
    intro x hx
    exact Real.mul_rpow hc (spectrum_nonneg_of_nonneg hA.nonneg hx)
  · exact ((Set.toFinite _).image _).continuousOn _

private lemma moment_copies (n : ℕ) {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef) (s : ℝ) :
    moment (copies n A) (copies n B) s = moment A B s ^ n := by
  unfold moment
  erw [power_copies n hA (1 - s), power_copies n hB s, copies_eq_tensor, copies_eq_tensor,
    mul_matTensor, trace_matTensor, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hre : ((positiveMatrixRpow A (1 - s) * positiveMatrixRpow B s).trace).im = 0 := by
    let X := positiveMatrixRpow A (1 - s)
    let Y := positiveMatrixRpow B s
    have hx : Xᴴ = X := by simp [X, positiveMatrixRpow, ← Matrix.star_eq_conjTranspose, ← cfc_star]
    have hy : Yᴴ = Y := by simp [Y, positiveMatrixRpow, ← Matrix.star_eq_conjTranspose, ← cfc_star]
    have h := calc
      star (X * Y).trace = ((X * Y)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
      _ = (X * Y).trace := by rw [Matrix.conjTranspose_mul, hx, hy, Matrix.trace_mul_comm]
    have hi := congrArg Complex.im h
    simp [Complex.star_def] at hi
    linarith
  have heq : (positiveMatrixRpow A (1 - s) * positiveMatrixRpow B s).trace =
      (((positiveMatrixRpow A (1 - s) * positiveMatrixRpow B s).trace).re : ℂ) :=
    Complex.ext rfl (by simpa using hre)
  nth_rw 1 [heq]
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private lemma perturb_moment {A B : Mat I} (hA : A.PosSemidef) {s u : ℝ}
    (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hm : Real.exp (s * u) * moment A B s < 1) :
    ∃ d : ℝ, 0 < d ∧ Real.exp (s * u) * moment (A + d • (1 : Mat I)) B s < 1 := by
  let G (d : ℝ) := A + max d 0 • (1 : Mat I)
  have hg : ∀ d, (G d).PosSemidef := fun d =>
    (add_nonneg hA.nonneg (smul_nonneg (le_max_right d 0) (Matrix.PosSemidef.one (n := I) (R := ℂ)).nonneg)).posSemidef
  have hc : Continuous G := continuous_const.add ((continuous_id.max continuous_const).smul continuous_const)
  have hf : Continuous (fun d => Real.exp (s * u) * moment (G d) B s) := by
    unfold moment
    exact continuous_const.mul (Complex.continuous_re.comp
      ((psd_power_cont hc hg (sub_nonneg.mpr hs.2.le)).matrix_mul continuous_const).matrix_trace)
  have h0 : Real.exp (s * u) * moment (G 0) B s < 1 := by simpa [G] using hm
  have he : ∀ᶠ d in 𝓝[>] (0 : ℝ), Real.exp (s * u) * moment (G d) B s < 1 :=
    (hf.continuousAt.eventually_lt continuousAt_const h0).filter_mono nhdsWithin_le_nhds
  have hev : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ),
      Real.exp (s * u) * moment (G d) B s < 1 ∧ 0 < d := he.and self_mem_nhdsWithin
  obtain ⟨d, hd, hpos⟩ := hev.exists
  exact ⟨d, hpos, by simpa [G, max_eq_left hpos.le] using hd⟩

private lemma np_test {A B : Mat I} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (u : ℝ) (n : ℕ) :
    ∃ P : Mat (Fin n → I), (IsEffect P ∧ P * P = P) ∧
      effectProb (1 - P) (copies n A) ≤ (Real.exp (s * u) * moment A B s)^n ∧
      effectProb P (copies n B) ≤ (Real.exp (s * u) * moment A B s)^n * Real.exp (-(n : ℝ) * u) := by
  let c := Real.exp ((n : ℝ) * u)
  have hc : 0 < c := Real.exp_pos _
  let P := positiveProjection (copies n A - c • copies n B)
  have hp := projection_effect (copies n A - c • copies n B)
  have h := (traceInequality (copies n A) (c • copies n B) (copies_psd n hA)
    (smul_nonneg hc.le (copies_psd n hB).nonneg).posSemidef (1 - s) (by linarith [hs.2]) (by linarith [hs.1])).2
  erw [show 1 - (1 - s) = s by ring, power_smul (copies_psd n hB) hc.le s] at h
  have h' : c * effectProb P (copies n B) + effectProb (1 - P) (copies n A) ≤
    c ^ s * moment (copies n A) (copies n B) s := by
    simpa [P, effectProb, moment, Algebra.mul_smul_comm, Matrix.trace_add, Complex.add_re,
      Matrix.trace_smul, Complex.real_smul] using h
  clear h
  have hc' : c ^ s = Real.exp (s * u) ^ n := by
    rw [Real.rpow_def_of_pos hc, show Real.log c = (n : ℝ) * u by simp [c], ← Real.exp_nat_mul]
    congr 1
    ring
  rw [moment_copies n hA hB s, hc', ← mul_pow] at h'
  have hb := effect_prob_nonneg (copies_psd n hB) hp.1.1
  have ha := effect_prob_nonneg (copies_psd n hA) hp.1.2
  refine ⟨P, hp, by nlinarith [mul_nonneg hc.le hb], ?_⟩
  have ht : c * effectProb P (copies n B) ≤ (Real.exp (s * u) * moment A B s) ^ n := by linarith
  have hbeta : effectProb P (copies n B) ≤ (Real.exp (s * u) * moment A B s) ^ n / c :=
    (le_div_iff₀ hc).mpr (by rwa [mul_comm])
  simpa [div_eq_mul_inv, c, ← Real.exp_neg, neg_mul] using hbeta

end AsymptoticTests

section CompositeTests

open Filter Set Topology
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I]

private lemma dominates_ball {A X : Mat I} (hA : A.PosSemidef) (hX : X.PosSemidef)
    {d : ℝ} (hx : X ∈ Metric.ball A d) : X ≤ A + d • (1 : Mat I) := by
  change dist X A < d at hx
  rw [dist_eq_norm] at hx
  have hs := (hX.isHermitian.sub hA.isHermitian).isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hs
  have hl : X - A ≤ d • (1 : Mat I) := hs.trans (smul_le_smul_of_nonneg_right (le_of_lt hx) Matrix.PosSemidef.one.nonneg)
  have hh := sub_le_iff_le_add.mp hl
  simpa [add_comm] using hh

/-- A finite open cover of the null set gives one test at every sufficiently large copy number. -/
private lemma composite_tests [Nonempty I] {S : Set (Mat I)} (hS : IsCompact S)
    (hD : ∀ A ∈ S, IsDensityMatrix A) {B : Mat I} (hB : IsDensityMatrix B)
    {t u eps : ℝ} (ht : 0 ≤ t) (htu : t < u) (heps : 0 < eps)
    (hgap : ∀ A ∈ S, ENNReal.ofReal (u / Real.log 2) < relativeBits A B) :
    ∀ᶠ n : ℕ in atTop, ∃ T : Mat (Fin n → I), IsEffect T ∧
      (∀ A ∈ S, effectProb (1 - T) (copies n A) ≤ eps) ∧
      effectProb T (copies n B) ≤ Real.exp (-(n : ℝ) * t) := by
  have local_moment (A : S) : ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧
      Real.exp (s * u) * moment (A.1 + d • (1 : Mat I)) B s < 1 := by
    obtain ⟨s, hs, hm⟩ := moment_below_one (hD A.1 A.2) hB u (ht.trans htu.le) (hgap A.1 A.2)
    obtain ⟨d, hd, hm'⟩ := perturb_moment (hD A.1 A.2).1 hs hm
    exact ⟨s, hs, d, hd, hm'⟩
  choose s hs d hd hm using local_moment
  let U (A : S) := Metric.ball A.1 (d A)
  obtain ⟨F, hF⟩ := hS.elim_finite_subcover U (fun _ => Metric.isOpen_ball) (fun A hA =>
    Set.mem_iUnion.mpr ⟨⟨A, hA⟩, Metric.mem_ball_self (hd ⟨A,hA⟩)⟩)
  let Shift (A : S) := A.1 + d A • (1 : Mat I)
  have hShift (A : S) : (Shift A).PosSemidef :=
    (add_nonneg (hD A.1 A.2).1.nonneg (smul_nonneg (hd A).le Matrix.PosSemidef.one.nonneg)).posSemidef
  let q (A : S) := Real.exp (s A * u) * moment (Shift A) B (s A)
  have hq0 (A : S) : 0 ≤ q A := mul_nonneg (Real.exp_pos _).le (moment_nonneg (hShift A) hB.1 _)
  have hq1 (A : S) : q A < 1 := hm A
  have hq : ∀ᶠ n : ℕ in atTop, ∀ A ∈ F, q A ^ n < eps / 2 :=
    (eventually_all_finite F.finite_toSet).2 fun A _ =>
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hq0 A) (hq1 A)).eventually (eventually_lt_nhds (by positivity))
  let c := 2 / eps
  have hc : 0 < c := by positivity
  have hcut : ∀ᶠ n : ℕ in atTop, c * F.card * Real.exp (-(n : ℝ) * (u - t)) < 1 := by
    have heq (n : ℕ) : Real.exp (-(n : ℝ) * (u - t)) = Real.exp (-(u-t)) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    simp_rw [heq]
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-(u-t))).le
      (Real.exp_lt_one_iff.mpr (by linarith : -(u-t) < 0))
    have hh : Tendsto (fun n : ℕ => (c * F.card) * Real.exp (-(u - t)) ^ n) atTop (𝓝 0) :=
      by simpa using hz.const_mul (c * F.card)
    exact hh.eventually (eventually_lt_nhds zero_lt_one)
  filter_upwards [hq, hcut] with n hn hc'
  have hp (A : F) := np_test (hShift A.1) hB.1 (hs A.1) u n
  choose P hP hAlpha hBeta using hp
  obtain ⟨T, hT, hTup, hTlo⟩ := merge_projections P hP c hc
  refine ⟨T, hT, ?_, ?_⟩
  · intro A hA
    obtain ⟨C, hCF, hAC⟩ := Set.mem_iUnion₂.mp (hF hA)
    let i : F := ⟨C, hCF⟩
    have hp' := hAlpha i
    have hdom := copies_mono n (hD A hA).1 (dominates_ball (hD C.1 C.2).1 (hD A hA).1 hAC)
    have hpass := (ep_mono_right (hP i).1.2 hdom).trans (hp'.trans (hn C hCF).le)
    have ha := copies_density n (hD A hA)
    have hmono := ep_mono_left ha.1 (hTlo i)
    rw [ep_smul] at hmono
    rw [ep_sub, ep_one ha] at hpass ⊢
    have hl : 0 ≤ c / (1 + c) := by positivity
    have hle : c / (1 + c) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have h1 : 1 - c / (1 + c) ≤ eps / 2 := by
      have h : c * (eps / 2) = 1 := by dsimp [c]; field_simp
      have hden : 0 < 1 + c := by positivity
      have eqn : 1 - c / (1 + c) = 1 / (1 + c) := by field_simp [hden.ne']; ring
      rw [eqn]
      apply (div_le_iff₀ hden).mpr
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (show 1 - eps / 2 ≤ effectProb (P i) (copies n A) by linarith) hl,
      mul_le_mul_of_nonneg_right hle (show 0 ≤ eps / 2 by positivity)]
  · calc
      effectProb T (copies n B) ≤ effectProb (c • ∑ i, P i) (copies n B) :=
        ep_mono_left (copies_psd n hB.1) hTup
      _ = c * ∑ i, effectProb (P i) (copies n B) := by rw [ep_smul, ep_sum]
      _ ≤ c * ∑ _i : F, Real.exp (-(n : ℝ) * u) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        apply Finset.sum_le_sum
        intro i _
        exact (hBeta i).trans (mul_le_of_le_one_left (Real.exp_pos _).le
          (pow_le_one₀ (hq0 i.1) (hq1 i.1).le))
      _ = (c * F.card * Real.exp (-(n : ℝ) * (u - t))) * Real.exp (-(n : ℝ) * t) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-(n : ℝ) * t) := mul_le_of_le_one_left (Real.exp_pos _).le hc'.le

end CompositeTests

section Converse

open scoped Matrix.Norms.L2Operator
open Set

variable {I : Type*} [Fintype I]

private lemma spectral_test_bound {A B T : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (hT : IsEffect T) (hs : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin)
    {r : ℝ} (hr : 0 < r) :
    effectProb T A ≤ Real.sqrt ((entropyTrace A B + 1) / r) +
      Real.sqrt (Real.exp r * effectProb T B) := by
  let U := hA.1.isHermitian.eigenvectorUnitary
  let W := hB.1.isHermitian.eigenvectorUnitary
  let a := hA.1.isHermitian.eigenvalues
  let b := hB.1.isHermitian.eigenvalues
  have ha (i : I) : 0 ≤ a i := hA.1.eigenvalues_nonneg i
  have hb (j : I) : 0 ≤ b j := hB.1.eigenvalues_nonneg j
  have ea : A = conjU U (realDiag a) := hA.1.isHermitian.spectral_theorem
  have eb : B = conjU W (realDiag b) := hB.1.isHermitian.spectral_theorem
  let V : Mat I := (W : Mat I)ᴴ * (U : Mat I)
  let K : Mat I := (W : Mat I)ᴴ * T * (U : Mat I)
  let p (ij : I × I) := a ij.2 * Complex.normSq (V ij.1 ij.2)
  let q (ij : I × I) := b ij.1 * Complex.normSq (V ij.1 ij.2)
  let pa (ij : I × I) := a ij.2 * Complex.normSq (K ij.1 ij.2)
  let pb (ij : I × I) := b ij.1 * Complex.normSq (K ij.1 ij.2)
  let L (ij : I × I) := Real.log (a ij.2) - Real.log (b ij.1)
  let high : Finset (I × I) := Finset.univ.filter (fun ij => r < L ij)
  let low : Finset (I × I) := Finset.univ.filter (fun ij => ¬ r < L ij)
  have hp0 (ij) : 0 ≤ p ij := mul_nonneg (ha _) (Complex.normSq_nonneg _)
  have hq0 (ij) : 0 ≤ q ij := mul_nonneg (hb _) (Complex.normSq_nonneg _)
  have hpa0 (ij) : 0 ≤ pa ij := mul_nonneg (ha _) (Complex.normSq_nonneg _)
  have hpb0 (ij) : 0 ≤ pb ij := mul_nonneg (hb _) (Complex.normSq_nonneg _)
  have hp : ∑ ij, p ij = 1 := by
    change ∑ ij : I × I, a ij.2 * overlap U W ij.1 ij.2 = 1
    simp_rw [mul_comm (a _), Fintype.sum_prod_type]
    exact (spectral_mass U W a).trans (density_eigen_sum hA)
  have hq : ∑ ij, q ij = 1 := by
    change ∑ ij : I × I, b ij.1 * overlap U W ij.1 ij.2 = 1
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, overlap_row, density_eigen_sum hB, b]
  have hpz (ij : I × I) (hj : b ij.1 = 0) : p ij = 0 := by
    have hz := (kernel_weight W b hA.1).mp (eb ▸ hs) ij.1 hj
    rw [ea, weight_overlap] at hz
    simpa [p, V, overlap, mul_comm] using
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (overlap_nonneg U W ij.1 i) (ha i))).mp
        hz ij.2 (Finset.mem_univ ij.2)
  have hent : ∑ ij, p ij * L ij = entropyTrace A B := by
    rw [ea, eb, entropy_spectral _ _ _ _ ha, Fintype.sum_prod_type]
    simp only [p, V, L, overlap, mul_comm (a _)]
  have hpa : ∑ ij, pa ij = effectProb (T * T) A := by
    have hKK : Kᴴ * K = (U : Mat I)ᴴ * (T * T) * (U : Mat I) := by
      unfold K
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT.1.isHermitian.eq]
      calc
        _ = (U : Mat I)ᴴ * T * ((W : Mat I) * (W : Mat I)ᴴ) * T * (U : Mat I) := by noncomm_ring
        _ = _ := by rw [unitary_right, mul_one]; noncomm_ring
    have hc (i : I) : ∑ j, Complex.normSq (K j i) = weightDiag U (T * T) i := by
      have hh := congrArg (fun M : Mat I => (M i i).re) hKK
      rw [Matrix.mul_apply (M := Kᴴ)] at hh
      simpa only [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
        Complex.re_sum, Complex.ofReal_re, weightDiag] using hh
    conv_rhs => rw [ea, effectProb, trace_conjDiag]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [pa, ← Finset.mul_sum, hc, mul_comm (a _)]
    simp_rw [← Finset.sum_mul, hc]
  have hpb : ∑ ij, pb ij = effectProb (T * T) B := by
    have hKK : K * Kᴴ = (W : Mat I)ᴴ * (T * T) * (W : Mat I) := by
      unfold K
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT.1.isHermitian.eq]
      calc
        _ = (W : Mat I)ᴴ * T * ((U : Mat I) * (U : Mat I)ᴴ) * T * (W : Mat I) := by noncomm_ring
        _ = _ := by rw [unitary_right, mul_one]; noncomm_ring
    have hc (j : I) : ∑ i, Complex.normSq (K j i) = weightDiag W (T * T) j := by
      have hh := congrArg (fun M : Mat I => (M j j).re) hKK
      rw [Matrix.mul_apply (M := K)] at hh
      simpa only [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
        Complex.re_sum, Complex.ofReal_re, weightDiag] using hh
    conv_rhs => rw [eb, effectProb, trace_conjDiag]
    rw [Fintype.sum_prod_type]
    simp only [pb, ← Finset.mul_sum, hc, mul_comm (b _)]
    simp_rw [← Finset.sum_mul, hc]
  have hsq : T * T ≤ T := by
    simpa [pow_two] using CStarAlgebra.pow_antitone hT.1.nonneg (Matrix.le_iff.mpr hT.2) (show (1 : ℕ) ≤ 2 by norm_num)
  have haa : ∑ ij, pa ij ≤ 1 := by
    rw [hpa, ← ep_one hA]
    exact (ep_mono_left hA.1 hsq).trans (ep_mono_left hA.1 (Matrix.le_iff.mpr hT.2))
  have hbb : ∑ ij, pb ij ≤ effectProb T B := hpb ▸ ep_mono_left hB.1 hsq
  have htrace : effectProb T A ≤ ∑ ij, Real.sqrt (p ij) * Real.sqrt (pa ij) := by
    have hVK : Vᴴ * K = (U : Mat I)ᴴ * T * (U : Mat I) := by
      unfold V K
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc
        _ = (U : Mat I)ᴴ * ((W : Mat I) * (W : Mat I)ᴴ) * T * (U : Mat I) := by noncomm_ring
        _ = _ := by rw [unitary_right, mul_one]
    conv_lhs => rw [ea, effectProb, trace_conjDiag]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i _
    simp only [weightDiag, ← hVK, Matrix.mul_apply (M := Vᴴ), Matrix.conjTranspose_apply,
      Complex.re_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    simp only [p, pa, Real.sqrt_mul (ha i), Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [show √(a i) * ‖V j i‖ * (√(a i) * ‖K j i‖) = (‖V j i‖ * ‖K j i‖) * a i by
      calc
        _ = (√(a i) * √(a i)) * (‖V j i‖ * ‖K j i‖) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (ha i), mul_comm]]
    apply mul_le_mul_of_nonneg_right _ (ha i)
    simpa [norm_mul, Matrix.conjTranspose_apply] using Complex.re_le_norm (star (V j i) * K j i)
  have hhigh_mass : ∑ x ∈ high, p x ≤ (entropyTrace A B + 1) / r := by
    apply (le_div_iff₀ hr).mpr
    rw [Finset.sum_mul, ← hent, ← hq, ← Finset.sum_add_distrib]
    have term (ij : I × I) : p ij * max (L ij) 0 ≤ p ij * L ij + q ij := by
      by_cases h : 0 ≤ L ij
      · rw [max_eq_left h]; linarith [hq0 ij]
      rw [max_eq_right (le_of_not_ge h), mul_zero]
      by_cases ha0 : a ij.2 = 0
      · simpa [p, ha0] using hq0 ij
      by_cases hb0 : b ij.1 = 0
      · simpa [hpz ij hb0] using hq0 ij
      have ha' : 0 < a ij.2 := (ha _).lt_of_ne' ha0
      have hb' : 0 < b ij.1 := (hb _).lt_of_ne' hb0
      have hlog := Real.log_le_sub_one_of_pos (div_pos hb' ha')
      rw [Real.log_div hb0 ha0] at hlog
      have hbound := (le_div_iff₀ ha').mp (show Real.log (b ij.1) - Real.log (a ij.2) + 1 ≤ b ij.1 / a ij.2 by linarith)
      have hbound' : 0 ≤ a ij.2 * L ij + b ij.1 := by dsimp [L]; nlinarith
      simpa [p, q, add_mul, mul_assoc, mul_comm (L ij)] using mul_nonneg hbound' (Complex.normSq_nonneg (V ij.1 ij.2))
    calc
      ∑ x ∈ high, p x * r ≤ ∑ x ∈ high, p x * max (L x) 0 := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (hp0 x)
        exact (Finset.mem_filter.mp hx).2.le.trans (le_max_left _ _)
      _ ≤ ∑ x, p x * max (L x) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => mul_nonneg (hp0 x) (le_max_right _ _))
      _ ≤ ∑ x, (p x * L x + q x) := Finset.sum_le_sum fun x _ => term x
  have hlow_comp (ij : I × I) (hij : ij ∈ low) :
      Real.sqrt (pa ij) ≤ Real.sqrt (Real.exp r * pb ij) ∨ p ij = 0 := by
    by_cases ha0 : a ij.2 = 0
    · exact Or.inr (by simp [p, ha0])
    by_cases hb0 : b ij.1 = 0
    · exact Or.inr (hpz ij hb0)
    have hlog : L ij ≤ r := le_of_not_gt (Finset.mem_filter.mp hij).2
    have hratio : a ij.2 ≤ Real.exp r * b ij.1 := by
      have ha' : 0 < a ij.2 := (ha _).lt_of_ne' ha0
      have hb' : 0 < b ij.1 := (hb _).lt_of_ne' hb0
      change Real.log (a ij.2) - Real.log (b ij.1) ≤ r at hlog
      rw [← Real.log_div ha0 hb0, Real.log_le_iff_le_exp (div_pos ha' hb')] at hlog
      exact (div_le_iff₀ hb').mp hlog
    exact Or.inl (Real.sqrt_le_sqrt (by
      simpa [pa, pb, mul_assoc] using mul_le_mul_of_nonneg_right hratio (Complex.normSq_nonneg (K ij.1 ij.2))))
  refine htrace.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun ij => r < L ij)]
  apply add_le_add
  · apply (Real.sum_sqrt_mul_sqrt_le high hp0 hpa0).trans
    have hhi : ∑ ij ∈ high, pa ij ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hpa0 x)).trans haa
    calc
      _ ≤ Real.sqrt ((entropyTrace A B + 1) / r) * Real.sqrt 1 := by gcongr
      _ = _ := by simp
  · trans ∑ ij ∈ low, Real.sqrt (p ij) * Real.sqrt (Real.exp r * pb ij)
    · apply Finset.sum_le_sum
      intro ij hij
      rcases hlow_comp ij hij with h | h
      · exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      · simp [h]
    apply (Real.sum_sqrt_mul_sqrt_le low hp0 (fun x => mul_nonneg (Real.exp_pos r).le (hpb0 x))).trans
    have hpl : ∑ ij ∈ low, p ij ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => hp0 x)).trans_eq hp
    have hbl : ∑ ij ∈ low, Real.exp r * pb ij ≤ Real.exp r * effectProb T B := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun x _ _ => hpb0 x)).trans hbb) (Real.exp_pos _).le
    calc
      _ ≤ Real.sqrt 1 * Real.sqrt (Real.exp r * effectProb T B) := by gcongr
      _ = _ := by simp

end Converse

section Bounds

open Filter Set Topology
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I]

private def score (q : ℝ) : ℝ≥0∞ :=
  if q = 0 then ⊤ else ENNReal.ofReal (-Real.logb 2 q)

private def factor (eps : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 / (1 - 2 * eps)^2)

private def bias (eps : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 / (1 - 2 * eps)^2 + 1 - 2 * Real.log eps) / Real.log 2)

private lemma score_bound {A B T : Mat I} (hA : IsDensityMatrix A) (hB : IsDensityMatrix B)
    (hT : IsEffect T) {eps : ℝ} (he : 0 < eps) (he' : eps < 1/2)
    (ha : effectProb (1 - T) A ≤ eps) :
    score (effectProb T B) ≤ factor eps * relativeBits A B + bias eps := by
  rw [relativeBits_supportedDef hA hB]
  by_cases h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin
  · rw [if_pos h]
    let d := entropyTrace A B
    let r := (d + 1) / (1 - 2 * eps)^2 + 1
    have hd : 0 ≤ d := entropyTrace_nonneg hA hB h
    have hp : 0 < 1 - 2 * eps := by linarith
    have hs : 0 < (1 - 2 * eps)^2 := by positivity
    have hr : 0 < r := by dsimp [r]; positivity
    have hsmall : Real.sqrt ((d + 1) / r) < 1 - 2 * eps := by
      apply (Real.sqrt_lt' hp).mpr
      apply (div_lt_iff₀ hr).mpr
      dsimp [r]
      rw [mul_add, mul_div_cancel₀ _ hs.ne', mul_one]
      linarith
    have hb := effect_prob_nonneg hB.1 hT.1
    have hbig := spectral_test_bound hA hB hT h hr
    have hbnd : eps < Real.sqrt (Real.exp r * effectProb T B) := by
      rw [ep_sub, ep_one hA] at ha
      change effectProb T A ≤ Real.sqrt ((d + 1) / r) + _ at hbig
      linarith
    have hbs : eps^2 ≤ Real.exp r * effectProb T B := by
      have hm := (Real.sq_sqrt (mul_nonneg (Real.exp_pos r).le hb))
      nlinarith [Real.sqrt_nonneg (Real.exp r * effectProb T B)]
    have hb' : 0 < effectProb T B := by
      by_contra! hn
      have hz := le_antisymm hn hb
      rw [hz, mul_zero] at hbs
      nlinarith
    have hl := Real.log_le_log (sq_pos_of_pos he) hbs
    rw [Real.log_pow, Real.log_mul (Real.exp_ne_zero _) hb'.ne', Real.log_exp] at hl
    norm_num at hl
    have hlog : -Real.log (effectProb T B) ≤ r - 2 * Real.log eps := by linarith
    have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hbias : 0 ≤ (1 / (1 - 2 * eps)^2 + 1 - 2 * Real.log eps) / Real.log 2 := by
      have hle := Real.log_nonpos he.le (by linarith : eps ≤ 1)
      apply div_nonneg _ hln.le
      linarith [show 0 ≤ 1 / (1 - 2 * eps)^2 by positivity]
    simp only [score, if_neg hb'.ne', factor, bias]
    rw [← ENNReal.ofReal_div_of_pos hln, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (1 - 2 * eps)^2),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (div_nonneg hd hln.le)) hbias]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.logb, ← neg_div]
    have hh : (1 / (1 - 2 * eps)^2) * (d / Real.log 2) +
        (1 / (1 - 2 * eps)^2 + 1 - 2 * Real.log eps) / Real.log 2 = (r - 2 * Real.log eps) / Real.log 2 := by
      dsimp [r]; ring
    rw [hh]
    exact (div_le_div_iff_of_pos_right hln).mpr hlog
  · have hp : 0 < 1 - 2 * eps := by linarith
    have hf : factor eps ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (1 - 2 * eps)^2)).ne'
    rw [if_neg h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top, ENNReal.mul_top hf, top_add]
    exact le_top

end Bounds

section Rates

open Filter Set Topology

private lemma relativeBits_decEq {I : Type*} [Fintype I] (d e : DecidableEq I) (A B : Mat I) :
    @relativeBits I _ d A B = @relativeBits I _ e A B := by
  rw [Subsingleton.elim d e]

private lemma testingBits_decEq {I : Type*} [Fintype I] (d e : DecidableEq I)
    (S : Set (Mat I)) (B : Mat I) (eps : ℝ) : @testingBits I _ d S B eps = @testingBits I _ e S B eps := by
  rw [Subsingleton.elim d e]

open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I]

private def copySet (n : ℕ) (S : Set (Mat I)) : Set (Mat (Fin n → I)) := copies n '' S

private def familyRate {P : Type*} (S : P → Set (Mat I)) (B : P → Mat I)
    (k n : ℕ) (eps : ℝ) : ℝ≥0∞ :=
  (⨆ x : P, testingBits (copySet (n+1) (S x)) (copies (n+1) (B x)) eps) / ((k * (n+1) : ℕ) : ℝ≥0∞)

private def familyValue {P : Type*} (S : P → Set (Mat I)) (B : P → Mat I) (k : ℕ) : ℝ≥0∞ :=
  ⨆ x : P, (⨅ A : S x, relativeBits A.1 (B x)) / (k : ℝ≥0∞)

private lemma exists_min_relative {S : Set (Mat I)} (hS : IsCompact S) (hne : S.Nonempty)
    (hD : ∀ A ∈ S, IsDensityMatrix A) {B : Mat I} (hB : IsDensityMatrix B) :
    ∃ X ∈ S, ∀ A ∈ S, relativeBits X B ≤ relativeBits A B := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hne' : (Set.univ : Set S).Nonempty := ⟨⟨hne.choose, hne.choose_spec⟩, Set.mem_univ _⟩
  have hl : LowerSemicontinuousOn (fun A : S => relativeBits A.1 B) (Set.univ : Set S) :=
    (lsc_relativeBits continuous_subtype_val (fun A => hD A.1 A.2) hB).lowerSemicontinuousOn _
  obtain ⟨X, _, hX⟩ := hl.exists_isMinOn hne' isCompact_univ
  exact ⟨X.1, X.2, fun A hA => hX (Set.mem_univ (⟨A,hA⟩ : S))⟩

private lemma score_atLeast {q t : ℝ} (hq : 0 ≤ q) (h : q ≤ Real.exp (-t)) :
    ENNReal.ofReal (t / Real.log 2) ≤ score q := by
  by_cases h0 : q = 0
  · simp [score, h0]
  have hLog := Real.log_le_log (lt_of_le_of_ne hq (Ne.symm h0)) h
  rw [Real.log_exp] at hLog
  simp only [score, if_neg h0, Real.logb, ← neg_div]
  exact ENNReal.ofReal_le_ofReal ((div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))).mpr (by linarith))

private lemma family_lower [Nonempty I] {P : Type*} (S : P → Set (Mat I)) (B : P → Mat I)
    (hS : ∀ x, IsCompact (S x)) (hA : ∀ x A, A ∈ S x → IsDensityMatrix A)
    (hB : ∀ x, IsDensityMatrix (B x)) {k : ℕ} (hk : 0 < k) {eps : ℝ} (heps : 0 < eps) :
    familyValue S B k ≤ liminf (fun n => familyRate S B k n eps) atTop := by
  unfold familyValue
  apply iSup_le
  intro x
  apply le_of_forall_lt_imp_le_of_dense
  intro v hv
  let w := v * (k : ℝ≥0∞)
  have hw : w < ⨅ A : S x, relativeBits A.1 (B x) := ENNReal.mul_lt_of_lt_div hv
  obtain ⟨u', hwu, huD⟩ := exists_between hw
  have hu' : u' ≠ ⊤ := (huD.trans_le le_top).ne
  have hw' : w ≠ ⊤ := (hwu.trans_le le_top).ne
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := w.toReal * Real.log 2
  let u := u'.toReal * Real.log 2
  have ht : 0 ≤ t := mul_nonneg ENNReal.toReal_nonneg hlog.le
  have htu : t < u := mul_lt_mul_of_pos_right ((ENNReal.toReal_lt_toReal hw' hu').mpr hwu) hlog
  have ht_eq : ENNReal.ofReal (t / Real.log 2) = w := by
    dsimp [t]; rw [mul_div_cancel_right₀ _ hlog.ne', ENNReal.ofReal_toReal hw']
  have hu_eq : ENNReal.ofReal (u / Real.log 2) = u' := by
    dsimp [u]; rw [mul_div_cancel_right₀ _ hlog.ne', ENNReal.ofReal_toReal hu']
  have htest := composite_tests (hS x) (hA x) (hB x) ht htu heps
    (fun A hA' => hu_eq ▸ huD.trans_le (iInf_le _ (⟨A,hA'⟩ : S x)))
  have hsuc : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  apply le_liminf_of_le (hf := by isBoundedDefault)
  filter_upwards [hsuc.eventually htest] with n ⟨T, hT, hTa, hTb⟩
  have ha : ∀ A ∈ copySet (n+1) (S x), effectProb (1 - T) A ≤ eps := by
    rintro _ ⟨A, hm, rfl⟩
    exact hTa A hm
  have hscore := score_atLeast (t := ((n+1 : ℕ) : ℝ) * t)
    (effect_prob_nonneg (copies_psd (n+1) (hB x).1) hT.1) (by simpa only [neg_mul] using hTb)
  rw [show ((↑(n+1) : ℝ) * t) / Real.log 2 = (↑(n+1) : ℝ) * (t / Real.log 2) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ht_eq] at hscore
  have hnum : ((n+1 : ℕ) : ℝ≥0∞) * w ≤ testingBits (copySet (n+1) (S x)) (copies (n+1) (B x)) eps :=
    hscore.trans (le_iSup (fun T' : {T' : Mat (Fin (n + 1) → I) // IsEffect T' ∧
        ∀ A ∈ copySet (n+1) (S x), effectProb (1 - T') A ≤ eps} => score (effectProb T'.1 (copies (n+1) (B x))))
      ⟨T, hT, ha⟩)
  unfold familyRate
  have hNk : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk.ne'
  have hNn : ((n+1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hsup := le_iSup (fun y : P => testingBits (copySet (n+1) (S y)) (copies (n+1) (B y)) eps) x
  have hh := ENNReal.div_le_div_right (hnum.trans hsup) (((k * (n+1) : ℕ) : ℝ≥0∞))
  dsimp only [w] at hh
  rw [Nat.cast_mul, mul_comm (k : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ hNn (ENNReal.natCast_ne_top _),
    ENNReal.mul_div_cancel_right hNk (ENNReal.natCast_ne_top _)] at hh
  simpa only [Nat.cast_mul, mul_comm (k : ℝ≥0∞)] using hh

private lemma family_upper {P : Type*} (S : P → Set (Mat I)) (B : P → Mat I)
    (hS : ∀ x, IsCompact (S x)) (hne : ∀ x, (S x).Nonempty) (hA : ∀ x A, A ∈ S x → IsDensityMatrix A)
    (hB : ∀ x, IsDensityMatrix (B x)) {k : ℕ} (hk : 0 < k) {eps : ℝ} (he : 0 < eps) (he' : eps < 1/2) :
    limsup (fun n => familyRate S B k n eps) atTop ≤ factor eps * familyValue S B k := by
  let c := factor eps * familyValue S B k
  have hbound (n : ℕ) : familyRate S B k n eps ≤ c + bias eps / ((k*(n+1) : ℕ) : ℝ≥0∞) := by
    unfold familyRate
    rw [ENNReal.iSup_div]
    apply iSup_le
    intro x
    obtain ⟨A, hAm, hmin⟩ := exists_min_relative (hS x) (hne x) (hA x) (hB x)
    have hv : relativeBits A (B x) / (k : ℝ≥0∞) ≤ familyValue S B k := by
      have hEq : (⨅ X : S x, relativeBits X.1 (B x)) = relativeBits A (B x) :=
        le_antisymm (iInf_le _ (⟨A,hAm⟩ : S x)) (le_iInf fun X => hmin X.1 X.2)
      rw [← hEq]
      exact le_iSup (fun x => (⨅ X : S x, relativeBits X.1 (B x)) / (k : ℝ≥0∞)) x
    unfold testingBits
    rw [ENNReal.iSup_div]
    apply iSup_le
    intro T
    have hT := score_bound (copies_density (n+1) (hA x A hAm)) (copies_density (n+1) (hB x)) T.2.1 he he'
      (T.2.2 (copies (n+1) A) ⟨A,hAm,rfl⟩)
    rw [copies_rel _ (hA x A hAm) (hB x)] at hT
    have hNn : ((n+1 : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    refine (ENNReal.div_le_div_right hT _).trans ?_
    rw [ENNReal.add_div, Nat.cast_mul, ← mul_assoc (factor eps), mul_comm _ ((n+1 : ℕ) : ℝ≥0∞),
      mul_assoc ((n+1 : ℕ) : ℝ≥0∞), mul_comm (k : ℝ≥0∞),
      ENNReal.mul_div_mul_left _ _ hNn (ENNReal.natCast_ne_top _),
      show factor eps * relativeBits A (B x) / (k : ℝ≥0∞) =
          factor eps * (relativeBits A (B x) / (k : ℝ≥0∞)) by simp only [div_eq_mul_inv, mul_assoc]]
    refine add_le_add ?_ le_rfl
    change factor eps * (relativeBits A (B x) / (k : ℝ≥0∞)) ≤ factor eps * familyValue S B k
    gcongr
  have hn : Tendsto (fun n : ℕ => ((k*(n+1) : ℕ) : ℝ≥0∞)) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_nat_nhds_top.comp (tendsto_atTop_mono (fun n => by dsimp; nlinarith) tendsto_id)
  have hzero : Tendsto (fun n : ℕ => bias eps / ((k*(n+1) : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
    have hInv : Tendsto (fun n : ℕ => (((k*(n+1) : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) := by
      simpa only [ENNReal.inv_top] using (tendsto_inv_iff.mpr hn)
    simpa only [div_eq_mul_inv, mul_zero] using (ENNReal.Tendsto.const_mul (a := bias eps) hInv (Or.inr ENNReal.ofReal_ne_top))
  have ht : Tendsto (fun n : ℕ => c + bias eps / ((k*(n+1) : ℕ) : ℝ≥0∞)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c) (f := (atTop : Filter ℕ))).add hzero
  change limsup (fun n => familyRate S B k n eps) atTop ≤ c
  rw [← ht.limsup_eq]
  exact limsup_le_limsup (Eventually.of_forall hbound)

private lemma family_stein [Nonempty I] {P : Type*} (S : P → Set (Mat I)) (B : P → Mat I)
    (hS : ∀ x, IsCompact (S x)) (hne : ∀ x, (S x).Nonempty) (hA : ∀ x A, A ∈ S x → IsDensityMatrix A)
    (hB : ∀ x, IsDensityMatrix (B x)) {k : ℕ} (hk : 0 < k) :
    HasSteinValue (familyRate S B k) (familyValue S B k) := by
  let g := familyRate S B k
  let v := familyValue S B k
  let f := 𝓝[Set.Ioo 0 1] (0 : ℝ)
  have hfactor : Tendsto factor f (𝓝 1) := by
    have h : ContinuousAt (fun eps : ℝ => 1 / (1 - 2 * eps)^2) 0 := by fun_prop (disch := norm_num)
    have ht : Tendsto factor (𝓝 0) (𝓝 1) := by
      have hh : ContinuousAt factor 0 := ENNReal.continuous_ofReal.continuousAt.comp h
      have hf0 : factor 0 = 1 := by norm_num [factor]
      exact hf0 ▸ hh.tendsto
    exact ht.mono_left nhdsWithin_le_nhds
  have hmul : Tendsto (fun eps => factor eps * v) f (𝓝 v) := by
    simpa using ENNReal.Tendsto.mul_const hfactor (Or.inl one_ne_zero)
  have hnear : ∀ᶠ eps in f, 0 < eps ∧ eps < 1/2 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0 : ℝ) < 1/2 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with eps hε hε'
    exact ⟨hε.1,hε'⟩
  have h₁ : ∀ᶠ eps in f, v ≤ liminf (fun n => g n eps) atTop :=
    hnear.mono (fun eps h => family_lower S B hS hA hB hk h.1)
  have h₂ : ∀ᶠ eps in f, limsup (fun n => g n eps) atTop ≤ factor eps * v :=
    hnear.mono (fun eps h => family_upper S B hS hne hA hB hk h.1 h.2)
  have h₃ (eps : ℝ) : liminf (fun n => g n eps) atTop ≤ limsup (fun n => g n eps) atTop := liminf_le_limsup
  have squeeze {m : ℝ → ℝ≥0∞} (hlo : ∀ᶠ eps in f, v ≤ m eps) (hhi : ∀ᶠ eps in f, m eps ≤ factor eps * v) :
      Tendsto m f (𝓝 v) := by
    refine tendsto_order.mpr ⟨fun y hy => hlo.mono fun _ he => hy.trans_le he, fun y hy => ?_⟩
    filter_upwards [hhi, (tendsto_order.mp hmul).2 y hy] with e he hu using he.trans_lt hu
  exact ⟨squeeze h₁ (h₂.mono fun e he => (h₃ e).trans he), squeeze (h₁.mono fun e he => he.trans (h₃ e)) h₂⟩

end Rates

open Filter Topology

section Product

open Filter Set Topology
open scoped Matrix.Norms.L2Operator

variable {a b r k : ℕ}

private lemma adm_output_density {X : Mat (Reg r a k)} (hX : X ∈ admissible r a k .product)
    {Φ : Maps a b} (hΦ : IsChannel Φ) : IsDensityMatrix (output r k Φ X) := by
  obtain ⟨_, tau, hτ, rfl⟩ := hX
  rw [output_probe]
  exact probe_density (fun i => tensor_density hΦ (hτ i))

private def outputSet (R : Set (Maps a b)) (X : Mat (Reg r a k)) : Set (Mat (Reg r b k)) :=
  (fun Φ => output r k Φ X) '' R

private lemma outputSet_compact {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N)
    (X : Mat (Reg r a k)) : IsCompact (outputSet R X) :=
  (R_compact h.2.2.2.1 h.2.2.2.2.2.1).image (cont_output X)

private lemma outputSet_nonempty {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N)
    (X : Mat (Reg r a k)) : (outputSet R X).Nonempty := h.2.2.1.image _

private lemma outputSet_density {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N)
    {X : Mat (Reg r a k)} (hX : X ∈ admissible r a k .product) {A : Mat (Reg r b k)}
    (hA : A ∈ outputSet R X) : IsDensityMatrix A := by
  obtain ⟨Φ,hΦ,rfl⟩ := hA
  exact adm_output_density hX (h.2.2.2.2.2.1 Φ hΦ)

private lemma familyRate_product (R : Set (Maps a b)) (N : Maps a b) :
    familyRate (fun X : admissible r a k .product => outputSet R X.1) (fun X => output r k N X.1) k =
      blockRate r R N k (admissible r a k .product) := by
  funext n eps
  unfold familyRate blockRate
  congr 1
  apply iSup_congr
  intro X
  have heq : copySet (n+1) (outputSet R X.1) =
      {Y | ∃ Φ ∈ R, Y = copies (n+1) (output r k Φ X.1)} := by
    ext Y
    constructor
    · rintro ⟨A, ⟨Φ,hΦ,rfl⟩, rfl⟩
      exact ⟨Φ,hΦ,rfl⟩
    · rintro ⟨Φ,hΦ,rfl⟩
      exact ⟨_, ⟨Φ,hΦ,rfl⟩, rfl⟩
  rw [heq]
  apply testingBits_decEq

private lemma familyValue_product (R : Set (Maps a b)) (N : Maps a b) :
    familyValue (fun X : admissible r a k .product => outputSet R X.1) (fun X => output r k N X.1) k =
      finiteValue r R N k .product := by
  unfold familyValue finiteValue
  apply iSup_congr
  intro X
  congr 1
  apply le_antisymm
  · apply le_iInf
    intro Φ
    apply (iInf_le _ (⟨output r k Φ.1 X.1, ⟨Φ.1,Φ.2,rfl⟩⟩ : outputSet R X.1)).trans_eq
    apply relativeBits_decEq
  · apply le_iInf
    rintro ⟨A, Φ,hΦ,rfl⟩
    apply (iInf_le _ (⟨Φ,hΦ⟩ : R)).trans_eq
    apply relativeBits_decEq

private lemma product_relative_eq (N : Maps a b) (hN : IsChannel N) (Φ : Maps a b) (hΦ : IsChannel Φ)
    {tau : Fin k → Mat (Fin r × Fin a)} (ht : ∀ i, IsDensityMatrix (tau i)) :
    relativeBits (output r k Φ (productProbe tau)) (output r k N (productProbe tau)) =
      ∑ i, relativeBits (idTensorSuperop Φ (tau i)) (idTensorSuperop N (tau i)) := by
  rw [output_probe, output_probe]
  let A (i : Fin k) := idTensorSuperop Φ (tau i)
  let B (i : Fin k) := idTensorSuperop N (tau i)
  have h := relativeBits_tensor (groupRegisters (r := r) (a := b) (k := k))
    (A := A) (B := B) (fun i => tensor_density hΦ (ht i)) (fun i => tensor_density hN (ht i))
  refine (relativeBits_decEq _ _ _ _).trans (h.trans ?_)
  exact Finset.sum_congr rfl fun i _ => relativeBits_decEq _ _ _ _

private lemma finite_productValue {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N) :
    finiteValue r R N k .product = productValue r R N k := by
  have hp (tau : {tau : Fin k → Mat (Fin r × Fin a) // ∀ i, IsDensityMatrix (tau i)}) :
      (⨅ Φ : R, relativeBits (output r k Φ.1 (productProbe tau.1)) (output r k N (productProbe tau.1))) =
      ⨅ Φ : R, ∑ i, relativeBits (idTensorSuperop Φ.1 (tau.1 i)) (idTensorSuperop N (tau.1 i)) := by
    apply iInf_congr
    intro Φ
    exact (relativeBits_decEq _ _ _ _).trans ((product_relative_eq N h.2.2.2.2.2.2.1 Φ.1
      (h.2.2.2.2.2.1 Φ.1 Φ.2) tau.2).trans (Finset.sum_congr rfl fun i _ => relativeBits_decEq _ _ _ _))
  let D := {tau : Fin k → Mat (Fin r × Fin a) // ∀ i, IsDensityMatrix (tau i)}
  let f (tau : D) : admissible r a k .product :=
    ⟨productProbe tau.1, probe_density tau.2, tau.1, tau.2, rfl⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨X, _, tau, ht, rfl⟩
    exact ⟨⟨tau, ht⟩, rfl⟩
  let g (X : admissible r a k .product) : ℝ≥0∞ :=
    (⨅ Φ : R, relativeBits (output r k Φ.1 X.1) (output r k N X.1)) / (k : ℝ≥0∞)
  have hg : finiteValue r R N k .product = ⨆ X, g X := by
    unfold finiteValue
    apply iSup_congr
    intro X
    unfold g
    refine congrArg (fun v : ℝ≥0∞ => v / (k : ℝ≥0∞)) ?_
    apply iInf_congr
    intro Φ
    apply relativeBits_decEq
  rw [hg, ← hsurj.iSup_comp g]
  unfold productValue
  apply iSup_congr
  intro tau
  dsimp only [f, g]
  refine congrArg (fun v : ℝ≥0∞ => v / (k : ℝ≥0∞)) ?_
  refine (hp tau).trans ?_
  exact iInf_congr fun Φ => Finset.sum_congr rfl fun i _ => relativeBits_decEq _ _ _ _

private lemma minimum_product {R : Set (Maps a b)} {N : Maps a b} (h : Setting R N) :
    MinimumAttained r R N k .product := by
  intro X hX
  obtain ⟨A, ⟨Φ,hΦ,rfl⟩, hmin⟩ := exists_min_relative (outputSet_compact h X) (outputSet_nonempty h X)
    (fun _ => outputSet_density h hX) (adm_output_density hX h.2.2.2.2.2.2.1)
  refine ⟨Φ,hΦ,fun Ψ hΨ => ?_⟩
  exact ((relativeBits_decEq _ _ _ _).le.trans (hmin _ ⟨Ψ,hΨ,rfl⟩)).trans (relativeBits_decEq _ _ _ _).le

end Product

/-- Product probes have the composite Stein rate of their product channel outputs. -/
theorem _root_.solution {a b : ℕ} (R : Set (Maps a b)) (N : Maps a b)
    (h : Setting R N) (k : ℕ) (hk : 0 < k) : ∀ r ∈ ({1, a} : Set ℕ),
      FiniteLetter r R N k .product ∧ blockExponent r R N k .product = productValue r R N k := by
  intro r hr
  have hr' : 0 < r := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact Nat.zero_lt_one
    · exact h.1
  letI : Nonempty (Reg r b k) := ⟨fun _ => ⟨0,hr'⟩, fun _ => ⟨0,h.2.1⟩⟩
  have hS := family_stein (fun X : admissible r a k .product => outputSet R X.1)
    (fun X => output r k N X.1) (fun X => outputSet_compact h X.1) (fun X => outputSet_nonempty h X.1)
    (fun X _ => outputSet_density h X.2) (fun X => adm_output_density X.2 h.2.2.2.2.2.2.1) hk
  rw [familyRate_product, familyValue_product] at hS
  letI : (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1)).NeBot := left_nhdsWithin_Ioo_neBot (by norm_num)
  have heq : blockExponent r R N k .product = finiteValue r R N k .product := hS.1.liminf_eq
  exact ⟨⟨hS, heq, minimum_product h⟩, heq.trans (finite_productValue h)⟩

end ProductStein
