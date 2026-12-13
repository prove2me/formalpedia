-- Prove2me | solution 1 for PrivCapNonAdd.depol_capC_eq
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-13T19:43:32.887792+00:00
-- url     : https://prove2.me/submissions/639de7a0-5d37-4348-9248-de87e2f14dcc

import Mathlib
import Definitions.hex_4a.hex_cc.Def_PrivCapNonAdd_Basic
import Definitions.hex_ff.hex_8d.Def_PrivCapNonAdd_LChannel
import Definitions.hex_8e.hex_fc.Def_PrivCapNonAdd_Examples
import Theorems.hex_93.hex_4d.Thm_PrivCapNonAdd_king_phase_damping_entropy

open Matrix MeasureTheory Filter Topology
open scoped ComplexOrder

open PrivCapNonAdd

/-!
# Proof of `PrivCapNonAdd.depol_capC_eq`

King (2003), arXiv:quant-ph/0204172, Theorem 1: for the `d`-dimensional depolarizing channel
`𝒟_q(ρ) = (1 - q) ρ + (q / d) I_d` with `0 < q < 1` and `2 ≤ d`, the classical capacity is
`C(𝒟_q) = log₂ d - H(1 - q + q/d, q/d, ..., q/d)`.
-/

/-! ## Section 1: Spectral, CFC, and entropy helpers -/

private lemma posSemidef_sum {ι α : Type} [Fintype α] [DecidableEq α] (s : Finset ι)
    (f : ι → Matrix α α ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma kron_conjTranspose {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    (kron A B)ᴴ = kron Aᴴ Bᴴ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [kron, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]

private lemma unitary_mul_conjTranspose {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma unitary_conjTranspose_mul {α : Type} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma posSemidef_add_posDef {α : Type} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℂ} (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  refine ⟨hA.isHermitian.add hB.isHermitian, @fun x hx => ?_⟩
  have h1 := hA.2 x
  have h2 := hB.2 hx
  have heq : (x.sum fun i xi => x.sum fun j xj => star xi * (A + B) i j * xj) =
      (x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj) +
      (x.sum fun i xi => x.sum fun j xj => star xi * B i j * xj) := by
    simp only [Finsupp.sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [heq]
  exact add_pos_of_nonneg_of_pos h1 h2

private lemma negMulLog_mul_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a * b) = a * Real.negMulLog b + Real.negMulLog a * b := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  · by_cases hb0 : b = 0
    · subst hb0; simp
    · simp only [Real.negMulLog, Real.log_mul ha0 hb0]; ring

private lemma herm_spectral {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    using hA.spectral_theorem

private lemma inner_eigenvector_eq_zero {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) {v : EuclideanSpace ℂ α} {μ : ℝ}
    (hv : A *ᵥ v.ofLp = (μ : ℂ) • v.ofLp) {k : α} (hk : hA.eigenvalues k ≠ μ) :
    hA.eigenvectorBasis.repr v k = 0 := by
  rw [OrthonormalBasis.repr_apply_apply]
  have hL : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      (μ : ℂ) * inner ℂ (hA.eigenvectorBasis k) v := by
    rw [hv]; exact inner_smul_right _ _ _
  have hself : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      inner ℂ (WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis k).ofLp)) v := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    change (A *ᵥ v.ofLp) ⬝ᵥ star (hA.eigenvectorBasis k).ofLp =
      v.ofLp ⬝ᵥ star (A *ᵥ (hA.eigenvectorBasis k).ofLp)
    have hstar : star (A *ᵥ (hA.eigenvectorBasis k).ofLp) =
        star (hA.eigenvectorBasis k).ofLp ᵥ* A := by
      ext x
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hhy := congr_fun (congr_fun hA.eq y) x
      simp only [Matrix.conjTranspose_apply] at hhy
      rw [hhy, mul_comm]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← hstar, dotProduct_comm]
  have hR : inner ℂ (hA.eigenvectorBasis k) (WithLp.toLp 2 (A *ᵥ v.ofLp)) =
      (hA.eigenvalues k : ℂ) * inner ℂ (hA.eigenvectorBasis k) v := by
    rw [hself]
    have heq : WithLp.toLp 2 (A *ᵥ (hA.eigenvectorBasis k).ofLp) =
        (hA.eigenvalues k : ℂ) • hA.eigenvectorBasis k := by
      ext x; simpa [RCLike.ofReal_eq_complex_ofReal] using congr_fun (hA.mulVec_eigenvectorBasis k) x
    rw [heq, inner_smul_left]; simp
  have hsub : inner ℂ (hA.eigenvectorBasis k) v * ((hA.eigenvalues k : ℂ) - (μ : ℂ)) = 0 := by
    linear_combination hR.symm.trans hL
  exact (mul_eq_zero.mp hsub).resolve_right fun hc => hk (Complex.ofReal_injective (sub_eq_zero.mp hc))

private lemma cfc_mulVec_of_eig {α : Type} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) {v : α → ℂ} {μ : ℝ}
    (hv : A *ᵥ v = (μ : ℂ) • v) :
    cfc f A *ᵥ v = (f μ : ℂ) • v := by
  let w : EuclideanSpace ℂ α := WithLp.toLp 2 v
  have hcfc_eb : ∀ k, cfc f A *ᵥ (hA.eigenvectorBasis k).ofLp =
      (f (hA.eigenvalues k) : ℂ) • (hA.eigenvectorBasis k).ofLp := fun k => by
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    simp only [Matrix.star_eq_conjTranspose, ← Matrix.mulVec_mulVec]
    have hu : (hA.eigenvectorUnitary : Matrix α α ℂ)ᴴ *ᵥ (hA.eigenvectorBasis k).ofLp = Pi.single k 1 := by
      ext r
      have := congr_fun (congr_fun (unitary_conjTranspose_mul hA.eigenvectorUnitary.2) r) k
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [hu]
    ext r
    simp only [Matrix.mulVec, dotProduct, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    rw [mul_comm]; rfl
  have hw : w.ofLp = ∑ k, hA.eigenvectorBasis.repr w k • (hA.eigenvectorBasis k).ofLp := by
    ext x; simpa using congr_fun (congr_arg WithLp.ofLp (hA.eigenvectorBasis.sum_repr w).symm) x
  calc cfc f A *ᵥ v = cfc f A *ᵥ w.ofLp := rfl
    _ = ∑ k, hA.eigenvectorBasis.repr w k • (cfc f A *ᵥ (hA.eigenvectorBasis k).ofLp) := by
        rw [hw, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun k _ => Matrix.mulVec_smul _ _ _
    _ = ∑ k, hA.eigenvectorBasis.repr w k • ((f μ : ℂ) • (hA.eigenvectorBasis k).ofLp) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : hA.eigenvalues k = μ
        · rw [hcfc_eb k, hk]
        · rw [inner_eigenvector_eq_zero hA hv hk, zero_smul, zero_smul]
    _ = (f μ : ℂ) • w.ofLp := by
        rw [hw, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
    _ = (f μ : ℂ) • v := rfl

private lemma cfc_conj_diag {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by
  let A : Matrix α α ℂ := U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ
  have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hU
  have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hU
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, Matrix.conjTranspose_apply]
  have hcol : ∀ j, cfc f A *ᵥ (fun i => U i j) = (f (d j) : ℂ) • (fun i => U i j) := fun j => by
    refine cfc_mulVec_of_eig hA f ?_
    simp only [A, ← Matrix.mulVec_mulVec]
    have hu : Uᴴ *ᵥ (fun i => U i j) = Pi.single j 1 := by
      ext r
      have := congr_fun (congr_fun hUhU r) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.one_apply, Pi.single_apply, eq_comm] using this
    rw [hu]
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      Matrix.diagonal_apply]
    exact mul_comm _ _
  have heqU : cfc f A * U = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) := by
    ext i j
    have h1 := congr_fun (hcol j) i
    have h2 : (U * Matrix.diagonal (fun k => (f (d k) : ℂ))) i j = (f (d j) : ℂ) * U i j := by
      simp only [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]; · simp [mul_comm]
      · intro k _ hk; simp [hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h2]; exact h1
  calc cfc f A = cfc f A * U * Uᴴ := by rw [Matrix.mul_assoc, hUUh, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => (f (d i) : ℂ)) * Uᴴ := by rw [heqU]

private lemma trace_conj_diag_mul {α : Type} [Fintype α] [DecidableEq α]
    (U V : Matrix α α ℂ) (f g : α → ℝ) :
    (Matrix.trace ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) *
      (V * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ))).re =
    ∑ i, ∑ j, ‖(Uᴴ * V) i j‖ ^ 2 * (f i * g j) := by
  let W : Matrix α α ℂ := Uᴴ * V
  have htrC : Matrix.trace ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) *
        (V * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ)) =
      ∑ i, ∑ j, ((‖W i j‖ ^ 2 * (f i * g j) : ℝ) : ℂ) := by
    have hcyc : Matrix.trace ((U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) *
          (V * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ)) =
        Matrix.trace (Matrix.diagonal (fun i => (f i : ℂ)) * W *
          Matrix.diagonal (fun j => (g j : ℂ)) * Wᴴ) := by
      have h1 : (U * Matrix.diagonal (fun i => (f i : ℂ)) * Uᴴ) *
            (V * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ) =
          U * (Matrix.diagonal (fun i => (f i : ℂ)) * W * Matrix.diagonal (fun j => (g j : ℂ)) * Vᴴ) := by
        simp only [W, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    trans ∑ j, ((f i : ℂ) * W i j * (g j : ℂ)) * star (W i j)
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single i]; · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro k _ hk; simp [hk]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : W i j * star (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
      calc ((f i : ℂ) * W i j * (g j : ℂ)) * star (W i j)
          = (W i j * star (W i j)) * ((f i : ℂ) * (g j : ℂ)) := by ring
        _ = ((‖W i j‖ ^ 2 : ℝ) : ℂ) * ((f i : ℂ) * (g j : ℂ)) := by rw [hsq]
        _ = ((‖W i j‖ ^ 2 * (f i * g j) : ℝ) : ℂ) := by push_cast; ring
  rw [htrC]
  simp only [Complex.re_sum, Complex.ofReal_re]
  rfl

private lemma entropy_hermitian_eq_shannon {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.IsHermitian) :
    entropy X = shannon hX.eigenvalues := by
  unfold entropy shannon
  rw [hX.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Matrix.star_eq_conjTranspose,
    unitary_conjTranspose_mul hX.eigenvectorUnitary.2, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma entropy_conj_diag {α : Type} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) (d : α → ℝ) :
    entropy (U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) = shannon d := by
  unfold entropy shannon
  rw [cfc_conj_diag U hU d Real.negMulLog, Matrix.trace_mul_cycle,
    unitary_conjTranspose_mul hU, Matrix.one_mul]
  simp [Matrix.trace, Matrix.diag]

private lemma entropy_conj_unitary {α : Type} [Fintype α] [DecidableEq α]
    (U : Ud α) (X : Matrix α α ℂ) :
    entropy ((U : Matrix α α ℂ) * X * (U : Matrix α α ℂ)ᴴ) = entropy X := by
  have hUUh : (U : Matrix α α ℂ) * (U : Matrix α α ℂ)ᴴ = 1 := unitary_mul_conjTranspose U.2
  have hUhU : (U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ) = 1 := unitary_conjTranspose_mul U.2
  let φ : Matrix α α ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => (U : Matrix α α ℂ) * M * (U : Matrix α α ℂ)ᴴ
      invFun := fun M => (U : Matrix α α ℂ)ᴴ * M * (U : Matrix α α ℂ)
      left_inv := fun M => by simp only [← Matrix.mul_assoc, hUhU, Matrix.one_mul]; rw [Matrix.mul_assoc, hUhU, Matrix.mul_one]
      right_inv := fun M => by simp only [← Matrix.mul_assoc, hUUh, Matrix.one_mul]; rw [Matrix.mul_assoc, hUUh, Matrix.mul_one]
      map_mul' := fun A B => by
        calc (U : Matrix α α ℂ) * (A * B) * (U : Matrix α α ℂ)ᴴ
            = (U : Matrix α α ℂ) * A * ((U : Matrix α α ℂ)ᴴ * (U : Matrix α α ℂ)) * B *
                (U : Matrix α α ℂ)ᴴ := by rw [hUhU]; simp [Matrix.mul_assoc]
          _ = _ := by simp [Matrix.mul_assoc]
      map_add' := fun A B => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r M => by simp
      map_star' := fun M => by simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 = _
  rw [hcfc]
  change (Matrix.trace ((U : Matrix α α ℂ) * cfc Real.negMulLog X * (U : Matrix α α ℂ)ᴴ)).re / Real.log 2 = _
  rw [Matrix.trace_mul_cycle, hUhU, Matrix.one_mul]

private lemma entropy_submatrix {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (X : Matrix β β ℂ) :
    entropy (X.submatrix e e) = entropy X := by
  let φ : Matrix β β ℂ ≃⋆ₐ[ℝ] Matrix α α ℂ :=
    { toFun := fun M => M.submatrix e e
      invFun := fun M => M.submatrix e.symm e.symm
      left_inv := fun M => by ext i j; simp
      right_inv := fun M => by ext i j; simp
      map_mul' := fun A B => by
        ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact (Equiv.sum_comp e fun k => A (e i) k * B k (e j)).symm
      map_add' := fun A B => by ext i j; simp
      map_smul' := fun r M => by ext i j; simp
      map_star' := fun M => by ext i j; simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] }
  have hcont : Continuous φ := φ.toStarAlgHom.toLinearMap.continuous_of_finiteDimensional
  have hcfc : cfc Real.negMulLog (φ X) = φ (cfc Real.negMulLog X) := by
    by_cases hX : IsSelfAdjoint X
    · exact (StarAlgHomClass.map_cfc φ Real.negMulLog X
        Real.continuous_negMulLog.continuousOn hcont hX (hX.map φ)).symm
    · have hφX : ¬ IsSelfAdjoint (φ X) := fun h => hX (by simpa using h.map φ.symm)
      rw [cfc_apply_of_not_predicate X hX, cfc_apply_of_not_predicate (φ X) hφX, map_zero]
  unfold entropy
  change (Matrix.trace (cfc Real.negMulLog (φ X))).re / Real.log 2 = _
  rw [hcfc]; congr 2; exact Equiv.sum_comp e (fun k => (cfc Real.negMulLog X) k k)

private lemma entropy_smul_pos {α : Type} [Fintype α] [DecidableEq α]
    {X : Matrix α α ℂ} (hX : X.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    entropy ((c : ℂ) • X) = c * entropy X + (Real.negMulLog c / Real.log 2) * (Matrix.trace X).re := by
  have hH := hX.isHermitian
  have hU : (c : ℂ) • X = (hH.eigenvectorUnitary : Matrix α α ℂ) *
      Matrix.diagonal (fun i => ((c * hH.eigenvalues i : ℝ) : ℂ)) *
      (hH.eigenvectorUnitary : Matrix α α ℂ)ᴴ := by
    conv_lhs => rw [herm_spectral hH]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [hU, entropy_conj_diag _ hH.eigenvectorUnitary.2, entropy_hermitian_eq_shannon hH]
  unfold shannon
  have htr : (Matrix.trace X).re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues]; simp
  rw [htr]
  have hsum : ∑ i, Real.negMulLog (c * hH.eigenvalues i) =
      c * ∑ i, Real.negMulLog (hH.eigenvalues i) + Real.negMulLog c * ∑ i, hH.eigenvalues i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => negMulLog_mul_nonneg hc (hX.eigenvalues_nonneg i)
  rw [hsum]; ring

private lemma entropy_bounds_of_density {α : Type} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : IsDensity ρ) :
    0 ≤ entropy ρ ∧ entropy ρ ≤ Real.logb 2 (Fintype.card α) := by
  have hH := hρ.1.isHermitian
  rw [entropy_hermitian_eq_shannon hH]
  unfold shannon
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∑ i : α, hH.eigenvalues i = 1 := by
    have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at this; simpa [Complex.re_sum] using this.symm
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hρ.1.eigenvalues_nonneg
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hnn i)
      (by rw [← hsum]; exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i))) hlog2.le
  · have hcard_pos : 0 < Fintype.card α := by
      by_contra h
      have : IsEmpty α := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
      simp at hsum
    have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr hcard_pos
    have hjensen := Real.concaveOn_negMulLog.le_map_sum
      (t := Finset.univ) (w := fun _ : α => (Fintype.card α : ℝ)⁻¹) (p := hH.eigenvalues)
      (fun _ _ => inv_nonneg.mpr hN.le) (by simp [hN.ne']) (fun i _ => hnn i)
    simp only [smul_eq_mul, ← Finset.mul_sum, hsum, mul_one] at hjensen
    have hmul : ∑ i : α, Real.negMulLog (hH.eigenvalues i) ≤ Real.log (Fintype.card α) := by
      have h1 := mul_le_mul_of_nonneg_left hjensen hN.le
      rw [← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul] at h1
      have hrhs : (Fintype.card α : ℝ) * Real.negMulLog ((Fintype.card α : ℝ)⁻¹) =
          Real.log (Fintype.card α) := by simp only [Real.negMulLog, Real.log_inv]; field_simp [hN.ne']
      linarith
    rw [Real.logb]; exact div_le_div_of_nonneg_right hmul hlog2.le

private lemma entropy_rankOne_add_scalar {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (v : α → ℂ) (hv : ∑ i, ‖v i‖ ^ 2 = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    entropy ((a : ℂ) • vecMulVec v (star v) + (b : ℂ) • (1 : Matrix α α ℂ)) =
      (Real.negMulLog (a + b) + ((Fintype.card α - 1 : ℕ) : ℝ) * Real.negMulLog b) / Real.log 2 := by
  let P : Matrix α α ℂ := vecMulVec v (star v)
  have hnormC : ∑ k, star (v k) * v k = 1 := by
    have : ∀ k, star (v k) * v k = ((‖v k‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
    simp_rw [this, ← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have hP_tr : Matrix.trace P = 1 := by
    simp only [P, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
    simpa [mul_comm] using hnormC
  have hP2 : P * P = P := by
    ext i j; simp only [P, Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    have h1 : ∑ k, (v i * star (v k)) * (v k * star (v j)) = (∑ k, star (v k) * v k) * (v i * star (v j)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hnormC, one_mul]
  let X : Matrix α α ℂ := (a : ℂ) • P + (b : ℂ) • 1
  have hH : X.IsHermitian := ((Matrix.posSemidef_vecMulVec_self_star v).smul (a := (a : ℂ)) (by exact_mod_cast ha) |>.add
    ((Matrix.PosSemidef.one (n := α) (R := ℂ)).smul (a := (b : ℂ)) (by exact_mod_cast hb))).isHermitian
  change entropy X = _
  rw [entropy_hermitian_eq_shannon hH]; unfold shannon; congr 1
  by_cases ha0 : a = 0
  · have hXb : X = (b : ℂ) • 1 := by simp [X, ha0]
    have heig : ∀ i, hH.eigenvalues i = b := fun i => by
      have hev : X *ᵥ (hH.eigenvectorBasis i).ofLp = (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
        simpa [RCLike.ofReal_eq_complex_ofReal] using hH.mulVec_eigenvectorBasis i
      have h1 : X *ᵥ (hH.eigenvectorBasis i).ofLp = (b : ℂ) • (hH.eigenvectorBasis i).ofLp := by
        conv_lhs => arg 1; rw [hXb]
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun hz => by
        have hn := hH.eigenvectorBasis.orthonormal.1 i
        have : hH.eigenvectorBasis i = 0 := by ext x; exact congr_fun hz x
        rw [this, norm_zero] at hn; exact zero_ne_one hn
      have hsub : ((hH.eigenvalues i : ℂ) - (b : ℂ)) • (hH.eigenvectorBasis i).ofLp = 0 := by
        rw [sub_smul, sub_eq_zero]; exact hev.symm.trans h1
      exact Complex.ofReal_injective (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne))
    simp_rw [heig, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ha0, zero_add]
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring
  · have hpoly : (X - (b : ℂ) • 1) * (X - ((a + b : ℝ) : ℂ) • 1) = 0 := by
      have h1 : X - (b : ℂ) • 1 = (a : ℂ) • P := by simp [X]
      have h2 : X - ((a + b : ℝ) : ℂ) • 1 = (a : ℂ) • (P - 1) := by
        simp only [X, Complex.ofReal_add, add_smul, smul_sub]; abel
      rw [h1, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, hP2, sub_self, smul_zero, smul_zero]
    have hdich : ∀ i, hH.eigenvalues i = b ∨ hH.eigenvalues i = a + b := fun i => by
      have hev : X *ᵥ (hH.eigenvectorBasis i).ofLp = (hH.eigenvalues i : ℂ) • (hH.eigenvectorBasis i).ofLp := by
        simpa [RCLike.ofReal_eq_complex_ofReal] using hH.mulVec_eigenvectorBasis i
      have h0 : ((X - (b : ℂ) • 1) * (X - ((a + b : ℝ) : ℂ) • 1)) *ᵥ (hH.eigenvectorBasis i).ofLp = 0 := by
        rw [hpoly, Matrix.zero_mulVec]
      have hstep : ∀ c : ℂ, (X - c • 1) *ᵥ (hH.eigenvectorBasis i).ofLp =
          ((hH.eigenvalues i : ℂ) - c) • (hH.eigenvectorBasis i).ofLp := fun c => by
        rw [Matrix.sub_mulVec, hev, Matrix.smul_mulVec, Matrix.one_mulVec, sub_smul]
      rw [← Matrix.mulVec_mulVec, hstep, Matrix.mulVec_smul, hstep, smul_smul] at h0
      have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := fun hz => by
        have hn := hH.eigenvectorBasis.orthonormal.1 i
        have : hH.eigenvectorBasis i = 0 := by ext x; exact congr_fun hz x
        rw [this, norm_zero] at hn; exact zero_ne_one hn
      rcases mul_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hne) with h1 | h2
      · right; exact Complex.ofReal_injective (sub_eq_zero.mp h1)
      · left; exact Complex.ofReal_injective (sub_eq_zero.mp h2)
    let S := Finset.univ.filter fun i => hH.eigenvalues i = a + b
    have hcomp_card : (Finset.univ.filter fun i => ¬ hH.eigenvalues i = a + b).card = Fintype.card α - S.card := by
      have h1 : S.card + (Finset.univ.filter fun i => ¬ hH.eigenvalues i = a + b).card = Fintype.card α := by
        simpa [S, Finset.card_univ] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun i => hH.eigenvalues i = a + b)
      omega
    have hsum_eig : ∑ i, hH.eigenvalues i = a + (Fintype.card α : ℝ) * b := by
      have htr : Matrix.trace X = (a : ℂ) + (Fintype.card α : ℂ) * (b : ℂ) := by
        simp [X, Matrix.trace_add, Matrix.trace_smul, hP_tr, Matrix.trace_one, mul_comm]
      simpa [Complex.re_sum] using congr_arg Complex.re (hH.trace_eq_sum_eigenvalues.symm.trans htr)
    have hsplit : ∑ i, hH.eigenvalues i = (S.card : ℝ) * (a + b) + ((Fintype.card α - S.card : ℕ) : ℝ) * b := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hH.eigenvalues i = a + b)]
      congr 1
      · calc ∑ i ∈ S, hH.eigenvalues i = ∑ _i ∈ S, (a + b) := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
          _ = (S.card : ℝ) * (a + b) := by simp [mul_add]
      · calc ∑ i ∈ Finset.univ.filter (fun i => ¬ hH.eigenvalues i = a + b), hH.eigenvalues i
            = ∑ _i ∈ Finset.univ.filter (fun i => ¬ hH.eigenvalues i = a + b), b :=
              Finset.sum_congr rfl fun i hi => (hdich i).resolve_right (Finset.mem_filter.mp hi).2
          _ = _ := by simp [hcomp_card]
    have hScard : S.card = 1 := by
      rw [hsum_eig, Nat.cast_sub (by simpa using Finset.card_le_univ S)] at hsplit
      have hmul : ((S.card : ℝ) - 1) * a = 0 := by linarith
      exact_mod_cast (by linarith [(mul_eq_zero.mp hmul).resolve_right ha0] : (S.card : ℝ) = 1)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => hH.eigenvalues i = a + b)]
    congr 1
    · calc ∑ i ∈ S, Real.negMulLog (hH.eigenvalues i) = ∑ _i ∈ S, Real.negMulLog (a + b) :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        _ = Real.negMulLog (a + b) := by simp [hScard]
    · calc ∑ i ∈ Finset.univ.filter (fun i => ¬ hH.eigenvalues i = a + b), Real.negMulLog (hH.eigenvalues i)
          = ∑ _i ∈ Finset.univ.filter (fun i => ¬ hH.eigenvalues i = a + b), Real.negMulLog b :=
            Finset.sum_congr rfl fun i hi => by rw [(hdich i).resolve_right (Finset.mem_filter.mp hi).2]
        _ = _ := by simp [hcomp_card, hScard]

/-! ## Section 2: Structure of `depol q d` -/

private lemma depol_out_eq (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {d : ℕ}
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    channelOf (krausIso (depolKraus q d)) ρ =
      ((1 - q : ℝ) : ℂ) • ρ + (((q / d : ℝ) : ℂ) * Matrix.trace ρ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  have h1q : (((Real.sqrt (1 - q) : ℝ) : ℂ)) * star (((Real.sqrt (1 - q) : ℝ) : ℂ)) = ((1 - q : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (by linarith)
  have hqd : (((Real.sqrt (q / d) : ℝ) : ℂ)) * star (((Real.sqrt (q / d) : ℝ) : ℂ)) = ((q / d : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (div_nonneg hq0 (Nat.cast_nonneg d))
  ext x y
  simp only [channelOf, ptrace2, Matrix.mul_apply, Matrix.conjTranspose_apply, krausIso,
    Fintype.sum_option, depolKraus, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  congr 1
  · rw [Finset.sum_eq_single y]
    · rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, mul_one]
        calc _ = (((Real.sqrt (1 - q) : ℝ) : ℂ) * star ((Real.sqrt (1 - q) : ℝ) : ℂ)) * ρ x y := by ring
          _ = _ := by rw [h1q]
      · intro k _ hk; simp [Ne.symm hk]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro j _ hj; simp [Ne.symm hj]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy
        simp only [↓reduceIte, mul_one, Matrix.trace, Matrix.diag, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single r]
          · simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]
            calc _ = (((Real.sqrt (q / d) : ℝ) : ℂ) * star ((Real.sqrt (q / d) : ℝ) : ℂ)) * ρ r r := by ring
              _ = _ := by rw [hqd]
          · intro k _ hk; simp [Ne.symm hk]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · intro j _ hj; simp [Matrix.single_apply, Ne.symm hj]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · simp only [hxy, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => by simp [Matrix.single_apply, hxy]
    · intro i _ hi
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_eq_zero fun k _ => by simp [hi], zero_mul]
    · intro hx; exact absurd (Finset.mem_univ x) hx

private lemma isIsometry_depolKraus (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {d : ℕ} (hd : 1 ≤ d) :
    IsIsometry (krausIso (depolKraus q d)) := by
  have h1q : star (((Real.sqrt (1 - q) : ℝ) : ℂ)) * (((Real.sqrt (1 - q) : ℝ) : ℂ)) = ((1 - q : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (by linarith)
  have hqd : star (((Real.sqrt (q / d) : ℝ) : ℂ)) * (((Real.sqrt (q / d) : ℝ) : ℂ)) = ((q / d : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (div_nonneg hq0 (Nat.cast_nonneg d))
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, krausIso, Matrix.one_apply,
    Fintype.sum_prod_type, Fintype.sum_option, depolKraus, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  have hnone : ∑ b : Fin d, star (((Real.sqrt (1 - q) : ℝ) : ℂ) * (if b = x then 1 else 0)) *
      (((Real.sqrt (1 - q) : ℝ) : ℂ) * (if b = y then 1 else 0)) =
      if x = y then ((1 - q : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; simp only [↓reduceIte, mul_one]; exact h1q
      · simp [hxy]
    · intro b _ hb; simp [hb]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hsome : ∑ b : Fin d, ∑ i : Fin d, ∑ r : Fin d,
      star (((Real.sqrt (q / d) : ℝ) : ℂ) * Matrix.single i r (1 : ℂ) b x) *
        (((Real.sqrt (q / d) : ℝ) : ℂ) * Matrix.single i r (1 : ℂ) b y) =
      if x = y then (q : ℂ) else 0 := by
    have hinner : ∀ b : Fin d, ∑ i : Fin d, ∑ r : Fin d,
        star (((Real.sqrt (q / d) : ℝ) : ℂ) * Matrix.single i r (1 : ℂ) b x) *
          (((Real.sqrt (q / d) : ℝ) : ℂ) * Matrix.single i r (1 : ℂ) b y) =
        if x = y then ((q / d : ℝ) : ℂ) else 0 := fun b => by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y
          · subst hxy; simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one]; exact hqd
          · simp [hxy]
        · intro r _ hr; simp [Matrix.single_apply, hr]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro i _ hi; exact Finset.sum_eq_zero fun r _ => by simp [hi]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    simp_rw [hinner]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Complex.ofReal_div, Complex.ofReal_natCast]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd0]
    · simp [hxy]
  rw [hnone, hsome]; by_cases hxy : x = y <;> simp [hxy]

private lemma isDensity_channelOf {a b e : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (hV : IsIsometry V) {ρ : Matrix a a ℂ} (hρ : IsDensity ρ) :
    IsDensity (channelOf V ρ) := by
  constructor
  · let M : e → Matrix b a ℂ := fun ε b1 x => V (b1, ε) x
    have hsum : channelOf V ρ = ∑ ε : e, M ε * ρ * (M ε)ᴴ := by
      ext b1 b2; simp only [channelOf, ptrace2, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]; rfl
    rw [hsum]; exact posSemidef_sum _ _ fun ε _ => hρ.1.mul_mul_conjTranspose_same _
  · have h1 : Matrix.trace (channelOf V ρ) = Matrix.trace (V * ρ * Vᴴ) := by
      simp [channelOf, ptrace2, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
    rw [h1, Matrix.trace_mul_cycle, hV, Matrix.one_mul, hρ.2]

private lemma isDensity_ensemble_avg {a : Type} [Fintype a] [DecidableEq a] {n : ℕ}
    {p : Fin n → ℝ} {ρ : Fin n → Matrix a a ℂ} (he : IsEnsemble p ρ) :
    IsDensity (∑ i, (p i : ℂ) • ρ i) := by
  refine ⟨posSemidef_sum _ _ fun i _ => (he.2.2 i).1.smul (a := (p i : ℂ)) (by exact_mod_cast he.1 i), ?_⟩
  rw [Matrix.trace_sum]; simp_rw [Matrix.trace_smul, (he.2.2 _).2, smul_eq_mul, mul_one]; exact_mod_cast he.2.1

private lemma isIsometry_isoPi {k : ℕ} {a b e : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    {V : Fin k → Matrix (b × e) a ℂ} (hV : ∀ i, IsIsometry (V i)) :
    IsIsometry (isoPi V) := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, isoPi, Matrix.one_apply, Fintype.sum_prod_type]
  have hprod : ∑ p : Fin k → b, ∑ q : Fin k → e,
      star (∏ i, V i (p i, q i) (x i)) * (∏ i, V i (p i, q i) (y i)) =
      ∏ i : Fin k, ∑ p : b, ∑ q : e, star (V i (p, q) (x i)) * V i (p, q) (y i) := by
    simp_rw [star_prod, ← Finset.prod_mul_distrib]
    rw [← Fintype.sum_prod_type']
    let e_pi : ((Fin k → b) × (Fin k → e)) ≃ (Fin k → b × e) :=
      ⟨fun pq i => (pq.1 i, pq.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
       fun ⟨_, _⟩ => rfl, fun _ => rfl⟩
    rw [← Equiv.sum_comp e_pi.symm]
    simp only [e_pi, Equiv.coe_fn_symm_mk]
    rw [(Fintype.prod_sum fun i (p : b × e) => star (V i p (x i)) * V i p (y i)).symm]
    exact Finset.prod_congr rfl fun i _ => Fintype.sum_prod_type _
  rw [hprod]
  have hi : ∀ i : Fin k, ∑ p : b, ∑ q : e, star (V i (p, q) (x i)) * V i (p, q) (y i) =
      if x i = y i then 1 else 0 := fun i => by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type]
      using congr_fun (congr_fun (hV i) (x i)) (y i)
  simp_rw [hi]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i, x i ≠ y i := by by_contra h; push Not at h; exact hxy (funext h)
    obtain ⟨i0, hi0⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [hi0])

/-! ## Section 3: Klein's inequality and concavity of von Neumann entropy -/

private lemma kleins_ineq {α : Type} [Fintype α] [DecidableEq α]
    {ρ σ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosDef) :
    (Matrix.trace (ρ * cfc Real.log σ)).re + (Matrix.trace ρ).re - (Matrix.trace σ).re ≤
      ∑ i, hρ.isHermitian.eigenvalues i * Real.log (hρ.isHermitian.eigenvalues i) := by
  have hHρ := hρ.isHermitian; have hHσ := hσ.isHermitian
  let U : Matrix α α ℂ := hHρ.eigenvectorUnitary
  let V : Matrix α α ℂ := hHσ.eigenvectorUnitary
  let W : Matrix α α ℂ := Uᴴ * V
  have hW_mem : W ∈ Matrix.unitaryGroup α ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hVVh : V * Vᴴ = 1 := unitary_mul_conjTranspose hHσ.eigenvectorUnitary.2
    have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hHρ.eigenvectorUnitary.2
    simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * U := by rw [hVVh, Matrix.mul_one]
      _ = 1 := hUhU
  have hW_row : ∀ i, ∑ j, ‖W i j‖ ^ 2 = 1 := fun i => by
    have := congr_fun (congr_fun (unitary_mul_conjTranspose hW_mem) i) i
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at this
    have h1 : ∀ j, W i j * star (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
    simp_rw [h1, ← Complex.ofReal_sum] at this; exact Complex.ofReal_injective this
  have hW_col : ∀ j, ∑ i, ‖W i j‖ ^ 2 = 1 := fun j => by
    have := congr_fun (congr_fun (unitary_conjTranspose_mul hW_mem) j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at this
    have h1 : ∀ i, star (W i j) * W i j = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
    simp_rw [h1, ← Complex.ofReal_sum] at this; exact Complex.ofReal_injective this
  have htr_prod : (Matrix.trace (ρ * cfc Real.log σ)).re =
      ∑ i, ∑ j, ‖W i j‖ ^ 2 * (hHρ.eigenvalues i * Real.log (hHσ.eigenvalues j)) := by
    have hlogσ : cfc Real.log σ = V * Matrix.diagonal (fun j => (Real.log (hHσ.eigenvalues j) : ℂ)) * Vᴴ := by
      conv_lhs => rw [herm_spectral hHσ]
      exact cfc_conj_diag V hHσ.eigenvectorUnitary.2 hHσ.eigenvalues Real.log
    conv_lhs => rw [herm_spectral hHρ, hlogσ]
    exact trace_conj_diag_mul U V hHρ.eigenvalues (Real.log ∘ hHσ.eigenvalues)
  have htrρ : (Matrix.trace ρ).re = ∑ i, hHρ.eigenvalues i := by rw [hHρ.trace_eq_sum_eigenvalues]; simp
  have htrσ : (Matrix.trace σ).re = ∑ j, hHσ.eigenvalues j := by rw [hHσ.trace_eq_sum_eigenvalues]; simp
  rw [htr_prod, htrρ, htrσ]
  have hdiff : ∑ i, hHρ.eigenvalues i * Real.log (hHρ.eigenvalues i) -
      (∑ i, ∑ j, ‖W i j‖ ^ 2 * (hHρ.eigenvalues i * Real.log (hHσ.eigenvalues j)) +
        ∑ i, hHρ.eigenvalues i - ∑ j, hHσ.eigenvalues j) =
      ∑ i, ∑ j, ‖W i j‖ ^ 2 * (hHρ.eigenvalues i * Real.log (hHρ.eigenvalues i) -
        hHρ.eigenvalues i * Real.log (hHσ.eigenvalues j) - hHρ.eigenvalues i + hHσ.eigenvalues j) := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA : ∑ i, ∑ j, ‖W i j‖ ^ 2 * (hHρ.eigenvalues i * Real.log (hHρ.eigenvalues i)) =
        ∑ i, hHρ.eigenvalues i * Real.log (hHρ.eigenvalues i) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hW_row i, one_mul]
    have hB : ∑ i, ∑ j, ‖W i j‖ ^ 2 * hHρ.eigenvalues i = ∑ i, hHρ.eigenvalues i :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hW_row i, one_mul]
    have hC : ∑ i, ∑ j, ‖W i j‖ ^ 2 * hHσ.eigenvalues j = ∑ j, hHσ.eigenvalues j := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hW_col j, one_mul]
    rw [hA, hB, hC]; ring
  have hnn : 0 ≤ ∑ i, ∑ j, ‖W i j‖ ^ 2 * (hHρ.eigenvalues i * Real.log (hHρ.eigenvalues i) -
      hHρ.eigenvalues i * Real.log (hHσ.eigenvalues j) - hHρ.eigenvalues i + hHσ.eigenvalues j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) ?_
    have hμ : 0 < hHσ.eigenvalues j := hσ.eigenvalues_pos j
    by_cases hl0 : hHρ.eigenvalues i = 0
    · rw [hl0]; simp [hμ.le]
    · have hlp : 0 < hHρ.eigenvalues i := lt_of_le_of_ne (hρ.eigenvalues_nonneg i) (Ne.symm hl0)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hμ hlp)
      rw [Real.log_div hμ.ne' hlp.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hlp.le
      have hsimp : hHρ.eigenvalues i * (hHσ.eigenvalues j / hHρ.eigenvalues i - 1) =
          hHσ.eigenvalues j - hHρ.eigenvalues i := by field_simp [hlp.ne']
      linarith
  linarith

private lemma entropy_concave {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (c : ι → ℝ) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1)
    (σ : ι → Matrix α α ℂ) (hσ : ∀ i, (σ i).PosSemidef) :
    ∑ i, c i * entropy (σ i) ≤ entropy (∑ i, (c i : ℂ) • σ i) := by
  let ρbar : Matrix α α ℂ := ∑ i, (c i : ℂ) • σ i
  have hρbar : ρbar.PosSemidef := posSemidef_sum _ _ fun i _ =>
    (hσ i).smul (a := (c i : ℂ)) (by exact_mod_cast hc0 i)
  have hHbar := hρbar.isHermitian
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : ∀ ε : ℝ, 0 < ε →
      ∑ j, hHbar.eigenvalues j * Real.log (hHbar.eigenvalues j + ε) - ε * (Fintype.card α : ℝ) ≤
      ∑ i, c i * ∑ j, (hσ i).isHermitian.eigenvalues j * Real.log ((hσ i).isHermitian.eigenvalues j) := by
    intro ε hε
    let τ : Matrix α α ℂ := ρbar + (ε : ℂ) • 1
    have hτ : τ.PosDef := posSemidef_add_posDef hρbar ((Matrix.PosDef.one (n := α) (R := ℂ)).smul (by exact_mod_cast hε))
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (kleins_ineq (hσ i) hτ) (hc0 i)
    have hLHS : ∑ i, c i * ((Matrix.trace (σ i * cfc Real.log τ)).re + (Matrix.trace (σ i)).re - (Matrix.trace τ).re) =
        (Matrix.trace (ρbar * cfc Real.log τ)).re + (Matrix.trace ρbar).re - (Matrix.trace τ).re := by
      have h1 : ∑ i, c i * (Matrix.trace (σ i * cfc Real.log τ)).re = (Matrix.trace (ρbar * cfc Real.log τ)).re := by
        simp [ρbar, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum]
      have h2 : ∑ i, c i * (Matrix.trace (σ i)).re = (Matrix.trace ρbar).re := by
        simp [ρbar, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum]
      have h3 : ∑ i, c i * (Matrix.trace τ).re = (Matrix.trace τ).re := by rw [← Finset.sum_mul, hc1, one_mul]
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]
    rw [hLHS] at hsum
    have htr_diff : (Matrix.trace ρbar).re - (Matrix.trace τ).re = -(ε * (Fintype.card α : ℝ)) := by
      simp [τ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
    let U : Matrix α α ℂ := hHbar.eigenvectorUnitary
    have hUhU : Uᴴ * U = 1 := unitary_conjTranspose_mul hHbar.eigenvectorUnitary.2
    have hUUh : U * Uᴴ = 1 := unitary_mul_conjTranspose hHbar.eigenvectorUnitary.2
    have hτ_spec : τ = U * Matrix.diagonal (fun j => ((hHbar.eigenvalues j + ε : ℝ) : ℂ)) * Uᴴ := by
      simp only [τ]; conv_lhs => rw [herm_spectral hHbar]
      have h1 : (ε : ℂ) • (1 : Matrix α α ℂ) = U * Matrix.diagonal (fun _ : α => (ε : ℂ)) * Uᴴ := by
        have hd : Matrix.diagonal (fun _ : α => (ε : ℂ)) = (ε : ℂ) • 1 := by
          ext i j; by_cases h : i = j <;> simp [h]
        rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUh]
      rw [h1, ← Matrix.add_mul, ← Matrix.mul_add]; congr 2; ext i j; by_cases h : i = j <;> simp [h]
    have htr_log : (Matrix.trace (ρbar * cfc Real.log τ)).re =
        ∑ j, hHbar.eigenvalues j * Real.log (hHbar.eigenvalues j + ε) := by
      conv_lhs => rw [herm_spectral hHbar, hτ_spec, cfc_conj_diag U hHbar.eigenvectorUnitary.2]
      have hmul : (U * Matrix.diagonal (fun j => (hHbar.eigenvalues j : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun j => (Real.log (hHbar.eigenvalues j + ε) : ℂ)) * Uᴴ) =
          U * (Matrix.diagonal (fun j => (hHbar.eigenvalues j : ℂ)) *
            Matrix.diagonal (fun j => (Real.log (hHbar.eigenvalues j + ε) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul]
      rw [hmul, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
      simp [Matrix.trace, Matrix.diag, Complex.re_sum]
    linarith
  have htend : Tendsto (fun ε : ℝ => ∑ j, hHbar.eigenvalues j * Real.log (hHbar.eigenvalues j + ε) -
        ε * (Fintype.card α : ℝ)) (𝓝[>] 0)
      (𝓝 (∑ j, hHbar.eigenvalues j * Real.log (hHbar.eigenvalues j) - 0 * (Fintype.card α : ℝ))) := by
    refine Tendsto.sub (tendsto_finsetSum _ fun j _ => ?_)
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.mul continuous_const).continuousAt)
    by_cases hj : hHbar.eigenvalues j = 0
    · simp [hj]
    · have hjp : 0 < hHbar.eigenvalues j := lt_of_le_of_ne (hρbar.eigenvalues_nonneg j) (Ne.symm hj)
      have hne0 : hHbar.eigenvalues j + (0 : ℝ) ≠ 0 := by simpa using hjp.ne'
      have hcont : ContinuousAt (fun ε : ℝ => hHbar.eigenvalues j * Real.log (hHbar.eigenvalues j + ε)) 0 :=
        continuousAt_const.mul ((Real.continuousAt_log hne0).comp (continuousAt_const.add continuousAt_id))
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont
  have hle : ∑ j, hHbar.eigenvalues j * Real.log (hHbar.eigenvalues j) ≤
      ∑ i, c i * ∑ j, (hσ i).isHermitian.eigenvalues j * Real.log ((hσ i).isHermitian.eigenvalues j) := by
    simpa using le_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => hnat ε hε)
  have hent_eq : ∀ {X : Matrix α α ℂ} (hX : X.IsHermitian),
      entropy X = -(∑ j, hX.eigenvalues j * Real.log (hX.eigenvalues j)) / Real.log 2 := fun hX => by
    rw [entropy_hermitian_eq_shannon hX]; unfold shannon Real.negMulLog; simp [Finset.sum_neg_distrib]
  rw [hent_eq hHbar]; simp_rw [fun i => hent_eq (hσ i).isHermitian]
  have hrew : ∑ i, c i * (-(∑ j, (hσ i).isHermitian.eigenvalues j * Real.log ((hσ i).isHermitian.eigenvalues j)) / Real.log 2) =
      -(∑ i, c i * ∑ j, (hσ i).isHermitian.eigenvalues j * Real.log ((hσ i).isHermitian.eigenvalues j)) / Real.log 2 := by
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hrew]; exact div_le_div_of_nonneg_right (neg_le_neg hle) hlog2.le

/-! ## Section 4: King (2003) phase-damping bound and tensor-product minimum output entropy -/

private noncomputable def kingH1 (q : ℝ) (d : ℕ) : ℝ :=
  (Real.negMulLog (1 - q + q / d) + ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / d)) / Real.log 2

private lemma sum_roots_unity_int {M : ℕ} (hM : 0 < M) (z : ℤ) :
    ∑ a : Fin M, Complex.exp (2 * Real.pi * Complex.I * (a : ℕ) * (z : ℂ) / (M : ℂ)) =
      if (M : ℤ) ∣ z then (M : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (M : ℂ))
  have hterm : ∀ a : Fin M, Complex.exp (2 * Real.pi * Complex.I * (a : ℕ) * (z : ℂ) / (M : ℂ)) = ζ ^ (a : ℕ) := fun a => by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  by_cases hdvd : (M : ℤ) ∣ z
  · obtain ⟨m, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      simp only [ζ, Int.cast_mul, Int.cast_natCast]
      rw [show 2 * Real.pi * Complex.I * ((M : ℂ) * (m : ℂ)) / (M : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hM0]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hζ]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := fun h1 => by
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (2 * Real.pi * Complex.I) * (z : ℂ) = (2 * Real.pi * Complex.I) * ((m : ℂ) * (M : ℂ)) := by
        have := congr_arg (· * (M : ℂ)) hm; rw [div_mul_cancel₀ _ hM0] at this; linear_combination this
      have hzZ : z = m * (M : ℤ) := by exact_mod_cast mul_left_cancel₀ hpi hmul
      exact hdvd ⟨m, by linarith⟩
    rw [geom_sum_eq hζ_ne]
    have hζM : ζ ^ M = 1 := by
      rw [← Complex.exp_nat_mul, show (M : ℂ) * (2 * Real.pi * Complex.I * (z : ℂ) / (M : ℂ)) =
        (z : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hM0]]
      exact Complex.exp_int_mul_two_pi_mul_I z
    rw [hζM, sub_self, zero_div]

/-! ### King's convex decomposition of `𝒟_q` and tensor-product minimum output entropy -/

private noncomputable def kingG (d : ℕ) (k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun x => Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (x : ℕ) / (d : ℂ))

private noncomputable def kingU (d : ℕ) (a : Fin (2 * d ^ 2)) : Matrix (Fin d) (Fin d) ℂ :=
  fun x k => ((Real.sqrt d : ℝ) : ℂ)⁻¹ *
    Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ))

private lemma kingG_unitary {d : ℕ} (k : Fin d) : kingG d k ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y; by_cases h : x = y
  · subst h; simp only [kingG, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have harg : 2 * ↑Real.pi * Complex.I * ↑↑k * ↑↑x / ↑d +
          (starRingEnd ℂ) (2 * ↑Real.pi * Complex.I * ↑↑k * ↑↑x / ↑d) = 0 := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [harg, Complex.exp_zero]
    · intro l _ hl; simp [Ne.symm hl]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · simp [kingG, Matrix.mul_apply, Matrix.diagonal_apply, h]

private lemma kingU_unitary {d : ℕ} (hd : 1 ≤ d) (a : Fin (2 * d ^ 2)) :
    kingU d a ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hd_pos : 0 < d := by omega
  have hsq : (((Real.sqrt d : ℝ) : ℂ)⁻¹) * star (((Real.sqrt d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    have : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg d)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]; rw [← mul_inv, this]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kingU, Matrix.one_apply]
  have hterm : ∀ k : Fin d,
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
      star (((Real.sqrt d : ℝ) : ℂ)⁻¹ *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (y : ℕ) : ℕ) / (d : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((y : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ))) =
      ((d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((y : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)))) *
      Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℂ) / (d : ℂ)) := fun k => by
    simp only [star_mul]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (y : ℕ) : ℕ) / (d : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (((x : ℤ) - (y : ℤ) : ℤ) : ℂ) / (d : ℂ)) := by
      rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]; congr 1
      simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
        Nat.cast_mul, Int.cast_sub, Int.cast_natCast]; ring
    calc _ = (((Real.sqrt d : ℝ) : ℂ)⁻¹ * star ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
              (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
                star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((y : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)))) *
              (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ)) *
                star (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (y : ℕ) : ℕ) / (d : ℂ)))) := by ring
      _ = _ := by rw [hsq, hexp]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_roots_unity_int hd_pos]
  by_cases hxy : x = y
  · subst hxy; simp only [sub_self, dvd_zero, ↓reduceIte]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hphase : Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ))) = 1 := by
      rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have harg : 2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ) +
          (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) = 0 := by
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [harg, Complex.exp_zero]
    calc ((d : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
            star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)))) * (d : ℂ)
        = ((d : ℂ)⁻¹ * (d : ℂ)) * (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
            star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)))) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hd0, hphase, mul_one]
  · have hndvd : ¬ ((d : ℤ) ∣ ((x : ℤ) - (y : ℤ))) := by
      rintro ⟨m, hm⟩
      have hlt : |(x : ℤ) - (y : ℤ)| < (d : ℤ) := by rw [abs_lt]; omega
      have hm0 : m = 0 := by
        by_contra hm0
        have hge : (d : ℤ) ≤ |(d : ℤ) * m| := by
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < d)]
          have : 1 ≤ |m| := Int.one_le_abs hm0; nlinarith
        rw [← hm] at hge; omega
      rw [hm0, mul_zero] at hm; exact hxy (Fin.ext (by omega))
    simp [hxy, hndvd]

private lemma kingU_norm_sq {d : ℕ} (_hd : 1 ≤ d) (a : Fin (2 * d ^ 2)) (x k : Fin d) :
    star (kingU d a x k) * kingU d a x k = (d : ℂ)⁻¹ := by
  have hsq : (((Real.sqrt d : ℝ) : ℂ)⁻¹) * star (((Real.sqrt d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    have : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg d)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]; rw [← mul_inv, this]
  have hph : ∀ (r : ℝ), star (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ)) = 1 := fun r => by
    rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    have harg : (starRingEnd ℂ) (2 * Real.pi * Complex.I * (r : ℂ)) + 2 * Real.pi * Complex.I * (r : ℂ) = 0 := by
      simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [harg, Complex.exp_zero]
  simp only [kingU, star_mul]
  have h1 := hph (((k : ℕ) * (x : ℕ) : ℕ) / (d : ℝ))
  have h2 := hph (((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℝ))
  push_cast at h1 h2
  have h1' : star (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ)) = 1 := by
    simpa [mul_div_assoc] using h1
  have h2' : star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ))) *
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) = 1 := by
    simpa [mul_div_assoc] using h2
  calc _ = ((((Real.sqrt d : ℝ) : ℂ)⁻¹) * star (((Real.sqrt d : ℝ) : ℂ)⁻¹)) *
            (star (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ))) *
            (star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ))) := by ring
    _ = (d : ℂ)⁻¹ := by rw [hsq, h1', h2', mul_one, mul_one]

private lemma king_dioph {d : ℕ} (hd : 2 ≤ d) (x y u v : Fin d) :
    ((d : ℤ) ∣ ((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ)) ∧
      ((2 * d ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2)) ↔
    (x = y ∧ u = v) ∨ (x = u ∧ y = v) := by
  have h2d2_pos : 0 < 2 * d ^ 2 := by positivity
  constructor
  · rintro ⟨⟨m1, hm1⟩, ⟨m2, hm2⟩⟩
    have hsq_zero : (x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2 = 0 := by
      have hlt : |(x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2| < ((2 * d ^ 2 : ℕ) : ℤ) := by
        rw [abs_lt]; push_cast
        have hx1 : (x : ℤ) ^ 2 < (d : ℤ) ^ 2 := by nlinarith [show (0 : ℤ) ≤ x from Nat.cast_nonneg _, show (x : ℤ) < d from Nat.cast_lt.mpr x.2]
        have hv1 : (v : ℤ) ^ 2 < (d : ℤ) ^ 2 := by nlinarith [show (0 : ℤ) ≤ v from Nat.cast_nonneg _, show (v : ℤ) < d from Nat.cast_lt.mpr v.2]
        have hy1 : (y : ℤ) ^ 2 < (d : ℤ) ^ 2 := by nlinarith [show (0 : ℤ) ≤ y from Nat.cast_nonneg _, show (y : ℤ) < d from Nat.cast_lt.mpr y.2]
        have hu1 : (u : ℤ) ^ 2 < (d : ℤ) ^ 2 := by nlinarith [show (0 : ℤ) ≤ u from Nat.cast_nonneg _, show (u : ℤ) < d from Nat.cast_lt.mpr u.2]
        constructor <;> nlinarith [sq_nonneg (x : ℤ), sq_nonneg (v : ℤ), sq_nonneg (y : ℤ), sq_nonneg (u : ℤ)]
      have hm2_0 : m2 = 0 := by
        by_contra hm2_0
        have hge : ((2 * d ^ 2 : ℕ) : ℤ) ≤ |((2 * d ^ 2 : ℕ) : ℤ) * m2| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast h2d2_pos)]
          have : 1 ≤ |m2| := Int.one_le_abs hm2_0; nlinarith
        rw [← hm2] at hge; linarith
      rw [hm2, hm2_0, mul_zero]
    have hlin_zero : (x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ) = 0 := by
      have hbd : |(x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ)| < 2 * (d : ℤ) := by rw [abs_lt]; omega
      have hm1_abs : |m1| ≤ 1 := by
        by_contra hgt; push Not at hgt
        have hge : 2 * (d : ℤ) ≤ |(d : ℤ) * m1| := by
          rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < d)]; nlinarith
        rw [← hm1] at hge; linarith
      have hm1_cases : m1 = -1 ∨ m1 = 0 ∨ m1 = 1 := by have := abs_le.mp hm1_abs; omega
      rcases hm1_cases with rfl | rfl | rfl
      · exfalso
        have h1 : (y : ℤ) + (u : ℤ) = (x : ℤ) + (v : ℤ) + (d : ℤ) := by linarith
        have hxv : ((x : ℤ) - (v : ℤ)) ^ 2 < (d : ℤ) ^ 2 := by
          nlinarith [show (x : ℤ) - (v : ℤ) < d by omega, show -(d : ℤ) < (x : ℤ) - (v : ℤ) by omega]
        have hid : ((x : ℤ) - (v : ℤ)) ^ 2 - ((y : ℤ) - (u : ℤ)) ^ 2 =
            ((y : ℤ) + (u : ℤ)) ^ 2 - ((x : ℤ) + (v : ℤ)) ^ 2 := by linarith [hsq_zero]
        nlinarith [sq_nonneg ((y : ℤ) - (u : ℤ)), show (0 : ℤ) ≤ (x : ℤ) + (v : ℤ) by omega,
          show (0 : ℤ) < d by omega]
      · linarith
      · exfalso
        have h1 : (x : ℤ) + (v : ℤ) = (y : ℤ) + (u : ℤ) + (d : ℤ) := by linarith
        have hyu : ((y : ℤ) - (u : ℤ)) ^ 2 < (d : ℤ) ^ 2 := by
          nlinarith [show (y : ℤ) - (u : ℤ) < d by omega, show -(d : ℤ) < (y : ℤ) - (u : ℤ) by omega]
        have hid : ((y : ℤ) - (u : ℤ)) ^ 2 - ((x : ℤ) - (v : ℤ)) ^ 2 =
            ((x : ℤ) + (v : ℤ)) ^ 2 - ((y : ℤ) + (u : ℤ)) ^ 2 := by linarith [hsq_zero]
        nlinarith [sq_nonneg ((x : ℤ) - (v : ℤ)), show (0 : ℤ) ≤ (y : ℤ) + (u : ℤ) by omega,
          show (0 : ℤ) < d by omega]
    have hfac : ((x : ℤ) - (u : ℤ)) * ((x : ℤ) + (u : ℤ) - (y : ℤ) - (v : ℤ)) = 0 := by
      linear_combination hsq_zero - ((y : ℤ) + (v : ℤ)) * hlin_zero
    rcases mul_eq_zero.mp hfac with h1 | h2
    · right; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    · left; exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩

/-- King's Lemma 6: average of uniform dephasing channels equals `((Tr ρ) • 1 + ρ - diag ρ) / d`. -/
private lemma king_dephase_avg {d : ℕ} (hd : 2 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ) (x y : Fin d) :
    ((2 * d ^ 2 : ℕ) : ℂ)⁻¹ * ∑ a : Fin (2 * d ^ 2), ∑ k : Fin d,
      kingU d a x k * ((kingU d a)ᴴ * ρ * kingU d a) k k * star (kingU d a y k) =
    (d : ℂ)⁻¹ * (if x = y then Matrix.trace ρ else ρ x y) := by
  have hd_pos : 0 < d := by omega
  have h2d2_pos : 0 < 2 * d ^ 2 := by positivity
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2d2_ne : ((2 * d ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h2d2_pos.ne'
  have hsq : (((Real.sqrt d : ℝ) : ℂ)⁻¹) * star (((Real.sqrt d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    have : (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg d)
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal]; rw [← mul_inv, this]
  have hterm : ∀ (a : Fin (2 * d ^ 2)) (k : Fin d),
      kingU d a x k * ((kingU d a)ᴴ * ρ * kingU d a) k k * star (kingU d a y k) =
      ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) * ∑ u : Fin d, ∑ v : Fin d, ρ u v *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ) : ℤ) : ℂ) / (d : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℕ) *
          ((((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2 : ℤ) : ℂ)) / ((2 * d ^ 2 : ℕ) : ℂ)) := fun a k => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [kingU, star_mul]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (u : ℕ) : ℕ) / (d : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (v : ℕ) : ℕ) / (d : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (y : ℕ) : ℕ) / (d : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ) : ℤ) : ℂ) / (d : ℂ)) := by
      rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
        Nat.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_natCast]; ring
    have hexp2 : Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((u : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((v : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
        star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((y : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I * (a : ℕ) *
          ((((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2 : ℤ) : ℂ)) / ((2 * d ^ 2 : ℕ) : ℂ)) := by
      rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; simp only [map_div₀, map_mul, map_pow, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
        Nat.cast_mul, Nat.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_natCast]; ring
    calc _ = ((((Real.sqrt d : ℝ) : ℂ)⁻¹ * star ((Real.sqrt d : ℝ) : ℂ)⁻¹) *
              (((Real.sqrt d : ℝ) : ℂ)⁻¹ * star ((Real.sqrt d : ℝ) : ℂ)⁻¹)) * ρ u v *
              (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (x : ℕ) : ℕ) / (d : ℂ)) *
                star (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (u : ℕ) : ℕ) / (d : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (v : ℕ) : ℕ) / (d : ℂ)) *
                star (Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) * (y : ℕ) : ℕ) / (d : ℂ)))) *
              (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((x : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
                star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((u : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ))) *
                Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((v : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)) *
                star (Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) * ((y : ℕ) ^ 2) : ℕ) / ((2 * d ^ 2 : ℕ) : ℂ)))) := by ring
      _ = _ := by rw [hsq, hexp1, hexp2]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hswap : ∑ a : Fin (2 * d ^ 2), ∑ k : Fin d, ∑ u : Fin d, ∑ v : Fin d,
      ρ u v * Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ) : ℤ) : ℂ) / (d : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (a : ℕ) * ((((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2 : ℤ) : ℂ)) / ((2 * d ^ 2 : ℕ) : ℂ)) =
      ∑ u : Fin d, ∑ v : Fin d, ρ u v *
        (if (d : ℤ) ∣ ((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ)) then (d : ℂ) else 0) *
        (if ((2 * d ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2) then ((2 * d ^ 2 : ℕ) : ℂ) else 0) := by
    have h1 : ∀ a : Fin (2 * d ^ 2), ∑ k : Fin d, ∑ u : Fin d, ∑ v : Fin d,
        ρ u v * Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ) : ℤ) : ℂ) / (d : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℕ) * ((((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2 : ℤ) : ℂ)) / ((2 * d ^ 2 : ℕ) : ℂ)) =
        ∑ u : Fin d, ∑ v : Fin d, (ρ u v * (if (d : ℤ) ∣ ((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ)) then (d : ℂ) else 0)) *
          Complex.exp (2 * Real.pi * Complex.I * (a : ℕ) * ((((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2 : ℤ) : ℂ)) / ((2 * d ^ 2 : ℕ) : ℂ)) := fun a => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, sum_roots_unity_int hd_pos]
    simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.mul_sum, sum_roots_unity_int h2d2_pos]
  rw [hswap]
  have hzero_of_not : ∀ u v : Fin d, ¬ ((x = y ∧ u = v) ∨ (x = u ∧ y = v)) →
      ρ u v * (if (d : ℤ) ∣ ((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ)) then (d : ℂ) else 0) *
        (if ((2 * d ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2) then ((2 * d ^ 2 : ℕ) : ℂ) else 0) = 0 := by
    intro u v hnot
    rw [← king_dioph hd x y u v] at hnot
    by_cases h1 : (d : ℤ) ∣ ((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ))
    · have h2 : ¬ ((2 * d ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2) := fun h2 => hnot ⟨h1, h2⟩
      rw [if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg h1, mul_zero, zero_mul]
  by_cases hxy : x = y
  · subst hxy; simp only [↓reduceIte]
    have hdiag_sum : ∑ u : Fin d, ∑ v : Fin d, ρ u v *
        (if (d : ℤ) ∣ ((x : ℤ) + (v : ℤ) - (x : ℤ) - (u : ℤ)) then (d : ℂ) else 0) *
        (if ((2 * d ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (x : ℤ) ^ 2 - (u : ℤ) ^ 2) then ((2 * d ^ 2 : ℕ) : ℂ) else 0) =
        ((d : ℂ) * ((2 * d ^ 2 : ℕ) : ℂ)) * Matrix.trace ρ := by
      simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u]; · simp; ring
      · intro v _ hvu; exact hzero_of_not u v (fun h => h.elim (fun h => hvu h.2.symm) (fun h => hvu (h.2.symm.trans h.1)))
      · intro hu; exact absurd (Finset.mem_univ u) hu
    rw [hdiag_sum]; field_simp [hd0, h2d2_ne]
  · simp only [hxy, ↓reduceIte]
    have hoff_sum : ∑ u : Fin d, ∑ v : Fin d, ρ u v *
        (if (d : ℤ) ∣ ((x : ℤ) + (v : ℤ) - (y : ℤ) - (u : ℤ)) then (d : ℂ) else 0) *
        (if ((2 * d ^ 2 : ℕ) : ℤ) ∣ ((x : ℤ) ^ 2 + (v : ℤ) ^ 2 - (y : ℤ) ^ 2 - (u : ℤ) ^ 2) then ((2 * d ^ 2 : ℕ) : ℂ) else 0) =
        ((d : ℂ) * ((2 * d ^ 2 : ℕ) : ℂ)) * ρ x y := by
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]; · simp; ring
        · intro v _ hvy; exact hzero_of_not x v (fun h => h.elim (fun h => hxy h.1) (fun h => hvy h.2.symm))
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro u _ hux; exact Finset.sum_eq_zero fun v _ => hzero_of_not u v (fun h => h.elim (fun h => hxy h.1) (fun h => hux h.1.symm))
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hoff_sum]; field_simp [hd0, h2d2_ne]

private lemma idTensor_channelOf_apply {α a b e : Type}
    [Fintype α] [DecidableEq α] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype e] [DecidableEq e]
    (V : Matrix (b × e) a ℂ) (X : Matrix (α × a) (α × a) ℂ) (i j : α) (x y : b) :
    idTensor α (channelOf V) X (i, x) (j, y) =
      ∑ ε : e, ∑ b' : a, (∑ a' : a, V (x, ε) a' * X (i, a') (j, b')) * star (V (y, ε) b') := by
  let M : Matrix a a ℂ := fun k l => X (i, k) (j, l)
  change ∑ ε : e, (V * M * Vᴴ) (x, ε) (y, ε) = _
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma king_depol_tensor_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d : ℕ}
    {a2 b2 e2 : Type} [Fintype a2] [DecidableEq a2] [Fintype b2] [DecidableEq b2] [Fintype e2] [DecidableEq e2]
    (V2 : Matrix (b2 × e2) a2 ℂ) (X : Matrix (Fin d × a2) (Fin d × a2) ℂ) :
    channelOf (isoTensor (krausIso (depolKraus q d)) V2) X =
      ((1 - q : ℝ) : ℂ) • idTensor (Fin d) (channelOf V2) X +
      ((q / d : ℝ) : ℂ) • kron (1 : Matrix (Fin d) (Fin d) ℂ) (channelOf V2 (ptrace1 X)) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  have h1q : (((Real.sqrt (1 - q) : ℝ) : ℂ)) * star (((Real.sqrt (1 - q) : ℝ) : ℂ)) = ((1 - q : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (by linarith)
  have hqd : (((Real.sqrt (q / d) : ℝ) : ℂ)) * star (((Real.sqrt (q / d) : ℝ) : ℂ)) = ((q / d : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]; norm_cast; exact Real.mul_self_sqrt (div_nonneg hq0.le (Nat.cast_nonneg d))
  simp only [channelOf, ptrace2, Matrix.add_apply, Matrix.smul_apply,
    kron, Matrix.kroneckerMap_apply, Matrix.one_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, isoTensor, krausIso, depolKraus,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  congr 1
  · rw [idTensor_channelOf_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one, star_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        calc _ = (((Real.sqrt (1 - q) : ℝ) : ℂ) * star ((Real.sqrt (1 - q) : ℝ) : ℂ)) *
              (V2 (x, ε) a * X (i, a) (j, b) * star (V2 (y, ε) b)) := by ring
          _ = _ := by rw [h1q]
      · intro k _ hk; exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hk]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro l _ hl; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hl]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp only [↓reduceIte, one_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ε _ => ?_
        trans ∑ r : Fin d, ∑ b : a2, (∑ a : a2, ((q / d : ℝ) : ℂ) * (V2 (x, ε) a * X (r, a) (r, b))) * star (V2 (y, ε) b)
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single r]
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single r]
            · simp only [Matrix.single_apply, and_self, ↓reduceIte, mul_one, star_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              calc _ = (((Real.sqrt (q / d) : ℝ) : ℂ) * star ((Real.sqrt (q / d) : ℝ) : ℂ)) *
                    (V2 (x, ε) a * X (r, a) (r, b)) * star (V2 (y, ε) b) := by ring
                _ = _ := by rw [hqd]
            · intro k _ hk; exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hk]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          · intro l _ hl; exact Finset.sum_eq_zero fun b _ => by simp [Matrix.single_apply, Ne.symm hl]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
          simp only [ptrace1, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          exact Finset.sum_congr rfl fun r _ => by ring
      · simp only [hij, ↓reduceIte, zero_mul, mul_zero]
        exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ε _ =>
          Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun b _ => by simp [Matrix.single_apply, hij]
    · intro k _ hk
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun ε _ =>
        Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => by simp [hk], zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma king_idTensor_conj {d : ℕ} {a2 b2 e2 : Type}
    [Fintype a2] [DecidableEq a2] [Fintype b2] [DecidableEq b2] [Fintype e2] [DecidableEq e2]
    (V2 : Matrix (b2 × e2) a2 ℂ) (U : Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d × a2) (Fin d × a2) ℂ) :
    idTensor (Fin d) (channelOf V2) (kron U 1 * X * (kron U 1)ᴴ) =
      kron U (1 : Matrix b2 b2 ℂ) * idTensor (Fin d) (channelOf V2) X * (kron U (1 : Matrix b2 b2 ℂ))ᴴ := by
  ext ⟨i, x⟩ ⟨j, y⟩
  rw [idTensor_channelOf_apply]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply,
    Matrix.one_apply, idTensor_channelOf_apply]
  have hRHS : ∑ u : Fin d, ∑ z : b2, (∑ r : Fin d, ∑ w : b2, (U i r * if x = w then 1 else 0) *
        ∑ ε : e2, ∑ b : a2, (∑ a : a2, V2 (w, ε) a * X (r, a) (u, b)) * star (V2 (z, ε) b)) *
        star (U j u * if y = z then 1 else 0) =
      ∑ ε : e2, ∑ b : a2, ∑ a : a2, V2 (x, ε) a *
        (∑ u : Fin d, ∑ r : Fin d, U i r * X (r, a) (u, b) * star (U j u)) * star (V2 (y, ε) b) := by
    have hinner : ∀ u : Fin d, ∑ z : b2, (∑ r : Fin d, ∑ w : b2, (U i r * if x = w then 1 else 0) *
          ∑ ε : e2, ∑ b : a2, (∑ a : a2, V2 (w, ε) a * X (r, a) (u, b)) * star (V2 (z, ε) b)) *
          star (U j u * if y = z then 1 else 0) =
        ∑ r : Fin d, U i r * (∑ ε : e2, ∑ b : a2, (∑ a : a2, V2 (x, ε) a * X (r, a) (u, b)) * star (V2 (y, ε) b)) *
          star (U j u) := fun u => by
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, mul_one, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single x]; · simp
        · intro w _ hw; simp [Ne.symm hw]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro z _ hz; simp [Ne.symm hz]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    simp_rw [hinner]; simp only [Finset.mul_sum, Finset.sum_mul]
    trans ∑ u : Fin d, ∑ r : Fin d, ∑ ε : e2, ∑ b : a2, ∑ a : a2,
      V2 (x, ε) a * (U i r * X (r, a) (u, b) * star (U j u)) * star (V2 (y, ε) b)
    · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    trans ∑ u : Fin d, ∑ ε : e2, ∑ b : a2, ∑ a : a2, ∑ r : Fin d,
      V2 (x, ε) a * (U i r * X (r, a) (u, b) * star (U j u)) * star (V2 (y, ε) b)
    · refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    exact Finset.sum_comm
  rw [hRHS]; refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; congr 1; refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, mul_one, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single a]; · simp
    · intro a' _ ha'; simp [Ne.symm ha']
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro hb; exact absurd (Finset.mem_univ b) hb

private lemma king_idTensor_isDensity {d : ℕ} {a2 b2 e2 : Type}
    [Fintype a2] [DecidableEq a2] [Fintype b2] [DecidableEq b2] [Fintype e2] [DecidableEq e2]
    (V2 : Matrix (b2 × e2) a2 ℂ) (hV2 : IsIsometry V2)
    {τ' : Matrix (Fin d × a2) (Fin d × a2) ℂ} (hτ'_dens : IsDensity τ') :
    IsDensity (idTensor (Fin d) (channelOf V2) τ') := by
  let V1 : Matrix (Fin d × Unit) (Fin d) ℂ := fun p x => if p.1 = x then 1 else 0
  have hV1 : IsIsometry V1 := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.conjTranspose_apply]
    simp only [V1, Matrix.one_apply]
    rw [Finset.sum_eq_single x]; · by_cases h : x = y <;> simp [h]
    · intro i _ hi; simp [hi]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hiso : IsIsometry (isoTensor V1 V2) := by
    ext ⟨x1, x2⟩ ⟨y1, y2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, isoTensor, Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq]
    have h1 : ∑ a : Fin d, ∑ b : b2, ∑ e1 : Unit, ∑ e2' : e2,
        star (V1 (a, e1) x1 * V2 (b, e2') x2) * (V1 (a, e1) y1 * V2 (b, e2') y2) =
        (∑ a : Fin d, ∑ e1 : Unit, star (V1 (a, e1) x1) * V1 (a, e1) y1) *
        (∑ b : b2, ∑ e2' : e2, star (V2 (b, e2') x2) * V2 (b, e2') y2) := by
      simp_rw [star_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e1 _ => ?_
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun e2' _ => by ring
    rw [h1]
    have hv1 := congr_fun (congr_fun hV1 x1) y1
    have hv2 := congr_fun (congr_fun hV2 x2) y2
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at hv1 hv2
    rw [hv1, hv2]; by_cases hx1 : x1 = y1 <;> by_cases hx2 : x2 = y2 <;> simp [hx1, hx2]
  have heq : idTensor (Fin d) (channelOf V2) τ' = channelOf (isoTensor V1 V2) τ' := by
    ext ⟨i, x⟩ ⟨j, y⟩
    rw [idTensor_channelOf_apply]
    simp only [channelOf, ptrace2]; rw [Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, isoTensor, V1]
    rw [Finset.sum_eq_single ()]
    · refine Finset.sum_congr rfl fun ε _ => ?_
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single i]; · simp
        · intro k _ hk; exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hk]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro l _ hl; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm hl]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro u _ hu; exact absurd (Subsingleton.elim u ()) hu
    · intro hu; exact absurd (Finset.mem_univ ()) hu
  rw [heq]; exact isDensity_channelOf _ hiso hτ'_dens

private lemma king_kron_unitary {d : ℕ} {γ : Type} [Fintype γ] [DecidableEq γ]
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    kron U (1 : Matrix γ γ ℂ) ∈ Matrix.unitaryGroup (Fin d × γ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, kron_conjTranspose]
  change kroneckerMap (· * ·) U 1 * kroneckerMap (· * ·) Uᴴ 1ᴴ = 1
  rw [← Matrix.mul_kronecker_mul, unitary_mul_conjTranspose hU, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]

private lemma king_phase_damping_psd {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d : ℕ} {b2 : Type}
    [Fintype b2] [DecidableEq b2] {M : Matrix (Fin d × b2) (Fin d × b2) ℂ} (hM : M.PosSemidef) :
    Matrix.PosSemidef (fun p q' : Fin d × b2 => (if p.1 = q'.1 then (1 : ℂ) else ((1 - q : ℝ) : ℂ)) * M p q') := by
  let P : Fin d → Matrix (Fin d × b2) (Fin d × b2) ℂ := fun k p q' => if p.1 = k ∧ p = q' then 1 else 0
  have hdecomp : (fun p q' : Fin d × b2 => (if p.1 = q'.1 then (1 : ℂ) else ((1 - q : ℝ) : ℂ)) * M p q') =
      ((1 - q : ℝ) : ℂ) • M + (q : ℂ) • ∑ k : Fin d, P k * M * (P k)ᴴ := by
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, Fintype.sum_prod_type]
    have hPk : ∑ k : Fin d, ∑ u : Fin d, ∑ b : b2, (∑ r : Fin d, ∑ a : b2, P k (i, x) (r, a) * M (r, a) (u, b)) *
          star (P k (j, y) (u, b)) = if i = j then M (i, x) (j, y) else 0 := by
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single y]
            · simp only [P, Prod.mk.injEq, and_self, ↓reduceIte, star_one, mul_one]
              rw [Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single x]; · simp
                · intro a _ ha; simp [Ne.symm ha]
                · intro hx; exact absurd (Finset.mem_univ x) hx
              · intro r _ hr; exact Finset.sum_eq_zero fun a _ => by simp [Ne.symm hr]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            · intro b _ hb; simp [P, Ne.symm hb]
            · intro hy; exact absurd (Finset.mem_univ y) hy
          · intro u _ hu; exact Finset.sum_eq_zero fun b _ => by simp [P, Ne.symm hu]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · simp only [hij, ↓reduceIte]
          exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun b _ => by simp [P, Ne.symm hij]
      · intro k _ hk
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun b _ => ?_
        rw [Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ => by simp [P, Ne.symm hk], zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hPk]; by_cases hij : i = j <;> simp [hij]; ring
  rw [hdecomp]
  exact (hM.smul (a := ((1 - q : ℝ) : ℂ)) (by exact_mod_cast (by linarith : 0 ≤ 1 - q))).add
    ((posSemidef_sum _ _ fun k _ => hM.mul_mul_conjTranspose_same _).smul (a := (q : ℂ)) (by exact_mod_cast hq0.le))

private lemma king_Ψa_avg {q : ℝ} {d : ℕ} (hd : 2 ≤ d) {b2 : Type}
    [Fintype b2] [DecidableEq b2] (ρ12 : Matrix (Fin d × b2) (Fin d × b2) ℂ)
    (i j : Fin d) (x y : b2) :
    let Φstd : Matrix (Fin d × b2) (Fin d × b2) ℂ → Matrix (Fin d × b2) (Fin d × b2) ℂ :=
      fun M p q' => (if p.1 = q'.1 then (1 : ℂ) else ((1 - q : ℝ) : ℂ)) * M p q'
    let Ψa : Fin (2 * d ^ 2) → Matrix (Fin d × b2) (Fin d × b2) ℂ :=
      fun a => kron (kingU d a) 1 * Φstd ((kron (kingU d a) 1)ᴴ * ρ12 * kron (kingU d a) 1) * (kron (kingU d a) 1)ᴴ
    ((2 * d ^ 2 : ℕ) : ℂ)⁻¹ * ∑ a : Fin (2 * d ^ 2), Ψa a (i, x) (j, y) =
      if i = j then ((1 - q : ℝ) : ℂ) * ρ12 (i, x) (i, y) + ((q / d : ℝ) : ℂ) * ptrace1 ρ12 x y
      else ((1 - q + q / d : ℝ) : ℂ) * ρ12 (i, x) (j, y) := by
  intro Φstd Ψa
  let σa : Fin (2 * d ^ 2) → Matrix (Fin d × b2) (Fin d × b2) ℂ :=
    fun a => (kron (kingU d a) 1)ᴴ * ρ12 * kron (kingU d a) 1
  let Mxy : Matrix (Fin d) (Fin d) ℂ := fun u v => ρ12 (u, x) (v, y)
  have hΨ_entry : ∀ a : Fin (2 * d ^ 2), Ψa a (i, x) (j, y) =
      ((1 - q : ℝ) : ℂ) * ρ12 (i, x) (j, y) +
      (q : ℂ) * ∑ k : Fin d, kingU d a i k *
        ((kingU d a)ᴴ * Mxy * kingU d a) k k * star (kingU d a j k) := fun a => by
    have hUa := king_kron_unitary (γ := b2) (kingU_unitary (by omega) a)
    let Dσ : Matrix (Fin d × b2) (Fin d × b2) ℂ := fun p q' => if p.1 = q'.1 then σa a p q' else 0
    have hdecomp : Φstd (σa a) = ((1 - q : ℝ) : ℂ) • σa a + (q : ℂ) • Dσ := by
      ext ⟨r, z⟩ ⟨s, w⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [Φstd, Dσ]
      by_cases hrs : r = s <;> simp [hrs]; ring
    have hconj_id : kron (kingU d a) (1 : Matrix b2 b2 ℂ) * σa a * (kron (kingU d a) (1 : Matrix b2 b2 ℂ))ᴴ = ρ12 := by
      calc kron (kingU d a) (1 : Matrix b2 b2 ℂ) * σa a * (kron (kingU d a) 1)ᴴ
          = (kron (kingU d a) (1 : Matrix b2 b2 ℂ) * (kron (kingU d a) 1)ᴴ) * ρ12 *
              (kron (kingU d a) (1 : Matrix b2 b2 ℂ) * (kron (kingU d a) 1)ᴴ) := by simp only [σa, Matrix.mul_assoc]
        _ = ρ12 := by rw [unitary_mul_conjTranspose hUa, Matrix.one_mul, Matrix.mul_one]
    have hΨ_split : Ψa a = ((1 - q : ℝ) : ℂ) • ρ12 + (q : ℂ) • (kron (kingU d a) (1 : Matrix b2 b2 ℂ) *
        Dσ * (kron (kingU d a) (1 : Matrix b2 b2 ℂ))ᴴ) := by
      simp only [Ψa, show (kron (kingU d a) 1)ᴴ * ρ12 * kron (kingU d a) 1 = σa a from rfl,
        hdecomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hconj_id]
    rw [hΨ_split]; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; congr 2
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Dσ]
    have hy_term : ∀ k : Fin d, ∑ w : b2, (∑ r : Fin d, ∑ z : b2, (kingU d a i r * if x = z then 1 else 0) *
          if r = k then σa a (r, z) (k, w) else 0) * star (kingU d a j k * if y = w then 1 else 0) =
        kingU d a i k * σa a (k, x) (k, y) * star (kingU d a j k) := fun k => by
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, mul_one]; congr 1
        rw [Finset.sum_eq_single k]
        · rw [Finset.sum_eq_single x]; · simp
          · intro z _ hz; simp [Ne.symm hz]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        · intro r _ hr; exact Finset.sum_eq_zero fun z _ => by simp [hr]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro w _ hw; simp [Ne.symm hw]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    simp_rw [hy_term]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; simp only [σa, Mxy, Matrix.mul_apply, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, mul_one]; congr 1; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single x]; · simp
      · intro z _ hz; simp [hz]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    · intro w _ hw; simp [hw]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  simp_rw [hΨ_entry, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, mul_add]
  have h2d2_ne : ((2 * d ^ 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have h1 : ((2 * d ^ 2 : ℕ) : ℂ)⁻¹ * (((2 * d ^ 2 : ℕ) : ℂ) * (((1 - q : ℝ) : ℂ) * ρ12 (i, x) (j, y))) =
      ((1 - q : ℝ) : ℂ) * ρ12 (i, x) (j, y) := by field_simp [h2d2_ne]
  have h2 : ((2 * d ^ 2 : ℕ) : ℂ)⁻¹ * ((q : ℂ) * ∑ a : Fin (2 * d ^ 2), ∑ k : Fin d,
      kingU d a i k * ((kingU d a)ᴴ * Mxy * kingU d a) k k * star (kingU d a j k)) =
      ((q / d : ℝ) : ℂ) * (if i = j then ptrace1 ρ12 x y else ρ12 (i, x) (j, y)) := by
    have havg := king_dephase_avg hd Mxy i j
    rw [mul_left_comm, havg]; simp only [Mxy, Matrix.trace, Matrix.diag, ptrace1, Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [h1, h2]; by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]; push_cast; ring

/-- King's Theorem 3 (entropy version): `H((𝒟_q ⊗ Ψ)(τ)) ≥ h₁(q, d) + inf_σ H(Ψ(σ))`. -/
private lemma king_tensor_min_entropy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {d : ℕ} (hd : 2 ≤ d) {a2 b2 e2 : Type}
    [Fintype a2] [DecidableEq a2] [Fintype b2] [DecidableEq b2] [Fintype e2] [DecidableEq e2]
    (V2 : Matrix (b2 × e2) a2 ℂ) (hV2 : IsIsometry V2) (smin : ℝ)
    (hsmin : ∀ σ : Matrix a2 a2 ℂ, IsDensity σ → smin ≤ entropy (channelOf V2 σ))
    {τ : Matrix (Fin d × a2) (Fin d × a2) ℂ} (hτ : IsDensity τ) :
    kingH1 q d + smin ≤ entropy (channelOf (isoTensor (krausIso (depolKraus q d)) V2) τ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Step 1: Diagonalize τ₁ = ptrace2 τ via W ∈ Ud (Fin d)
  let τ1 : Matrix (Fin d) (Fin d) ℂ := ptrace2 τ
  have hτ1_psd : τ1.PosSemidef := by
    let P : a2 → Matrix (Fin d) (Fin d × a2) ℂ := fun x a1 p => if p.1 = a1 ∧ p.2 = x then 1 else 0
    have hsum : τ1 = ∑ x : a2, P x * τ * (P x)ᴴ := by
      ext a1 a1'; simp only [τ1, ptrace2, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_; symm
      rw [Finset.sum_eq_single a1']
      · rw [Finset.sum_eq_single x]
        · simp only [P, and_self, ↓reduceIte, mul_one, star_one]
          rw [Finset.sum_eq_single a1]
          · rw [Finset.sum_eq_single x]; · simp
            · intro x' _ hx'; simp [hx']
            · intro hx; exact absurd (Finset.mem_univ x) hx
          · intro b1 _ hb1; exact Finset.sum_eq_zero fun x' _ => by simp [hb1]
          · intro ha; exact absurd (Finset.mem_univ a1) ha
        · intro x' _ hx'; simp [P, hx']
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro b1' _ hb1'; exact Finset.sum_eq_zero fun x' _ => by simp [P, hb1']
      · intro ha; exact absurd (Finset.mem_univ a1') ha
    rw [hsum]; exact posSemidef_sum _ _ fun x _ => hτ.1.mul_mul_conjTranspose_same _
  let W : Matrix (Fin d) (Fin d) ℂ := (hτ1_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ
  have hW_mem : W ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact unitary_conjTranspose_mul hτ1_psd.isHermitian.eigenvectorUnitary.2
  have hWWh : W * Wᴴ = 1 := unitary_mul_conjTranspose hW_mem
  have hWhW : Wᴴ * W = 1 := unitary_conjTranspose_mul hW_mem
  have hkron_unit : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] {U : Matrix (Fin d) (Fin d) ℂ}
      (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ), kron U (1 : Matrix γ γ ℂ) ∈ Matrix.unitaryGroup (Fin d × γ) ℂ :=
    fun hU => king_kron_unitary hU
  let τ' : Matrix (Fin d × a2) (Fin d × a2) ℂ := kron W 1 * τ * (kron W 1)ᴴ
  have hτ'_dens : IsDensity τ' := ⟨hτ.1.mul_mul_conjTranspose_same _, by
    rw [Matrix.trace_mul_cycle, unitary_conjTranspose_mul (hkron_unit hW_mem), Matrix.one_mul, hτ.2]⟩
  have hτ'1_diag : ∀ i j : Fin d, i ≠ j → ptrace2 τ' i j = 0 := fun i j hij => by
    have hpt : ptrace2 τ' = W * τ1 * Wᴴ := by
      ext x y; simp only [ptrace2, τ', τ1, Matrix.mul_apply, Matrix.conjTranspose_apply, kron,
        Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
      have hterm : ∀ z : a2, ∑ u : Fin d, ∑ w : a2, (∑ r : Fin d, ∑ s : a2, (W x r * if z = s then 1 else 0) * τ (r, s) (u, w)) *
            star (W y u * if z = w then 1 else 0) = ∑ u : Fin d, (∑ r : Fin d, W x r * τ (r, z) (u, z)) * star (W y u) := fun z => by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single z]
        · simp only [↓reduceIte, mul_one]; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single z]; · simp
          · intro s _ hs; simp [Ne.symm hs]
          · intro hz; exact absurd (Finset.mem_univ z) hz
        · intro w _ hw; simp [Ne.symm hw]
        · intro hz; exact absurd (Finset.mem_univ z) hz
      simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hpt]; conv_lhs => arg 1; arg 2; rw [herm_spectral hτ1_psd.isHermitian]
    have hdiag : W * (Wᴴ * Matrix.diagonal (fun k => (hτ1_psd.isHermitian.eigenvalues k : ℂ)) * W) * Wᴴ =
        Matrix.diagonal (fun k => (hτ1_psd.isHermitian.eigenvalues k : ℂ)) := by
      calc _ = (W * Wᴴ) * Matrix.diagonal (fun k => (hτ1_psd.isHermitian.eigenvalues k : ℂ)) * (W * Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWWh, Matrix.one_mul, Matrix.mul_one]
    have hdiag' : W * ((hτ1_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
        Matrix.diagonal (fun k => (hτ1_psd.isHermitian.eigenvalues k : ℂ)) *
        (hτ1_psd.isHermitian.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ) * Wᴴ =
        Matrix.diagonal (fun k => (hτ1_psd.isHermitian.eigenvalues k : ℂ)) := by
      simpa [W, Matrix.conjTranspose_conjTranspose] using hdiag
    rw [hdiag', Matrix.diagonal_apply_ne _ hij]
  -- Step 2: Explicit formula for (𝒟_q ⊗ V2) X and unitary covariance
  have htensor_eq : ∀ X : Matrix (Fin d × a2) (Fin d × a2) ℂ,
      channelOf (isoTensor (krausIso (depolKraus q d)) V2) X =
        ((1 - q : ℝ) : ℂ) • idTensor (Fin d) (channelOf V2) X +
        ((q / d : ℝ) : ℂ) • kron (1 : Matrix (Fin d) (Fin d) ℂ) (channelOf V2 (ptrace1 X)) :=
    fun X => king_depol_tensor_eq hq0 hq1 V2 X
  have hidT_conj : ∀ (U : Matrix (Fin d) (Fin d) ℂ) (X : Matrix (Fin d × a2) (Fin d × a2) ℂ),
      idTensor (Fin d) (channelOf V2) (kron U 1 * X * (kron U 1)ᴴ) =
        kron U (1 : Matrix b2 b2 ℂ) * idTensor (Fin d) (channelOf V2) X * (kron U (1 : Matrix b2 b2 ℂ))ᴴ :=
    fun U X => king_idTensor_conj V2 U X
  have hpt1_τ' : ptrace1 τ' = ptrace1 τ := by
    ext x y; simp only [ptrace1, τ', Matrix.mul_apply, Matrix.conjTranspose_apply, kron,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    have hterm : ∀ i : Fin d, ∑ u : Fin d, ∑ b : a2, (∑ r : Fin d, ∑ a : a2, (W i r * if x = a then 1 else 0) * τ (r, a) (u, b)) *
          star (W i u * if y = b then 1 else 0) = ∑ u : Fin d, ∑ r : Fin d, (star (W i u) * W i r) * τ (r, x) (u, y) := fun i => by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, mul_one, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single x]; · simp; ring
        · intro a _ ha; simp [Ne.symm ha]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      · intro b _ hb; simp [Ne.symm hb]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    simp_rw [hterm]
    trans ∑ u : Fin d, ∑ r : Fin d, (∑ i : Fin d, star (W i u) * W i r) * τ (r, x) (u, y)
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
    · refine Finset.sum_congr rfl fun u _ => ?_
      have hWur : ∀ r, ∑ i : Fin d, star (W i u) * W i r = if u = r then 1 else 0 := fun r => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congr_fun (congr_fun hWhW u) r
      simp_rw [hWur]; rw [Finset.sum_eq_single u]; · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro hu; exact absurd (Finset.mem_univ u) hu
  have hcov : channelOf (isoTensor (krausIso (depolKraus q d)) V2) τ' =
      kron W (1 : Matrix b2 b2 ℂ) * channelOf (isoTensor (krausIso (depolKraus q d)) V2) τ *
      (kron W (1 : Matrix b2 b2 ℂ))ᴴ := by
    rw [htensor_eq τ', htensor_eq τ, hpt1_τ', hidT_conj W τ, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2; rw [kron_conjTranspose]
    change kroneckerMap (· * ·) 1 (channelOf V2 (ptrace1 τ)) =
      kroneckerMap (· * ·) W 1 * kroneckerMap (· * ·) 1 (channelOf V2 (ptrace1 τ)) * kroneckerMap (· * ·) Wᴴ 1ᴴ
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hWWh, Matrix.conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  rw [← entropy_conj_unitary ⟨kron W 1, hkron_unit hW_mem⟩, ← hcov, htensor_eq τ']
  -- Step 3: ρ12 = (id ⊗ V2) τ' is a density matrix, with ptrace1 ρ12 = channelOf V2 (ptrace1 τ')
  let ρ12 : Matrix (Fin d × b2) (Fin d × b2) ℂ := idTensor (Fin d) (channelOf V2) τ'
  have hρ12_dens : IsDensity ρ12 := king_idTensor_isDensity V2 hV2 hτ'_dens
  have hpt1_ρ12 : ptrace1 ρ12 = channelOf V2 (ptrace1 τ') := by
    ext x y
    simp only [ptrace1, ρ12, channelOf, ptrace2]
    simp_rw [idTensor_channelOf_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, ptrace1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  -- Step 4: King's convex decomposition into uniform phase-damping channels
  let Φstd : Matrix (Fin d × b2) (Fin d × b2) ℂ → Matrix (Fin d × b2) (Fin d × b2) ℂ :=
    fun M p q' => (if p.1 = q'.1 then (1 : ℂ) else ((1 - q : ℝ) : ℂ)) * M p q'
  let σa : Fin (2 * d ^ 2) → Matrix (Fin d × b2) (Fin d × b2) ℂ :=
    fun a => (kron (kingU d a) 1)ᴴ * ρ12 * kron (kingU d a) 1
  let Ψa : Fin (2 * d ^ 2) → Matrix (Fin d × b2) (Fin d × b2) ℂ :=
    fun a => kron (kingU d a) 1 * Φstd (σa a) * (kron (kingU d a) 1)ᴴ
  have hΦstd_psd : ∀ M : Matrix (Fin d × b2) (Fin d × b2) ℂ, M.PosSemidef → (Φstd M).PosSemidef :=
    fun _ hM => king_phase_damping_psd hq0 hq1 hM
  have hσa_dens : ∀ a, IsDensity (σa a) := fun a => by
    have hUa := hkron_unit (γ := b2) (kingU_unitary (by omega) a)
    have h1 := hρ12_dens.1.mul_mul_conjTranspose_same (kron (kingU d a) 1)ᴴ
    rw [Matrix.conjTranspose_conjTranspose] at h1
    exact ⟨h1, by rw [Matrix.trace_mul_cycle, unitary_mul_conjTranspose hUa, Matrix.one_mul, hρ12_dens.2]⟩
  have hΨa_psd : ∀ a, (Ψa a).PosSemidef := fun a => (hΦstd_psd _ (hσa_dens a).1).mul_mul_conjTranspose_same _
  -- Compute average of Ψa using king_dephase_avg!
  have hΨa_avg : ∀ (i j : Fin d) (x y : b2),
      ((2 * d ^ 2 : ℕ) : ℂ)⁻¹ * ∑ a : Fin (2 * d ^ 2), Ψa a (i, x) (j, y) =
      if i = j then ((1 - q : ℝ) : ℂ) * ρ12 (i, x) (i, y) + ((q / d : ℝ) : ℂ) * ptrace1 ρ12 x y
      else ((1 - q + q / d : ℝ) : ℂ) * ρ12 (i, x) (j, y) :=
    fun i j x y => king_Ψa_avg hd ρ12 i j x y
  -- Convex combination over Option (Fin d) × Fin (2 * d ^ 2)
  let denom : ℝ := 1 + ((d : ℝ) - 1) * (1 - q)
  have hdenom_pos : 0 < denom := by simp only [denom]; nlinarith
  let c0 : ℝ := (1 - q) * (d : ℝ) / denom
  let c1 : ℝ := q / denom
  have hc0_pos : 0 < c0 := div_pos (mul_pos (by linarith) hd_pos) hdenom_pos
  have hc1_pos : 0 < c1 := div_pos hq0 hdenom_pos
  have hc01 : c0 + c1 = 1 := by
    simp only [c0, c1, denom]; rw [← add_div, div_eq_one_iff_eq (by nlinarith)]; ring
  let w : Option (Fin d) × Fin (2 * d ^ 2) → ℝ := fun p => match p.1 with
    | none => c0 / ((2 * d ^ 2 : ℕ) : ℝ)
    | some _ => c1 / ((d * (2 * d ^ 2) : ℕ) : ℝ)
  let σ_mix : Option (Fin d) × Fin (2 * d ^ 2) → Matrix (Fin d × b2) (Fin d × b2) ℂ := fun p => match p.1 with
    | none => Ψa p.2
    | some k => kron (kingG d k) (1 : Matrix b2 b2 ℂ) * Ψa p.2 * (kron (kingG d k) (1 : Matrix b2 b2 ℂ))ᴴ
  have hw0 : ∀ p, 0 ≤ w p := fun ⟨o, _⟩ => by cases o <;> simp only [w] <;> positivity
  have hw1 : ∑ p : Option (Fin d) × Fin (2 * d ^ 2), w p = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    have h2d2_ne : ((2 * d ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    field_simp [hd_pos.ne', h2d2_ne]; linarith [hc01]
  have hmix_eq : ((1 - q : ℝ) : ℂ) • ρ12 + ((q / d : ℝ) : ℂ) • kron (1 : Matrix (Fin d) (Fin d) ℂ) (channelOf V2 (ptrace1 τ')) =
      ∑ p : Option (Fin d) × Fin (2 * d ^ 2), (w p : ℂ) • σ_mix p := by
    rw [← hpt1_ρ12]; ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, kron, Matrix.kroneckerMap_apply,
      Matrix.one_apply, smul_eq_mul, Fintype.sum_prod_type, Fintype.sum_option]
    have hG_entry : ∀ (k : Fin d) (a : Fin (2 * d ^ 2)),
        (kron (kingG d k) (1 : Matrix b2 b2 ℂ) * Ψa a * (kron (kingG d k) (1 : Matrix b2 b2 ℂ))ᴴ) (i, x) (j, y) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (d : ℂ)) * Ψa a (i, x) (j, y) := fun k a => by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply,
        Matrix.one_apply, kingG, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte, mul_one]; rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte, mul_one, RCLike.star_def, ← Complex.exp_conj]
              calc _ = (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (i : ℕ) / (d : ℂ)) *
                    Complex.exp ((starRingEnd ℂ) (2 * Real.pi * Complex.I * (k : ℕ) * (j : ℕ) / (d : ℂ)))) * Ψa a (i, x) (j, y) := by ring
                _ = _ := by
                    rw [← Complex.exp_add]; congr 2
                    simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal, Complex.conj_I,
                      Int.cast_sub, Int.cast_natCast]; ring
            · intro z _ hz; simp [Ne.symm hz]
            · intro hx; exact absurd (Finset.mem_univ x) hx
          · intro r _ hr; exact Finset.sum_eq_zero fun z _ => by simp [Ne.symm hr]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro w _ hw; simp [Ne.symm hw]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      · intro u _ hu; exact Finset.sum_eq_zero fun w _ => by simp [Ne.symm hu]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hnone_term : ∑ a : Fin (2 * d ^ 2), (w (none, a) : ℂ) * σ_mix (none, a) (i, x) (j, y) =
        (c0 : ℂ) * (((2 * d ^ 2 : ℕ) : ℂ)⁻¹ * ∑ a : Fin (2 * d ^ 2), Ψa a (i, x) (j, y)) := by
      simp only [w, σ_mix, Complex.ofReal_div, Complex.ofReal_natCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [div_eq_mul_inv]; ring
    have hsome_term : ∑ k : Fin d, ∑ a : Fin (2 * d ^ 2), (w (some k, a) : ℂ) * σ_mix (some k, a) (i, x) (j, y) =
        (c1 : ℂ) * (if i = j then 1 else 0) * (((2 * d ^ 2 : ℕ) : ℂ)⁻¹ * ∑ a : Fin (2 * d ^ 2), Ψa a (i, x) (j, y)) := by
      simp only [w, σ_mix, hG_entry, Complex.ofReal_div, Complex.ofReal_natCast]
      have hcast_d : ((d * (2 * d ^ 2) : ℕ) : ℂ) = (d : ℂ) * ((2 * d ^ 2 : ℕ) : ℂ) := Nat.cast_mul d (2 * d ^ 2)
      simp_rw [hcast_d]
      have hfactor : ∀ k : Fin d, ∑ a : Fin (2 * d ^ 2),
          (c1 : ℂ) / ((d : ℂ) * ((2 * d ^ 2 : ℕ) : ℂ)) *
            (Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (d : ℂ)) * Ψa a (i, x) (j, y)) =
          ((c1 : ℂ) * (d : ℂ)⁻¹ * (((2 * d ^ 2 : ℕ) : ℂ)⁻¹ * ∑ a : Fin (2 * d ^ 2), Ψa a (i, x) (j, y))) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) * (((i : ℤ) - (j : ℤ) : ℤ) : ℂ) / (d : ℂ)) := fun k => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [div_eq_mul_inv, mul_inv]; ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, sum_roots_unity_int (by omega : 0 < d)]
      by_cases hij : i = j
      · subst hij; simp only [sub_self, dvd_zero, ↓reduceIte, mul_one]; field_simp [hd0]
      · have hndvd : ¬ ((d : ℤ) ∣ ((i : ℤ) - (j : ℤ))) := by
          rintro ⟨m, hm⟩
          have hlt : |(i : ℤ) - (j : ℤ)| < (d : ℤ) := by rw [abs_lt]; omega
          have hm0 : m = 0 := by
            by_contra hm0
            have hge : (d : ℤ) ≤ |(d : ℤ) * m| := by
              rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < d)]
              have : 1 ≤ |m| := Int.one_le_abs hm0; nlinarith
            rw [← hm] at hge; omega
          rw [hm0, mul_zero] at hm; exact hij (Fin.ext (by omega))
        simp [hij, hndvd]
    rw [hnone_term, hsome_term, hΨa_avg i j x y]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one, one_mul]
      have hc01C : (c0 : ℂ) + (c1 : ℂ) = 1 := by exact_mod_cast hc01
      calc ((1 - q : ℝ) : ℂ) * ρ12 (i, x) (i, y) + ((q / d : ℝ) : ℂ) * ptrace1 ρ12 x y
          = ((c0 : ℂ) + (c1 : ℂ)) * (((1 - q : ℝ) : ℂ) * ρ12 (i, x) (i, y) + ((q / d : ℝ) : ℂ) * ptrace1 ρ12 x y) := by
            rw [hc01C, one_mul]
        _ = _ := by ring
    · simp only [hij, ↓reduceIte, mul_zero, zero_mul, add_zero]
      have hoff_r : c0 * (1 - q + q / (d : ℝ)) = 1 - q := by
        simp only [c0, denom]
        have h1 : (1 - q) * (d : ℝ) * (1 - q + q / (d : ℝ)) = (1 - q) * (1 + ((d : ℝ) - 1) * (1 - q)) := by
          field_simp [hd_pos.ne']; ring
        rw [div_mul_eq_mul_div, h1, mul_div_cancel_right₀ _ hdenom_pos.ne']
      have hoff_c : (c0 : ℂ) * ((1 - q + q / (d : ℝ) : ℝ) : ℂ) = ((1 - q : ℝ) : ℂ) := by exact_mod_cast hoff_r
      rw [← mul_assoc, hoff_c]
  rw [hmix_eq]
  have hconc := entropy_concave w hw0 hw1 σ_mix (fun ⟨o, a⟩ => by
    cases o; · exact hΨa_psd a
    · exact (hΨa_psd a).mul_mul_conjTranspose_same _)
  -- Step 5: Lower-bound entropy (σ_mix p) ≥ kingH1 q d + smin for every p
  have hterm_ge : ∀ p : Option (Fin d) × Fin (2 * d ^ 2), kingH1 q d + smin ≤ entropy (σ_mix p) := fun ⟨o, a⟩ => by
    have hEnt_Ψ : entropy (σ_mix (o, a)) = entropy (Φstd (σa a)) := by
      cases o with
      | none =>
        exact entropy_conj_unitary ⟨kron (kingU d a) 1, hkron_unit (kingU_unitary (by omega) a)⟩ (Φstd (σa a))
      | some k =>
        rw [show σ_mix (some k, a) = kron (kingG d k) 1 * Ψa a * (kron (kingG d k) 1)ᴴ from rfl,
          entropy_conj_unitary ⟨kron (kingG d k) 1, hkron_unit (kingG_unitary k)⟩ (Ψa a)]
        exact entropy_conj_unitary ⟨kron (kingU d a) 1, hkron_unit (kingU_unitary (by omega) a)⟩ (Φstd (σa a))
    rw [hEnt_Ψ]
    have hpd : kingH1 q d - Real.logb 2 d + ∑ k : Fin d, entropy (fun x y : b2 => σa a (k, x) (k, y)) ≤
        entropy (Φstd (σa a)) := PrivCapNonAdd.king_phase_damping_entropy hq0 hq1 hd (hσa_dens a)
    -- Bound each diagonal block of σa a via channelOf V2 on a rescaled density τ_ak!
    have hblk_ge : ∀ k : Fin d, (d : ℝ)⁻¹ * smin + Real.logb 2 d / (d : ℝ) ≤
        entropy (fun x y : b2 => σa a (k, x) (k, y)) := fun k => by
      let τk : Matrix a2 a2 ℂ := fun x y => ∑ u : Fin d, ∑ v : Fin d, star (kingU d a u k) * τ' (u, x) (v, y) * kingU d a v k
      let Pk : Matrix a2 (Fin d × a2) ℂ := fun x p => if p.2 = x then star (kingU d a p.1 k) else 0
      have hτk_psd : τk.PosSemidef := by
        have hPeq : τk = Pk * τ' * Pkᴴ := by
          ext x y
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, Pk]
          simp only [τk]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single y]
          · simp only [↓reduceIte, star_star, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single x]; · simp
            · intro z _ hz; simp [hz]
            · intro hx; exact absurd (Finset.mem_univ x) hx
          · intro w _ hw; simp [hw]
          · intro hy; exact absurd (Finset.mem_univ y) hy
        rw [hPeq]; exact hτ'_dens.1.mul_mul_conjTranspose_same Pk
      have hτk_tr : Matrix.trace τk = (d : ℂ)⁻¹ := by
        simp only [Matrix.trace, Matrix.diag, τk]
        trans ∑ u : Fin d, ∑ v : Fin d, (star (kingU d a u k) * kingU d a v k) * ptrace2 τ' u v
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun v _ => ?_
          simp only [ptrace2, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        · trans ∑ u : Fin d, (d : ℂ)⁻¹ * ptrace2 τ' u u
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single u]
            · rw [kingU_norm_sq (by omega) a u k]
            · intro v _ hvu; rw [hτ'1_diag u v (Ne.symm hvu), mul_zero]
            · intro hu; exact absurd (Finset.mem_univ u) hu
          · rw [← Finset.mul_sum]
            have htr1 : ∑ u : Fin d, ptrace2 τ' u u = Matrix.trace τ' := by
              simp [ptrace2, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
            rw [htr1, hτ'_dens.2, mul_one]
      have hdk_dens : IsDensity ((d : ℂ) • τk) :=
        ⟨hτk_psd.smul (a := (d : ℂ)) (by exact_mod_cast hd_pos.le), by rw [Matrix.trace_smul, hτk_tr, smul_eq_mul, mul_inv_cancel₀ hd0]⟩
      have hblk_eq : (fun x y : b2 => σa a (k, x) (k, y)) = (((d : ℝ)⁻¹ : ℝ) : ℂ) • channelOf V2 ((d : ℂ) • τk) := by
        have hσ_rew : σa a = idTensor (Fin d) (channelOf V2) ((kron (kingU d a) 1)ᴴ * τ' * kron (kingU d a) 1) := by
          have h1 := hidT_conj (kingU d a)ᴴ τ'
          simpa [σa, ρ12, kron_conjTranspose, Matrix.conjTranspose_conjTranspose] using h1.symm
        rw [hσ_rew]; ext x y
        rw [idTensor_channelOf_apply]
        simp only [channelOf, ptrace2, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => ?_
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul]
        have hinner : ((kron (kingU d a) (1 : Matrix a2 a2 ℂ))ᴴ * τ' * kron (kingU d a) (1 : Matrix a2 a2 ℂ)) (k, c) (k, b) =
            τk c b := by
          rw [Matrix.mul_apply, Fintype.sum_prod_type]
          simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, kron, Matrix.kroneckerMap_apply,
            Matrix.one_apply]
          simp only [τk]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, mul_one, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single c]; · simp
            · intro z _ hz; simp [hz]
            · intro hc; exact absurd (Finset.mem_univ c) hc
          · intro w _ hw; simp [hw]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        rw [hinner]
        have hinv : (((d : ℝ)⁻¹ : ℝ) : ℂ) * (d : ℂ) = 1 := by
          rw [Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_cancel₀ hd0]
        calc V2 (x, ε) c * τk c b * star (V2 (y, ε) b)
            = ((((d : ℝ)⁻¹ : ℝ) : ℂ) * (d : ℂ)) * (V2 (x, ε) c * τk c b * star (V2 (y, ε) b)) := by rw [hinv, one_mul]
          _ = _ := by ring
      rw [hblk_eq, entropy_smul_pos (isDensity_channelOf V2 hV2 hdk_dens).1 (inv_nonneg.mpr hd_pos.le),
        (isDensity_channelOf V2 hV2 hdk_dens).2, Complex.one_re, mul_one]
      have hlogd : Real.negMulLog (d : ℝ)⁻¹ / Real.log 2 = Real.logb 2 d / (d : ℝ) := by
        simp only [Real.negMulLog, Real.log_inv, Real.logb]; field_simp [hd_pos.ne', hlog2.ne']
      rw [hlogd]
      linarith [mul_le_mul_of_nonneg_left (hsmin _ hdk_dens) (inv_nonneg.mpr hd_pos.le)]
    have hsum_blk : smin + Real.logb 2 d ≤ ∑ k : Fin d, entropy (fun x y : b2 => σa a (k, x) (k, y)) := by
      have h1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hblk_ge k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 : (d : ℝ) * ((d : ℝ)⁻¹ * smin + Real.logb 2 d / (d : ℝ)) = smin + Real.logb 2 d := by
        field_simp [hd_pos.ne']
      linarith
    linarith
  have hsum_ge : kingH1 q d + smin ≤ ∑ p : Option (Fin d) × Fin (2 * d ^ 2), w p * entropy (σ_mix p) := by
    calc kingH1 q d + smin = ∑ p : Option (Fin d) × Fin (2 * d ^ 2), w p * (kingH1 q d + smin) := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hterm_ge p) (hw0 p)
  exact hsum_ge.trans hconc

/-! ## Section 5: Minimum output entropy of `𝒟_q^{⊗ k}` and classical capacity -/

private lemma depol_pow_one_submatrix {q : ℝ} {d : ℕ} (ω : Fin 1 → Unit)
    (ρ : Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ) :
    let e : Fin d ≃ (Fin 1 → Fin d) := (Equiv.funUnique (Fin 1) (Fin d)).symm
    (((depol q d).pow 1).out ω ρ).submatrix e e =
      channelOf (krausIso (depolKraus q d)) (ρ.submatrix e e) := by
  intro e
  ext x y
  change ∑ k : Fin 1 → Option (Fin d × Fin d),
      ((isoPi fun _ : Fin 1 => krausIso (depolKraus q d)) * ρ *
        (isoPi fun _ : Fin 1 => krausIso (depolKraus q d))ᴴ) (e x, k) (e y, k) =
    ∑ k : Option (Fin d × Fin d),
      (krausIso (depolKraus q d) * ρ.submatrix e e * (krausIso (depolKraus q d))ᴴ) (x, k) (y, k)
  let eE : Option (Fin d × Fin d) ≃ (Fin 1 → Option (Fin d × Fin d)) :=
    (Equiv.funUnique (Fin 1) (Option (Fin d × Fin d))).symm
  rw [← Equiv.sum_comp eE]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  · rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [isoPi, Fin.prod_univ_one, Matrix.submatrix_apply, e, eE, Equiv.funUnique_symm_apply]
    rfl
  · simp only [Matrix.conjTranspose_apply, isoPi, Fin.prod_univ_one, e, eE, Equiv.funUnique_symm_apply]
    rfl

private lemma depol_min_entropy_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d : ℕ} (hd : 2 ≤ d)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensity ρ) :
    kingH1 q d ≤ entropy (channelOf (krausIso (depolKraus q d)) ρ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [depol_out_eq q hq0.le hq1.le ρ, hρ.2, mul_one]
  have hH := hρ.1.isHermitian
  let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  let lam : Fin d → ℝ := hH.eigenvalues
  let v : Fin d → Fin d → ℂ := fun i x => U x i
  have hlam0 : ∀ i, 0 ≤ lam i := hρ.1.eigenvalues_nonneg
  have hlam1 : ∑ i : Fin d, lam i = 1 := by
    have := congr_arg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hρ.2] at this; simpa [Complex.re_sum] using this.symm
  have hρ_sum : ρ = ∑ i : Fin d, (lam i : ℂ) • vecMulVec (v i) (star (v i)) := by
    conv_lhs => rw [herm_spectral hH]
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply, U, lam, v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hmix : ((1 - q : ℝ) : ℂ) • ρ + ((q / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      ∑ i : Fin d, (lam i : ℂ) • (((1 - q : ℝ) : ℂ) • vecMulVec (v i) (star (v i)) +
        ((q / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    rw [hρ_sum, Finset.smul_sum]
    have h1 : ((q / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        ∑ i : Fin d, (lam i : ℂ) • (((q / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hlam1, Complex.ofReal_one, one_smul]
    conv_lhs => arg 2; rw [h1]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_add, smul_comm]
  rw [hmix]
  have hpsd : ∀ i : Fin d, (((1 - q : ℝ) : ℂ) • vecMulVec (v i) (star (v i)) +
      ((q / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := fun i =>
    ((Matrix.posSemidef_vecMulVec_self_star (v i)).smul (a := ((1 - q : ℝ) : ℂ)) (by exact_mod_cast (by linarith : 0 ≤ 1 - q))).add
      ((Matrix.PosSemidef.one (n := Fin d) (R := ℂ)).smul (a := ((q / d : ℝ) : ℂ)) (by exact_mod_cast div_nonneg hq0.le (Nat.cast_nonneg d)))
  have hconc := entropy_concave lam hlam0 hlam1 _ hpsd
  have hterm : ∀ i : Fin d, entropy (((1 - q : ℝ) : ℂ) • vecMulVec (v i) (star (v i)) +
      ((q / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = kingH1 q d := fun i => by
    have hv_norm : ∑ x : Fin d, ‖v i x‖ ^ 2 = 1 := by
      have h1 := congr_fun (congr_fun (unitary_conjTranspose_mul hH.eigenvectorUnitary.2) i) i
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte] at h1
      have h2 : ∀ x : Fin d, star ((hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) x i) *
          (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) x i = ((‖v i x‖ ^ 2 : ℝ) : ℂ) := fun x => by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj, ← Complex.sq_norm]
      simp_rw [h2, ← Complex.ofReal_sum] at h1; exact Complex.ofReal_injective h1
    rw [entropy_rankOne_add_scalar (v i) hv_norm (by linarith) (div_nonneg hq0.le (Nat.cast_nonneg d))]
    simp [kingH1]
  simp_rw [hterm, ← Finset.sum_mul, hlam1, one_mul] at hconc
  exact hconc

private lemma depol_pow_min_entropy {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d : ℕ} (hd : 2 ≤ d) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (ω : Fin k → Unit) (ρ : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ),
      IsDensity ρ → (k : ℝ) * kingH1 q d ≤ entropy (((depol q d).pow k).out ω ρ) := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ ω ρ hρ
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : ((0 + 1 : ℕ) : ℝ) * kingH1 q d = kingH1 q d := by norm_num
      rw [h1]
      let e : Fin d ≃ (Fin 1 → Fin d) := (Equiv.funUnique (Fin 1) (Fin d)).symm
      rw [← entropy_submatrix e, depol_pow_one_submatrix ω ρ]
      have hρ' : IsDensity (ρ.submatrix e e) := by
        refine ⟨hρ.1.submatrix e, ?_⟩
        simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
        rw [Equiv.sum_comp e (fun x => ρ x x)]; exact hρ.2
      exact depol_min_entropy_one hq0 hq1 hd hρ'
    · have hk1 : 1 ≤ k := by omega
      let e : (Fin d × (Fin k → Fin d)) ≃ (Fin (k + 1) → Fin d) := Fin.consEquiv (fun _ => Fin d)
      let eE : (Option (Fin d × Fin d) × (Fin k → Option (Fin d × Fin d))) ≃
          (Fin (k + 1) → Option (Fin d × Fin d)) := Fin.consEquiv (fun _ => Option (Fin d × Fin d))
      let V2 : Matrix ((Fin k → Fin d) × (Fin k → Option (Fin d × Fin d))) (Fin k → Fin d) ℂ :=
        isoPi fun _ : Fin k => krausIso (depolKraus q d)
      have hsub : (((depol q d).pow (k + 1)).out ω ρ).submatrix e e =
          channelOf (isoTensor (krausIso (depolKraus q d)) V2) (ρ.submatrix e e) := by
        ext ⟨x0, xr⟩ ⟨y0, yr⟩
        change ∑ ε : Fin (k + 1) → Option (Fin d × Fin d),
            ((isoPi fun _ : Fin (k + 1) => krausIso (depolKraus q d)) * ρ *
              (isoPi fun _ : Fin (k + 1) => krausIso (depolKraus q d))ᴴ) (e (x0, xr), ε) (e (y0, yr), ε) =
          ∑ ε : Option (Fin d × Fin d) × (Fin k → Option (Fin d × Fin d)),
            (isoTensor (krausIso (depolKraus q d)) V2 * ρ.submatrix e e *
              (isoTensor (krausIso (depolKraus q d)) V2)ᴴ) ((x0, xr), ε) ((y0, yr), ε)
        rw [← Equiv.sum_comp eE, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ε0 _ => Finset.sum_congr rfl fun εr _ => ?_
        rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b0 _ => Finset.sum_congr rfl fun br _ => ?_
        congr 1
        · rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun ar _ => ?_
          simp only [isoPi, isoTensor, V2, Matrix.submatrix_apply,
            Fin.prod_univ_succ, e, eE, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
        · simp only [Matrix.conjTranspose_apply, isoPi, isoTensor, V2,
            Fin.prod_univ_succ, e, eE, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← entropy_submatrix e, hsub]
      have hτ : IsDensity (ρ.submatrix e e) := by
        refine ⟨hρ.1.submatrix e, ?_⟩
        simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
        rw [Equiv.sum_comp e (fun x => ρ x x)]; exact hρ.2
      have hV2 : IsIsometry V2 := isIsometry_isoPi fun _ => isIsometry_depolKraus q hq0.le hq1.le (by omega)
      have hsmin : ∀ σ : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ,
          IsDensity σ → (k : ℝ) * kingH1 q d ≤ entropy (channelOf V2 σ) := fun σ hσ =>
        ih hk1 (fun _ => ()) σ hσ
      have hking := king_tensor_min_entropy hq0 hq1 hd V2 hV2 ((k : ℝ) * kingH1 q d) hsmin hτ
      have hcast : ((k + 1 : ℕ) : ℝ) * kingH1 q d = kingH1 q d + (k : ℝ) * kingH1 q d := by push_cast; ring
      linarith

/-- King (2003), arXiv:quant-ph/0204172, Theorem 1: classical capacity of the depolarizing channel. -/
theorem solution {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {d : ℕ} (hd : 2 ≤ d) :
    (depol q d).capC = Real.logb 2 d -
      (Real.negMulLog (1 - q + q / d) + ((d - 1 : ℕ) : ℝ) * Real.negMulLog (q / d)) / Real.log 2 := by
  change (depol q d).capC = Real.logb 2 d - kingH1 q d
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  -- For any n, the integral over Ω = Fin n → Unit collapses to evaluating at fun _ => ()
  have hholevo_eq : ∀ (n : ℕ) {m : ℕ} (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
      ((depol q d).pow n).holevo p ρ = holevoOp (((depol q d).pow n).out (fun _ => ())) p ρ := by
    intro n m p ρ
    unfold LChannel.holevo
    have hconst : (fun ω : ((depol q d).pow n).Ω => holevoOp (((depol q d).pow n).out ω) p ρ) =
        fun _ => holevoOp (((depol q d).pow n).out (fun _ => ())) p ρ :=
      funext fun ω => by congr 1
    rw [hconst, integral_const]
    simp [Measure.real]
  -- Upper bound on chi((depol q d).pow n) for every n ≥ 1
  have hchi_le : ∀ n : ℕ, 1 ≤ n → ((depol q d).pow n).chi ≤ (n : ℝ) * (Real.logb 2 d - kingH1 q d) := by
    intro n hn
    unfold LChannel.chi
    have hne : {v | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
        IsEnsemble p ρ ∧ v = ((depol q d).pow n).holevo p ρ}.Nonempty := by
      let x0 : Fin n → Fin d := fun _ => ⟨0, by omega⟩
      let ρ0 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := vecMulVec (Pi.single x0 (1 : ℂ)) (star (Pi.single x0 (1 : ℂ)))
      have hρ0 : IsDensity ρ0 := by
        refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
        simp only [ρ0, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
        rw [Finset.sum_eq_single x0]; · simp
        · intro y _ hy; simp [hy]
        · intro hx; exact absurd (Finset.mem_univ x0) hx
      exact ⟨_, 1, fun _ => 1, fun _ => ρ0, ⟨fun _ => zero_le_one, by simp, fun _ => hρ0⟩, rfl⟩
    refine csSup_le hne ?_
    rintro v ⟨m, p, ρ, he, rfl⟩
    rw [hholevo_eq n p ρ]
    unfold holevoOp
    have hiso : IsIsometry (((depol q d).pow n).iso (fun _ => ())) :=
      isIsometry_isoPi fun _ => isIsometry_depolKraus q hq0.le hq1.le (by omega)
    have havg : IsDensity (((depol q d).pow n).out (fun _ => ()) (∑ i, (p i : ℂ) • ρ i)) :=
      isDensity_channelOf _ hiso (isDensity_ensemble_avg he)
    have hup : entropy (((depol q d).pow n).out (fun _ => ()) (∑ i, (p i : ℂ) • ρ i)) ≤ (n : ℝ) * Real.logb 2 d := by
      have hb := (entropy_bounds_of_density havg).2
      have hcard : (Fintype.card (Fin n → Fin d) : ℝ) = (d : ℝ) ^ n := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
      rw [hcard, Real.logb_pow] at hb
      exact hb
    have hlo : (n : ℝ) * kingH1 q d ≤ ∑ i, p i * entropy (((depol q d).pow n).out (fun _ => ()) (ρ i)) := by
      calc (n : ℝ) * kingH1 q d = ∑ i, p i * ((n : ℝ) * kingH1 q d) := by rw [← Finset.sum_mul, he.2.1, one_mul]
        _ ≤ ∑ i, p i * entropy (((depol q d).pow n).out (fun _ => ()) (ρ i)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (depol_pow_min_entropy hq0 hq1 hd n hn (fun _ => ()) (ρ i) (he.2.2 i)) (he.1 i)
    linarith
  -- Upper bound on capC
  have hcapC_le : (depol q d).capC ≤ Real.logb 2 d - kingH1 q d := by
    unfold LChannel.capC
    refine csSup_le ⟨_, 1, le_refl 1, rfl⟩ ?_
    rintro v ⟨n, hn, rfl⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h1 := div_le_div_of_nonneg_right (hchi_le n hn) hn_pos.le
    rwa [mul_div_cancel_left₀ _ hn_pos.ne'] at h1
  -- Lower bound on capC via uniform computational-basis ensemble at n = 1
  have hcapC_ge : Real.logb 2 d - kingH1 q d ≤ (depol q d).capC := by
    have hbddC : BddAbove {v | ∃ n : ℕ, 1 ≤ n ∧ v = ((depol q d).pow n).chi / n} := by
      refine ⟨Real.logb 2 d - kingH1 q d, ?_⟩
      rintro v ⟨n, hn, rfl⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h1 := div_le_div_of_nonneg_right (hchi_le n hn) hn_pos.le
      rwa [mul_div_cancel_left₀ _ hn_pos.ne'] at h1
    have h1_le : ((depol q d).pow 1).chi ≤ (depol q d).capC := by
      unfold LChannel.capC
      have h := le_csSup hbddC ⟨1, le_refl 1, rfl⟩
      simpa using h
    have hbdd1 : BddAbove {v | ∃ (m : ℕ) (p : Fin m → ℝ) (ρ : Fin m → Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ),
        IsEnsemble p ρ ∧ v = ((depol q d).pow 1).holevo p ρ} := by
      refine ⟨Real.logb 2 d, ?_⟩
      rintro v ⟨m, p, ρ, he, rfl⟩
      rw [hholevo_eq 1 p ρ]; unfold holevoOp
      have hiso : IsIsometry (((depol q d).pow 1).iso (fun _ => ())) :=
        isIsometry_isoPi fun _ => isIsometry_depolKraus q hq0.le hq1.le (by omega)
      have havg : entropy (((depol q d).pow 1).out (fun _ => ()) (∑ i, (p i : ℂ) • ρ i)) ≤ Real.logb 2 d := by
        have hb := (entropy_bounds_of_density (isDensity_channelOf _ hiso (isDensity_ensemble_avg he))).2
        have hcard : (Fintype.card (Fin 1 → Fin d) : ℝ) = (d : ℝ) := by simp
        rw [hcard] at hb; exact hb
      have hnn : 0 ≤ ∑ i, p i * entropy (((depol q d).pow 1).out (fun _ => ()) (ρ i)) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (he.1 i)
          (entropy_bounds_of_density (isDensity_channelOf _ hiso (he.2.2 i))).1
      linarith
    let e : Fin d ≃ (Fin 1 → Fin d) := (Equiv.funUnique (Fin 1) (Fin d)).symm
    let p : Fin d → ℝ := fun _ => (d : ℝ)⁻¹
    let ρ : Fin d → Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ :=
      fun k => vecMulVec (Pi.single (e k) (1 : ℂ)) (star (Pi.single (e k) (1 : ℂ)))
    have he : IsEnsemble p ρ := by
      refine ⟨fun _ => inv_nonneg.mpr hd_pos.le, by simp [p, hd_pos.ne'], fun k => ?_⟩
      refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
      simp only [ρ, Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
      rw [Finset.sum_eq_single (e k)]; · simp
      · intro y _ hy; simp [hy]
      · intro hk; exact absurd (Finset.mem_univ (e k)) hk
    have hholevo_val : ((depol q d).pow 1).holevo p ρ = Real.logb 2 d - kingH1 q d := by
      rw [hholevo_eq 1 p ρ]; unfold holevoOp
      have havg_sub : (∑ k : Fin d, (p k : ℂ) • ρ k).submatrix e e = (((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext x y
        simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply,
          ρ, p, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
        rw [Finset.sum_eq_single x]
        · by_cases hxy : x = y
          · subst hxy; simp
          · simp [hxy, Ne.symm hxy]
        · intro k _ hk; simp [Pi.single_apply, Ne.symm hk]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      have hH_avg : entropy (((depol q d).pow 1).out (fun _ => ()) (∑ k : Fin d, (p k : ℂ) • ρ k)) = Real.logb 2 d := by
        rw [← entropy_submatrix e, depol_pow_one_submatrix, havg_sub, depol_out_eq q hq0.le hq1.le]
        have htr : Matrix.trace ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
          rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, Complex.ofReal_inv,
            Complex.ofReal_natCast, inv_mul_cancel₀ hd0]
        rw [htr, mul_one]
        have heq1 : ((1 - q : ℝ) : ℂ) • ((((d : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) +
            ((q / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
            (1 : Matrix (Fin d) (Fin d) ℂ) * Matrix.diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) *
              (1 : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
          ext x y; by_cases hxy : x = y
          · subst hxy
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
              Matrix.conjTranspose_one, Matrix.one_mul, Matrix.diagonal_apply]
            push_cast; field_simp [hd0]; ring
          · simp [hxy]
        rw [heq1, entropy_conj_diag 1 (by simp)]
        unfold shannon Real.negMulLog Real.logb
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_inv]
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        field_simp [hd_pos.ne', hlog2.ne']
      have hH_each : ∀ k : Fin d, entropy (((depol q d).pow 1).out (fun _ => ()) (ρ k)) = kingH1 q d := fun k => by
        have hsubk : (ρ k).submatrix e e = vecMulVec (Pi.single k (1 : ℂ)) (star (Pi.single k (1 : ℂ))) := by
          ext x y; simp [ρ, vecMulVec_apply, Pi.single_apply]
        rw [← entropy_submatrix e, depol_pow_one_submatrix, hsubk, depol_out_eq q hq0.le hq1.le]
        have htr : Matrix.trace (vecMulVec (Pi.single k (1 : ℂ)) (star (Pi.single k (1 : ℂ)))) = 1 := by
          simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
          rw [Finset.sum_eq_single k]; · simp
          · intro y _ hy; simp [hy]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [htr, mul_one]
        have hnorm : ∑ x : Fin d, ‖(Pi.single k (1 : ℂ) : Fin d → ℂ) x‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single k]; · simp
          · intro x _ hx; simp [hx]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        rw [entropy_rankOne_add_scalar _ hnorm (by linarith) (div_nonneg hq0.le (Nat.cast_nonneg d))]
        simp [kingH1]
      rw [hH_avg]
      simp_rw [hH_each, ← Finset.sum_mul, he.2.1, one_mul]
    have hval_le : Real.logb 2 d - kingH1 q d ≤ ((depol q d).pow 1).chi := by
      unfold LChannel.chi
      exact hholevo_val ▸ le_csSup hbdd1 ⟨d, p, ρ, he, rfl⟩
    exact hval_le.trans h1_le
  exact le_antisymm hcapC_le hcapC_ge
