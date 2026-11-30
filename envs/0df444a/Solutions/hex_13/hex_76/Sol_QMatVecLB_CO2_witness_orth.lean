-- Prove2me | solution 1 for QMatVecLB.CO2.witness_orth
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:46.576692+00:00
-- url     : https://prove2.me/submissions/813ee15c-9803-45f6-ac97-417e7ceee453

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core
open MeasureTheory ProbabilityTheory
noncomputable section
namespace QMatVecLB.CO2.Core
abbrev gvec (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
end QMatVecLB.CO2.Core
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt Polynomial
open scoped BigOperators Matrix
noncomputable section
namespace QMatVecLB.CO2.Core
theorem lagL_add (p q : ℝ[X]) : lagL (p + q) = lagL p + lagL q := by
  unfold lagL
  exact sum_add_index p q _ (fun i => by simp) (fun a b c => by ring)
theorem lagL_smul (c : ℝ) (p : ℝ[X]) : lagL (c • p) = c * lagL p := by
  unfold lagL
  rw [sum_smul_index p c _ (fun i => by simp), Polynomial.sum_def, Polynomial.sum_def,
    Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)
theorem lagL_neg (p : ℝ[X]) : lagL (-p) = -lagL p := by
  have := lagL_smul (-1) p
  simpa using this
theorem lagL_sub (p q : ℝ[X]) : lagL (p - q) = lagL p - lagL q := by
  rw [sub_eq_add_neg, lagL_add, lagL_neg, sub_eq_add_neg]
theorem lagL_eq_sum (p : ℝ[X]) (N : ℕ) (hN : p.natDegree < N) :
    lagL p = ∑ m ∈ Finset.range N, (m.factorial : ℝ) * p.coeff m := by
  unfold lagL
  exact sum_over_range' p (fun n => by simp) N hN
theorem lagL_sub_derivative (p : ℝ[X]) : lagL p - lagL (derivative p) = p.coeff 0 := by
  set N := p.natDegree + 1
  have h1 := lagL_eq_sum p (N + 1) (by omega)
  have h2 := lagL_eq_sum (derivative p) N (by
    have := natDegree_derivative_le p; omega)
  rw [h1, h2, Finset.sum_range_succ']
  simp only [coeff_derivative, Nat.factorial_zero, Nat.cast_one, one_mul]
  have : ∀ m ∈ Finset.range N, ((m + 1).factorial : ℝ) * p.coeff (m + 1) -
      (m.factorial : ℝ) * (p.coeff (m + 1) * ((m : ℝ) + 1)) = 0 := by
    intro m _; rw [Nat.factorial_succ]; push_cast; ring
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib, Finset.sum_eq_zero this, zero_add]
theorem cA_det_add_vecMulVec_field {K : Type*} [Field K] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) K) (h : M.det ≠ 0) (u v : Fin d → K) :
    (M + Matrix.vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  have e : (1 + Matrix.replicateRow Unit v * M⁻¹ * Matrix.replicateCol Unit u).det =
      1 + v ⬝ᵥ (M⁻¹ *ᵥ u) := by
    rw [Matrix.det_unique]
    simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.replicateRow_apply,
      Matrix.replicateCol_apply, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; simp only [mul_assoc]
  rw [Matrix.vecMulVec_eq (ι := Unit),
    Matrix.det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr h), e,
    Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  field_simp
theorem cA_map_lhs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (u v : Fin d → R) :
    f (M + Matrix.vecMulVec u v).det = (f.mapMatrix M + Matrix.vecMulVec (f ∘ u) (f ∘ v)).det := by
  rw [RingHom.map_det]; congr 1; ext i j; simp [Matrix.vecMulVec_apply]
theorem cA_map_rhs {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (u v : Fin d → R) :
    f (M.det + v ⬝ᵥ (M.adjugate *ᵥ u)) =
      (f.mapMatrix M).det + (f ∘ v) ⬝ᵥ ((f.mapMatrix M).adjugate *ᵥ (f ∘ u)) := by
  rw [map_add, RingHom.map_det, RingHom.map_dotProduct, ← RingHom.map_adjugate]
  congr 2; ext i; simp only [Function.comp_apply, RingHom.map_mulVec]; rfl
theorem cA_det_add_vecMulVec_ne {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (h : M.det ≠ 0) (u v : Fin d → R) :
    (M + Matrix.vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  let f : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  apply hf
  have hM : (f.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]; exact (map_ne_zero_iff f hf).mpr h
  rw [cA_map_lhs, cA_map_rhs]
  exact cA_det_add_vecMulVec_field (f.mapMatrix M) hM (f ∘ u) (f ∘ v)
theorem det_add_vecMulVec {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) R) (u v : Fin d → R) :
    (M + Matrix.vecMulVec u v).det = M.det + v ⬝ᵥ (M.adjugate *ᵥ u) := by
  let M' : Matrix (Fin d) (Fin d) R[X] := Matrix.charmatrix (-M)
  have hM' : M'.det ≠ 0 := (Matrix.charpoly_monic (-M)).ne_zero
  have key := cA_det_add_vecMulVec_ne M' hM' (fun i => C (u i)) (fun i => C (v i))
  let ev : R[X] →+* R := Polynomial.evalRingHom 0
  have hmap : ev.mapMatrix M' = M := by
    ext i j
    simp [M', ev, Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp
  have := congrArg ev key
  rw [cA_map_lhs, cA_map_rhs, hmap] at this
  have hu : (ev ∘ fun i => C (u i)) = u := by funext i; simp [ev]
  have hv : (ev ∘ fun i => C (v i)) = v := by funext i; simp [ev]
  rw [hu, hv] at this
  exact this
theorem cA_jacobi_term {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (σ : Equiv.Perm (Fin d))
    (i : Fin d) :
    ∏ j, (Matrix.charmatrix S).updateRow i (Pi.single i 1) (σ j) j =
      (∏ j ∈ Finset.univ.erase i, Matrix.charmatrix S (σ j) j) *
        derivative (Matrix.charmatrix S (σ i) i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  by_cases hσ : σ i = i
  · have h1 : derivative (Matrix.charmatrix S (σ i) i) = 1 := by
      rw [hσ, Matrix.charmatrix_apply_eq]; simp
    rw [h1, mul_one, hσ, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
    refine Finset.prod_congr rfl (fun j hj => ?_)
    have hj' : σ j ≠ i := by
      intro h; apply (Finset.mem_erase.mp hj).1; exact σ.injective (h.trans hσ.symm)
    rw [Matrix.updateRow_ne hj']
  · have h1 : derivative (Matrix.charmatrix S (σ i) i) = 0 := by
      rw [Matrix.charmatrix_apply_ne _ _ _ hσ]; simp
    rw [h1, mul_zero]
    have hj0 : σ.symm i ∈ Finset.univ.erase i := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h; apply hσ; conv_lhs => rw [← h]; simp
    rw [Finset.prod_eq_zero hj0, mul_zero]
    rw [Equiv.apply_symm_apply, Matrix.updateRow_self, Pi.single_eq_of_ne]
    exact (Finset.mem_erase.mp hj0).1
theorem trace_adjugate_charmatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (Matrix.charmatrix S).adjugate.trace = derivative S.charpoly := by
  rw [Matrix.charpoly, Matrix.det_apply, derivative_sum]
  simp only [Matrix.trace, Matrix.diag, Matrix.adjugate_apply, Matrix.det_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  rw [Units.smul_def, map_zsmul, derivative_prod_finset, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Units.smul_def, cA_jacobi_term]
theorem cA_memLp_coord {d : ℕ} (j : Fin d) (p : ENNReal) (hp : p ≠ ⊤) :
    MemLp (fun a : Fin d → ℝ => a j) p (gvec d) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) p hp).comp_measurePreserving
    (measurePreserving_eval (μ := fun _ : Fin d => gaussianReal 0 1) j)
  exact h
theorem cA_integrable_coord_mul {d : ℕ} (j k : Fin d) :
    Integrable (fun a : Fin d → ℝ => a j * a k) (gvec d) :=
  (cA_memLp_coord j 2 (by simp)).integrable_mul (cA_memLp_coord k 2 (by simp))
theorem cA_integral_sq_gaussian : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h
theorem cA_integral_coord_mul {d : ℕ} (j k : Fin d) :
    ∫ a, a j * a k ∂(gvec d) = if j = k then 1 else 0 := by
  have hprod : (fun a : Fin d → ℝ => a j * a k) = fun a =>
      ∏ i, ((if i = j then a i else 1) * (if i = k then a i else 1)) := by
    funext a; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']; simp
  rw [hprod]
  have := integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun i (x : ℝ) => (if i = j then x else 1) * (if i = k then x else 1))
    (μ := fun _ : Fin d => gaussianReal 0 1)
  rw [this]
  split_ifs with hjk
  · subst hjk
    rw [Finset.prod_eq_single j]
    · simp only [if_true]; rw [← cA_integral_sq_gaussian]; congr 1; funext x; ring
    · intro i _ hi; simp [hi]
    · simp
  · apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hjk, integral_id_gaussianReal]
theorem cA_charmatrix_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ) :
    Matrix.charmatrix (S + Matrix.vecMulVec a a) =
      Matrix.charmatrix S + Matrix.vecMulVec (fun i => -C (a i)) (fun i => C (a i)) := by
  ext i j
  simp only [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, map_add,
    map_mul]
  ring
theorem cA_charpoly_coeff_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (a : Fin d → ℝ)
    (m : ℕ) :
    (S + Matrix.vecMulVec a a).charpoly.coeff m = S.charpoly.coeff m -
      ∑ j, ∑ k, a j * a k * ((Matrix.charmatrix S).adjugate j k).coeff m := by
  rw [Matrix.charpoly, cA_charmatrix_rankOne, det_add_vecMulVec, ← Matrix.charpoly]
  simp only [dotProduct, Matrix.mulVec, coeff_add, finset_sum_coeff, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [show C (a j) * ((Matrix.charmatrix S).adjugate j k * -C (a k)) =
      C (-(a j * a k)) * (Matrix.charmatrix S).adjugate j k by simp only [map_neg, map_mul]; ring,
    coeff_C_mul]
  ring
theorem integrable_charpoly_coeff_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    Integrable (fun a : Fin d → ℝ => (S + Matrix.vecMulVec a a).charpoly.coeff m) (gvec d) := by
  simp_rw [cA_charpoly_coeff_rankOne]
  refine (integrable_const _).sub (integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun k _ => (cA_integrable_coord_mul j k).mul_const _)
theorem integral_charpoly_coeff_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    ∫ a, (S + Matrix.vecMulVec a a).charpoly.coeff m ∂(gvec d) =
      (S.charpoly - derivative S.charpoly).coeff m := by
  simp_rw [cA_charpoly_coeff_rankOne]
  rw [integral_sub (integrable_const _) (integrable_finset_sum _ fun j _ =>
    integrable_finset_sum _ fun k _ => (cA_integrable_coord_mul j k).mul_const _),
    integral_const, integral_finset_sum _ (fun j _ =>
    integrable_finset_sum _ fun k _ => (cA_integrable_coord_mul j k).mul_const _)]
  simp_rw [integral_finset_sum _ (fun k _ => (cA_integrable_coord_mul _ k).mul_const _),
    integral_mul_const, cA_integral_coord_mul]
  rw [coeff_sub, ← trace_adjugate_charmatrix]
  simp [Matrix.trace, finset_sum_coeff]
theorem integral_lagL_rankOne {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun a : Fin d → ℝ => lagL (S + Matrix.vecMulVec a a).charpoly) (gvec d) ∧
    ∫ a, lagL (S + Matrix.vecMulVec a a).charpoly ∂(gvec d) = S.charpoly.coeff 0 := by
  have hdeg : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.charpoly.natDegree < d + 1 := by
    intro M; rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  have hL : ∀ a : Fin d → ℝ, lagL (S + Matrix.vecMulVec a a).charpoly =
      ∑ m ∈ Finset.range (d + 1), (m.factorial : ℝ) *
        (S + Matrix.vecMulVec a a).charpoly.coeff m := fun a => lagL_eq_sum _ _ (hdeg _)
  simp_rw [hL]
  refine ⟨integrable_finset_sum _ fun m _ =>
    (integrable_charpoly_coeff_rankOne S m).const_mul _, ?_⟩
  rw [integral_finset_sum _ fun m _ => (integrable_charpoly_coeff_rankOne S m).const_mul _]
  simp_rw [integral_const_mul, integral_charpoly_coeff_rankOne]
  rw [← lagL_eq_sum, lagL_sub, lagL_sub_derivative]
  have h1 := hdeg S
  have h2 := natDegree_derivative_le S.charpoly
  exact lt_of_le_of_lt (natDegree_sub_le _ _) (by omega)
theorem witness_mul_left {n : ℕ} (H A : RMat n) (hH : Hᵀ * H = 1) :
    witness (H * A) = witness A := by
  unfold witness
  rw [Matrix.transpose_mul, show Aᵀ * Hᵀ * (H * A) = Aᵀ * (Hᵀ * H) * A by
    simp only [Matrix.mul_assoc], hH, Matrix.mul_one]
theorem witness_transpose {n : ℕ} (A : RMat n) : witness Aᵀ = witness A := by
  unfold witness
  rw [Matrix.transpose_transpose, Matrix.charpoly_mul_comm]
theorem cA_gram_updateRow {n : ℕ} (A : RMat n) (i : Fin n) (a : Fin n → ℝ) :
    (Matrix.updateRow A i a)ᵀ * Matrix.updateRow A i a =
      (Matrix.updateRow A i 0)ᵀ * Matrix.updateRow A i 0 + Matrix.vecMulVec a a := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, Matrix.updateRow_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [if_true, Pi.zero_apply, mul_zero, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun l hl => ?_)
  simp only [if_neg (Finset.ne_of_mem_erase hl)]
theorem integral_witness_updateRow {n : ℕ} (A : RMat n) (i : Fin n) :
    Integrable (fun a => witness (Matrix.updateRow A i a)) (gvec n) ∧
    ∫ a, witness (Matrix.updateRow A i a) ∂gvec n = 0 := by
  set S := (Matrix.updateRow A i 0)ᵀ * Matrix.updateRow A i 0
  have hw : ∀ a, witness (Matrix.updateRow A i a) =
      (-1 : ℝ) ^ n * lagL (S + Matrix.vecMulVec a a).charpoly := by
    intro a; unfold witness; rw [cA_gram_updateRow]
  simp_rw [hw]
  obtain ⟨hint, hval⟩ := integral_lagL_rankOne S
  refine ⟨hint.const_mul _, ?_⟩
  rw [integral_const_mul, hval]
  have hdet : S.det = 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_eq_zero_of_row_eq_zero (A := Matrix.updateRow A i 0) i (fun j => by simp),
      mul_zero]
  have h := Matrix.det_eq_sign_charpoly_coeff S
  rw [hdet] at h
  have h2 : S.charpoly.coeff 0 = 0 := by
    rcases mul_eq_zero.mp h.symm with h3 | h3
    · exact absurd h3 (pow_ne_zero _ (by norm_num))
    · exact h3
  rw [h2, mul_zero]
theorem cA_memLp_entry {n : ℕ} (i j : Fin n) (q : ENNReal) (hq : q ≠ ⊤) :
    MemLp (fun A : RMat n => A i j) q (gaussMat n) := by
  have hmp : MeasurePreserving (fun A : RMat n => A i j) (gaussMat n) (gaussianReal 0 1) :=
    (measurePreserving_eval (μ := fun _ : Fin n => gaussianReal 0 1) j).comp
      (measurePreserving_eval (μ := fun _ : Fin n => Measure.pi fun _ : Fin n => gaussianReal 0 1) i)
  exact (memLp_id_gaussianReal' (μ := 0) (v := 1) q hq).comp_measurePreserving hmp
theorem cA_memLp_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : ∀ q : ENNReal, q ≠ ⊤ → MemLp f q μ) (hg : ∀ q : ENNReal, q ≠ ⊤ → MemLp g q μ) :
    ∀ q : ENNReal, q ≠ ⊤ → MemLp (fun x => f x * g x) q μ := by
  intro q hq
  have h2 : (2 : ENNReal) * q ≠ ⊤ := ENNReal.mul_ne_top (by simp) hq
  have : ENNReal.HolderTriple (2 * q) (2 * q) q := ⟨by
    rw [ENNReal.mul_inv (Or.inr hq) (Or.inl (by simp)), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  exact (hg (2 * q) h2).mul' (hf (2 * q) h2)
theorem cA_memLp_prod {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ι : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, ∀ q : ENNReal, q ≠ ⊤ → MemLp (f i) q μ) :
    ∀ q : ENNReal, q ≠ ⊤ → MemLp (fun x => ∏ i ∈ s, f i x) q μ := by
  classical
  induction s using Finset.induction_on with
  | empty => intro q _; simpa using memLp_const (1 : ℝ)
  | insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact cA_memLp_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
theorem cA_memLp_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : ∀ q : ENNReal, q ≠ ⊤ → MemLp f q μ) (k : ℕ) :
    ∀ q : ENNReal, q ≠ ⊤ → MemLp (fun x => f x ^ k) q μ := by
  induction k with
  | zero => intro q _; simpa using memLp_const (1 : ℝ)
  | succ k ih =>
    simp only [pow_succ]
    exact cA_memLp_mul ih hf
theorem memLp_mvPolynomial {n : ℕ} (P : MvPolynomial (Fin n × Fin n) ℝ) (p : ENNReal)
    (hp : p ≠ ⊤) :
    MemLp (fun A : RMat n => MvPolynomial.eval (fun ij => A ij.1 ij.2) P) p (gaussMat n) := by
  simp_rw [MvPolynomial.eval_eq']
  refine memLp_finsetSum _ (fun s _ => ?_)
  refine MemLp.const_mul ?_ _
  exact cA_memLp_prod _ _ (fun ij _ => cA_memLp_pow (fun q hq => cA_memLp_entry ij.1 ij.2 q hq) _)
    p hp
theorem cA_witness_eq_eval (n : ℕ) : ∃ Q : MvPolynomial (Fin n × Fin n) ℝ,
    ∀ A : RMat n, witness A = MvPolynomial.eval (fun ij => A ij.1 ij.2) Q := by
  set X := Matrix.mvPolynomialX (Fin n) (Fin n) ℝ
  refine ⟨MvPolynomial.C ((-1 : ℝ) ^ n) * ∑ m ∈ Finset.range (n + 1),
    MvPolynomial.C (m.factorial : ℝ) * (Xᵀ * X).charpoly.coeff m, fun A => ?_⟩
  set ev := MvPolynomial.eval (fun ij : Fin n × Fin n => A ij.1 ij.2)
  have hmap : (Xᵀ * X).map ev = Aᵀ * A := by
    ext i j
    simp [ev, X, Matrix.map_apply, Matrix.mul_apply, Matrix.mvPolynomialX_apply]
  have hdeg : (Aᵀ * A).charpoly.natDegree < n + 1 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
  unfold witness
  rw [lagL_eq_sum _ (n + 1) hdeg, ← hmap, Matrix.charpoly_map]
  simp only [coeff_map, map_mul, map_sum, ev, MvPolynomial.eval_C]
theorem continuous_witness (n : ℕ) : Continuous (fun A : RMat n => witness A) := by
  obtain ⟨Q, hQ⟩ := cA_witness_eq_eval n
  simp_rw [hQ]
  exact (MvPolynomial.continuous_eval Q).comp
    (continuous_pi fun ij => (continuous_apply ij.2).comp (continuous_apply ij.1))
theorem memLp_witness (n : ℕ) (p : ENNReal) (hp : p ≠ ⊤) :
    MemLp (fun A : RMat n => witness A) p (gaussMat n) := by
  obtain ⟨Q, hQ⟩ := cA_witness_eq_eval n
  simp_rw [hQ]
  exact memLp_mvPolynomial Q p hp
end QMatVecLB.CO2.Core
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
noncomputable section
namespace QMatVecLB.CO2.Core
theorem cb_orth_norm_sq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) (v : Fin d → ℝ) :
    (H *ᵥ v) ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hH,
    Matrix.one_mulVec, dotProduct_comm]
def cbOrthLIE {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  { toLinearEquiv := LinearEquiv.ofLinear (Matrix.toEuclideanLin H) (Matrix.toEuclideanLin Hᵀ)
      (by
        have hH' : H * Hᵀ = 1 := mul_eq_one_comm.mp hH
        ext v i; simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec, hH'])
      (by ext v i; simp [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec, hH])
    norm_map' := by
      intro v
      have h := cb_orth_norm_sq H hH (WithLp.ofLp v)
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simpa [Matrix.toEuclideanLin_apply, dotProduct, sq] using h }
theorem gvec_map_mulVec {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (hH : Hᵀ * H = 1) :
    (gvec d).map (fun a => H *ᵥ a) = gvec d := by
  have h0 : (gvec d).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    map_pi_eq_stdGaussian
  have key : (fun a => H *ᵥ a) =
      (WithLp.ofLp ∘ (cbOrthLIE H hH) ∘ (WithLp.toLp 2) : (Fin d → ℝ) → (Fin d → ℝ)) := by
    ext a i; simp [cbOrthLIE, Matrix.toEuclideanLin_apply]
  have hm1 : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) := by fun_prop
  have hm2 : Measurable (cbOrthLIE H hH) := (cbOrthLIE H hH).continuous.measurable
  have hm3 : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) := by fun_prop
  calc (gvec d).map (fun a => H *ᵥ a)
      = (((gvec d).map (WithLp.toLp 2)).map (cbOrthLIE H hH)).map WithLp.ofLp := by
        rw [Measure.map_map hm2 hm1, Measure.map_map hm3 (hm2.comp hm1), key]
    _ = (stdGaussian (EuclideanSpace ℝ (Fin d))).map WithLp.ofLp := by
        rw [h0, stdGaussian_map]
    _ = gvec d := by
        rw [← h0, Measure.map_map hm3 hm1]
        have : (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin d → ℝ) → (Fin d → ℝ)) = id := by
          ext; rfl
        rw [this, Measure.map_id]
abbrev cbGpair (n : ℕ) : Measure (Fin n × Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n × Fin n => gaussianReal 0 1)
abbrev cbGmat (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => gaussianReal 0 1))
theorem cbGmat_eq_map_curry (n : ℕ) :
    cbGmat n = (cbGpair n).map (MeasurableEquiv.curry (Fin n) (Fin n) ℝ) := by
  have h := Measure.infinitePi_map_curry (fun (_ : Fin n) (_ : Fin n) => gaussianReal (0 : ℝ) 1)
  simp only [Measure.infinitePi_eq_pi] at h
  rw [h]
theorem cbGmat_map_transpose (n : ℕ) :
    (cbGmat n).map (fun A : Fin n → Fin n → ℝ => fun i j => A j i) = cbGmat n := by
  set e := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℝ) (Equiv.prodComm (Fin n) (Fin n))
  have hswap : ∀ x : Fin n × Fin n → ℝ, e x = fun p => x p.swap := by
    intro x; ext ⟨i, j⟩
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n × Fin n => ℝ)
      (Equiv.prodComm (Fin n) (Fin n)) x (j, i)
    simpa [e] using this
  have hpres : (cbGpair n).map e = cbGpair n :=
    (measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => gaussianReal 0 1)
      (Equiv.prodComm (Fin n) (Fin n))).map_eq
  have hc : Measurable (MeasurableEquiv.curry (Fin n) (Fin n) ℝ) :=
    (MeasurableEquiv.curry (Fin n) (Fin n) ℝ).measurable
  have ht' : Measurable (fun A : Fin n → Fin n → ℝ => fun i j => A j i) := by fun_prop
  rw [cbGmat_eq_map_curry, Measure.map_map ht' hc]
  conv_rhs => rw [← hpres, Measure.map_map hc e.measurable]
  congr 1
theorem gaussMat_map_transpose (n : ℕ) :
    (gaussMat n).map (fun A : RMat n => Aᵀ) = gaussMat n :=
  cbGmat_map_transpose n
theorem cbGmat_eq_pi_gvec (n : ℕ) : cbGmat n = Measure.pi (fun _ : Fin n => gvec n) := rfl
theorem cbGmat_map_rowsMulVec {n : ℕ} (H : RMat n) (hH : Hᵀ * H = 1) :
    (cbGmat n).map (fun B : Fin n → Fin n → ℝ => fun j => H *ᵥ B j) = cbGmat n := by
  have : ∀ _ : Fin n, SigmaFinite ((gvec n).map (fun a => H *ᵥ a)) := by
    intro _; rw [gvec_map_mulVec H hH]; infer_instance
  rw [cbGmat_eq_pi_gvec, Measure.pi_map_pi (fun _ => by fun_prop)]
  simp_rw [gvec_map_mulVec H hH]
theorem gaussMat_map_mul_left {n : ℕ} (H : RMat n) (hH : Hᵀ * H = 1) :
    (gaussMat n).map (fun A : RMat n => H * A) = gaussMat n := by
  change @Measure.map (Fin n → Fin n → ℝ) (Fin n → Fin n → ℝ) _ _
    (fun A : Fin n → Fin n → ℝ => fun i j => ∑ k, H i k * A k j) (cbGmat n) = cbGmat n
  have hT : Measurable (fun A : Fin n → Fin n → ℝ => fun i j => A j i) := by fun_prop
  have hR : Measurable (fun B : Fin n → Fin n → ℝ => fun j => H *ᵥ B j) := by
    apply measurable_pi_lambda; intro j
    exact (Continuous.measurable (by fun_prop : Continuous (fun a : Fin n → ℝ => H *ᵥ a))).comp
      (measurable_pi_apply j)
  have hfac : (fun A : Fin n → Fin n → ℝ => fun i j => ∑ k, H i k * A k j) =
      (fun A : Fin n → Fin n → ℝ => fun i j => A j i) ∘
        (fun B : Fin n → Fin n → ℝ => fun j => H *ᵥ B j) ∘
          (fun A : Fin n → Fin n → ℝ => fun i j => A j i) := by
    ext A i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hfac, ← Measure.map_map hT (hR.comp hT), ← Measure.map_map hR hT, cbGmat_map_transpose,
    cbGmat_map_rowsMulVec H hH, cbGmat_map_transpose]
theorem integral_gaussMat_row {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (i : Fin (m + 1)) (F : RMat (m + 1) → E)
    (hF : Integrable F (gaussMat (m + 1))) :
    ∫ A, F A ∂gaussMat (m + 1) =
      ∫ A, (∫ a, F (Matrix.updateRow A i a) ∂gvec (m + 1)) ∂gaussMat (m + 1) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Fin (m + 1) → ℝ) i
  have hmp : MeasurePreserving e (cbGmat (m + 1))
      ((gvec (m + 1)).prod (Measure.pi fun _ : Fin m => gvec (m + 1))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gvec (m + 1)) i
  have hsymm := hmp.symm
  have hes : ∀ (a : Fin (m + 1) → ℝ) (R : Fin m → Fin (m + 1) → ℝ),
      e.symm (a, R) = Fin.insertNth i a R := fun a R => rfl
  have hupd : ∀ (b a : Fin (m + 1) → ℝ) (R : Fin m → Fin (m + 1) → ℝ),
      Matrix.updateRow ((e.symm (b, R) : Fin (m + 1) → Fin (m + 1) → ℝ) : RMat (m + 1)) i a =
        (e.symm (a, R) : Fin (m + 1) → Fin (m + 1) → ℝ) := by
    intro b a R
    rw [hes, hes]
    exact Fin.update_insertNth (α := fun _ => Fin (m + 1) → ℝ) i b a R
  change ∫ A, F A ∂(cbGmat (m + 1)) = ∫ A, (∫ a, F (Matrix.updateRow A i a) ∂gvec (m + 1)) ∂(cbGmat (m + 1))
  rw [← hsymm.integral_comp' (g := F),
    ← hsymm.integral_comp' (g := fun A => ∫ a, F (Matrix.updateRow A i a) ∂gvec (m + 1))]
  have hint : Integrable (fun p => F (e.symm p))
      ((gvec (m + 1)).prod (Measure.pi fun _ : Fin m => gvec (m + 1))) := by
    have := (hsymm.integrable_comp_emb e.symm.measurableEmbedding (g := F)).mpr hF
    exact this
  rw [integral_prod_symm _ hint]
  simp_rw [hupd]
  rw [integral_fun_snd (fun R => ∫ a, F (e.symm (a, R)) ∂gvec (m + 1))]
  simp
end QMatVecLB.CO2.Core
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false
noncomputable section
namespace QMatVecLB.CO2.ORTH
open QMatVecLB.CO2 QMatVecLB.CO2.Core
theorem one_sub_e0_mul {m : ℕ} (X : RMat (m + 1)) :
    (1 - Matrix.vecMulVec (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) (Pi.single 0 1)) * X =
      Matrix.updateRow X 0 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.updateRow_apply]
  · simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.updateRow_apply, hi]
theorem exists_orth_e0 {m : ℕ} (ν : Fin (m + 1) → ℝ) (hν : ∑ i, ν i ^ 2 = 1) :
    ∃ H : RMat (m + 1), Hᵀ * H = 1 ∧ H *ᵥ Pi.single 0 1 = ν := by
  set e : Fin (m + 1) → ℝ := Pi.single 0 1 with he
  by_cases hne : ν = e
  · exact ⟨1, by simp, by simp [hne]⟩
  set w : Fin (m + 1) → ℝ := ν - e with hw
  set s : ℝ := w ⬝ᵥ w with hs
  have hw0 : w ≠ 0 := by
    intro h; apply hne; rw [hw] at h; exact sub_eq_zero.mp h
  have hs0 : s ≠ 0 := by
    intro h; apply hw0; exact dotProduct_self_eq_zero.mp h
  have hνν : ν ⬝ᵥ ν = 1 := by
    rw [← hν]; simp [dotProduct, pow_two]
  have hνe : ν ⬝ᵥ e = ν 0 := by simp [he, dotProduct, Pi.single_apply]
  have hee : e ⬝ᵥ e = 1 := by simp [he, dotProduct, Pi.single_apply]
  have hs_eq : s = 2 - 2 * ν 0 := by
    rw [hs, hw, sub_dotProduct, dotProduct_sub, dotProduct_sub, hνν, hνe,
      dotProduct_comm e ν, hνe, hee]; ring
  have hwe : w ⬝ᵥ e = ν 0 - 1 := by
    rw [hw, sub_dotProduct, hνe, hee]
  set c : ℝ := 2 / s with hc
  refine ⟨1 - c • Matrix.vecMulVec w w, ?_, ?_⟩
  · have hT : (1 - c • Matrix.vecMulVec w w)ᵀ = 1 - c • Matrix.vecMulVec w w := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_vecMulVec]
    rw [hT]
    have hPP : Matrix.vecMulVec w w * Matrix.vecMulVec w w = s • Matrix.vecMulVec w w := by
      rw [Matrix.vecMulVec_mul_vecMulVec]
      ext i j; simp [Matrix.vecMulVec_apply, hs]; ring
    have hc2 : c * c * s = 2 * c := by
      rw [hc]; field_simp
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hPP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (Matrix.vecMulVec w w i j) * hc2
  · ext i
    have hsν : s = -2 * (ν 0 - 1) := by rw [hs_eq]; ring
    have hν1 : ν 0 - 1 ≠ 0 := by
      intro h; apply hs0; rw [hsν, h]; ring
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    have hmv : (Matrix.vecMulVec w w *ᵥ e) i = w i * (w ⬝ᵥ e) := by
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum, mul_assoc]
    rw [hmv, hwe, hc, hsν]
    have : 2 / (-2 * (ν 0 - 1)) * (w i * (ν 0 - 1)) = - w i := by
      field_simp
    rw [this, hw]; simp
theorem intertwine {m : ℕ} (ν : Fin (m + 1) → ℝ) (H : RMat (m + 1)) (hH : Hᵀ * H = 1)
    (hHe : H *ᵥ Pi.single 0 1 = ν) :
    (1 - Matrix.vecMulVec ν ν) * H =
      H * (1 - Matrix.vecMulVec (Pi.single (0 : Fin (m + 1)) (1 : ℝ)) (Pi.single 0 1)) := by
  have hνH : ν ᵥ* H = Pi.single 0 1 := by
    rw [← Matrix.mulVec_transpose, ← hHe, Matrix.mulVec_mulVec, hH, Matrix.one_mulVec]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.vecMulVec_mul,
    Matrix.mul_vecMulVec, hνH, hHe]
theorem meas_mul_left {n : ℕ} (H : RMat n) : Measurable (fun A : RMat n => H * A) := by
  change Measurable (fun A : Fin n → Fin n → ℝ => fun i j => ∑ k, H i k * A k j)
  exact (by fun_prop : Continuous (fun A : Fin n → Fin n → ℝ => fun i j => ∑ k, H i k * A k j)).measurable
theorem witness_orth_succ {m : ℕ} (ν : Fin (m + 1) → ℝ) (hν : ∑ i, ν i ^ 2 = 1)
    (T : RMat (m + 1) → ℂ) (hT : Measurable T) (hTb : ∃ C : ℝ, ∀ A, ‖T A‖ ≤ C)
    (hTinv : ∀ A, T A = T ((1 - Matrix.vecMulVec ν ν) * A)) :
    ∫ A, (witness A : ℂ) * T A ∂gaussMat (m + 1) = 0 := by
  obtain ⟨C, hC⟩ := hTb
  obtain ⟨H, hH, hHe⟩ := exists_orth_e0 ν hν
  have hq : Integrable (fun A : RMat (m + 1) => witness A) (gaussMat (m + 1)) :=
    (memLp_witness (m + 1) 1 ENNReal.one_ne_top).integrable le_rfl
  have hqC : Integrable (fun A : RMat (m + 1) => (witness A : ℂ)) (gaussMat (m + 1)) :=
    hq.ofReal
  have hsm : AEStronglyMeasurable (fun A : RMat (m + 1) => (witness A : ℂ) * T A)
      (gaussMat (m + 1)) :=
    hqC.aestronglyMeasurable.mul hT.aestronglyMeasurable
  have hmapH := gaussMat_map_mul_left H hH
  have hTH : ∀ (B : RMat (m + 1)) (a : Fin (m + 1) → ℝ),
      T (H * Matrix.updateRow B 0 a) = T (H * B) := by
    have key : ∀ X : RMat (m + 1), T (H * X) = T (H * Matrix.updateRow X 0 0) := by
      intro X
      rw [hTinv (H * X), ← Matrix.mul_assoc, intertwine ν H hH hHe, Matrix.mul_assoc,
        one_sub_e0_mul]
    intro B a
    rw [key (Matrix.updateRow B 0 a), key B, Matrix.updateRow_idem]
  have hTHm : Measurable (fun B : RMat (m + 1) => T (H * B)) := hT.comp (meas_mul_left H)
  have hF : Integrable (fun B : RMat (m + 1) => (witness B : ℂ) * T (H * B))
      (gaussMat (m + 1)) :=
    hqC.mul_bdd hTHm.aestronglyMeasurable (Filter.Eventually.of_forall fun B => hC (H * B))
  calc ∫ A, (witness A : ℂ) * T A ∂gaussMat (m + 1)
      = ∫ A, (witness A : ℂ) * T A ∂(gaussMat (m + 1)).map (fun B : RMat (m + 1) => H * B) := by
        rw [hmapH]
    _ = ∫ B, (witness (H * B) : ℂ) * T (H * B) ∂gaussMat (m + 1) := by
        rw [integral_map (meas_mul_left H).aemeasurable (by rw [hmapH]; exact hsm)]
    _ = ∫ B, (witness B : ℂ) * T (H * B) ∂gaussMat (m + 1) := by
        congr 1; funext B; rw [witness_mul_left H B hH]
    _ = ∫ B, (∫ a, (witness (Matrix.updateRow B 0 a) : ℂ) * T (H * Matrix.updateRow B 0 a)
          ∂gvec (m + 1)) ∂gaussMat (m + 1) :=
        integral_gaussMat_row (0 : Fin (m + 1))
          (fun B : RMat (m + 1) => (witness B : ℂ) * T (H * B)) hF
    _ = ∫ B, (0 : ℂ) ∂gaussMat (m + 1) := by
        congr 1; funext B
        simp_rw [hTH B]
        rw [integral_mul_const, integral_complex_ofReal, (integral_witness_updateRow B 0).2]
        simp
    _ = 0 := by simp
end QMatVecLB.CO2.ORTH
end
open QMatVecLB.CO2
theorem solution {n : ℕ} (ν : Fin n → ℝ) (hν : ∑ i, ν i ^ 2 = 1)
    (T : RMat n → ℂ) (hT : Measurable T) (hTb : ∃ C : ℝ, ∀ A, ‖T A‖ ≤ C)
    (hTinv : ∀ A, T A = T ((1 - Matrix.vecMulVec ν ν) * A)) :
    ∫ A, (witness A : ℂ) * T A ∂gaussMat n = 0 := by
  cases n with
  | zero => simp at hν
  | succ m => exact QMatVecLB.CO2.ORTH.witness_orth_succ ν hν T hT hTb hTinv
