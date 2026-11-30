-- Prove2me | solution 1 for QMatVecLB.CO2.witness_corr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:58:38.278746+00:00
-- url     : https://prove2.me/submissions/a6bcf946-455a-4125-a6d4-de0daea1cf52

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
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt Polynomial
open scoped BigOperators Matrix NNReal
set_option autoImplicit false
noncomputable section
namespace QMatVecLB.CO2.CORR
open QMatVecLB.CO2 QMatVecLB.CO2.Core
lemma pdf_mul_exp (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (-(x ^ 2 / 2)) =
      (1 / Real.sqrt 2) * gaussianPDFReal 0 (1 / 2 : ℝ≥0) x := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  have h2 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by simp
  rw [h2]
  have hpi : 0 < Real.pi := Real.pi_pos
  have e1 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_mul (by norm_num)]
  have e2 : 2 * Real.pi * (1 / 2) = Real.pi := by ring
  rw [e1, e2, mul_assoc, ← Real.exp_add]
  have e3 : -x ^ 2 / 2 + -(x ^ 2 / 2) = -x ^ 2 / (2 * (1 / 2)) := by ring
  rw [e3]
  have : Real.sqrt 2 ≠ 0 := by positivity
  have : Real.sqrt Real.pi ≠ 0 := by positivity
  field_simp
lemma integral_mul_exp (f : ℝ → ℝ) :
    ∫ x, f x * Real.exp (-(x ^ 2 / 2)) ∂gaussianReal 0 1 =
      (1 / Real.sqrt 2) * ∫ x, f x ∂gaussianReal 0 (1 / 2 : ℝ≥0) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul (by norm_num), ← integral_const_mul]
  congr 1; ext x
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_comm (gaussianPDFReal 0 1 x) (f x), mul_assoc, pdf_mul_exp]; ring
lemma integral_sq_gaussianReal (v : ℝ≥0) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h
lemma e_exp : ∫ x, Real.exp (-(x ^ 2 / 2)) ∂gaussianReal 0 1 = 1 / Real.sqrt 2 := by
  have := integral_mul_exp (fun _ => 1)
  simpa using this
lemma e_x_exp : ∫ x, x * Real.exp (-(x ^ 2 / 2)) ∂gaussianReal 0 1 = 0 := by
  rw [integral_mul_exp (fun x => x)]; simp [integral_id_gaussianReal]
lemma e_x2_exp : ∫ x, x ^ 2 * Real.exp (-(x ^ 2 / 2)) ∂gaussianReal 0 1 =
    1 / (2 * Real.sqrt 2) := by
  rw [integral_mul_exp (fun x => x ^ 2), integral_sq_gaussianReal]
  have : Real.sqrt 2 ≠ 0 := by positivity
  push_cast; field_simp
lemma e_x : ∫ x, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
lemma e_x2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  rw [integral_sq_gaussianReal]; simp
end QMatVecLB.CO2.CORR
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt Polynomial
open scoped BigOperators Matrix NNReal
set_option autoImplicit false
noncomputable section
namespace QMatVecLB.CO2.CORR
open QMatVecLB.CO2 QMatVecLB.CO2.Core
section HH
variable {d : ℕ} [NeZero d]
def hhU (ν : Fin d → ℝ) : Fin d → ℝ := Pi.single 0 1 - ν
def hhC (ν : Fin d → ℝ) : ℝ := if hhU ν ⬝ᵥ hhU ν = 0 then 0 else 2 / (hhU ν ⬝ᵥ hhU ν)
def hh (ν : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ := 1 - hhC ν • Matrix.vecMulVec (hhU ν) (hhU ν)
lemma hh_transpose (ν : Fin d → ℝ) : (hh ν)ᵀ = hh ν := by
  unfold hh
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
lemma hhU_dot_self (ν : Fin d → ℝ) (hν : ν ⬝ᵥ ν = 1) : hhU ν ⬝ᵥ hhU ν = 2 - 2 * ν 0 := by
  unfold hhU
  simp only [sub_dotProduct, dotProduct_sub, single_dotProduct, dotProduct_single, hν,
    one_mul, mul_one]
  simp; ring
lemma hhU_dot (ν : Fin d → ℝ) (hν : ν ⬝ᵥ ν = 1) : hhU ν ⬝ᵥ ν = ν 0 - 1 := by
  unfold hhU
  simp only [sub_dotProduct, single_dotProduct, hν, one_mul]
lemma hhU_eq_zero (ν : Fin d → ℝ) (h : hhU ν ⬝ᵥ hhU ν = 0) : hhU ν = 0 := by
  have : ∀ i, hhU ν i = 0 := by
    intro i
    have hs : ∑ j, hhU ν j * hhU ν j = 0 := h
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ hhU ν j * hhU ν j := fun j _ => mul_self_nonneg _
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs i (Finset.mem_univ _)
    exact mul_self_eq_zero.1 this
  funext i; exact this i
lemma vecMulVec_self_mulVec (u x : Fin d → ℝ) :
    Matrix.vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _; ring
lemma vecMulVec_self_mul (u : Fin d → ℝ) :
    Matrix.vecMulVec u u * Matrix.vecMulVec u u = (u ⬝ᵥ u) • Matrix.vecMulVec u u := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; ring
lemma hh_mul_self (ν : Fin d → ℝ) : hh ν * hh ν = 1 := by
  unfold hh
  set U := Matrix.vecMulVec (hhU ν) (hhU ν) with hU
  set c := hhC ν with hcdef
  set s := hhU ν ⬝ᵥ hhU ν with hsdef
  have hUU : U * U = s • U := vecMulVec_self_mul _
  have key : c * (c * s) - 2 * c = 0 := by
    by_cases hs : s = 0
    · have hc0 : c = 0 := by rw [hcdef]; unfold hhC; rw [← hsdef, if_pos hs]
      rw [hc0]; ring
    · have hc : c = 2 / s := by simp [hcdef, hhC, ← hsdef, hs]
      rw [hc]; field_simp; ring
  calc (1 - c • U) * (1 - c • U) = (1 : Matrix (Fin d) (Fin d) ℝ) + (c * (c * s) - 2 * c) • U := by
        simp only [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, hUU, smul_smul]
        module
    _ = 1 := by rw [key]; simp
lemma hh_orth (ν : Fin d → ℝ) : (hh ν)ᵀ * hh ν = 1 := by
  rw [hh_transpose, hh_mul_self]
lemma hh_mulVec (ν x : Fin d → ℝ) : hh ν *ᵥ x = x - (hhC ν * (hhU ν ⬝ᵥ x)) • hhU ν := by
  unfold hh
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vecMulVec_self_mulVec, smul_smul]
lemma hh_mulVec_nu (ν : Fin d → ℝ) (hν : ν ⬝ᵥ ν = 1) : hh ν *ᵥ ν = Pi.single 0 1 := by
  rw [hh_mulVec]
  by_cases hs : hhU ν ⬝ᵥ hhU ν = 0
  · have hu := hhU_eq_zero ν hs
    rw [hu, smul_zero, sub_zero]
    have := congrArg (fun v => v + ν) hu
    simp only [hhU, sub_add_cancel, zero_add] at this
    exact this.symm
  · have hc : hhC ν = 2 / (hhU ν ⬝ᵥ hhU ν) := by simp [hhC, hs]
    rw [hc, hhU_dot ν hν]
    have h2 := hhU_dot_self ν hν
    have hne : (2 : ℝ) - 2 * ν 0 ≠ 0 := by rw [← h2]; exact hs
    rw [h2]
    have key : 2 / (2 - 2 * ν 0) * (ν 0 - 1) = -1 := by
      rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
    rw [key, neg_one_smul, sub_neg_eq_add, hhU, add_sub_cancel]
lemma hh_mulVec_e0 (ν : Fin d → ℝ) (hν : ν ⬝ᵥ ν = 1) : hh ν *ᵥ Pi.single 0 1 = ν := by
  rw [← hh_mulVec_nu ν hν, Matrix.mulVec_mulVec, hh_mul_self, Matrix.one_mulVec]
lemma hh_apply_zero (ν : Fin d → ℝ) (hν : ν ⬝ᵥ ν = 1) (j : Fin d) : hh ν j 0 = ν j := by
  have := congrFun (hh_mulVec_e0 ν hν) j
  rw [Matrix.mulVec_single_one] at this
  simpa using this
lemma hh_dot (ν : Fin d → ℝ) (hν : ν ⬝ᵥ ν = 1) (b : Fin d → ℝ) :
    (hh ν *ᵥ b) ⬝ᵥ ν = b 0 := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hh_transpose,
    hh_mulVec_nu ν hν, single_dotProduct, one_mul]
end HH
lemma int_x : Integrable (fun x : ℝ => x) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 1)
  have h : MemLp (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by simpa using this
  exact memLp_one_iff_integrable.1 h
lemma int_x2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  exact (by simpa using this : MemLp id 2 (gaussianReal 0 1)).integrable_sq
lemma int_mul_bdd {f : ℝ → ℝ} (hf : Integrable f (gaussianReal 0 1)) (c : ℝ → ℝ)
    (hc : Continuous c) (hb : ∀ x, |c x| ≤ 1) :
    Integrable (fun x => f x * c x) (gaussianReal 0 1) := by
  refine hf.mono (hf.aestronglyMeasurable.mul hc.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  calc ‖f x‖ * ‖c x‖ ≤ ‖f x‖ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _); simpa using hb x
    _ = ‖f x‖ := mul_one _
lemma abs_exp_le (x : ℝ) : |Real.exp (-(x ^ 2 / 2))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.2; nlinarith [sq_nonneg x]
lemma cont_exp : Continuous (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) := by fun_prop
section Prod
variable {d : ℕ} [NeZero d]
def gfac (l p i : Fin d) (x : ℝ) : ℝ :=
  (if i = l then x else 1) * (if i = p then x else 1) *
    (if i = 0 then Real.exp (-(x ^ 2 / 2)) else 1)
lemma prod_gfac (l p : Fin d) (b : Fin d → ℝ) :
    ∏ i, gfac l p i (b i) = b l * b p * Real.exp (-(b 0 ^ 2 / 2)) := by
  simp only [gfac, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq' Finset.univ l, Finset.prod_ite_eq' Finset.univ p,
    Finset.prod_ite_eq' Finset.univ 0]
  simp
lemma int_gfac (l p i : Fin d) : Integrable (gfac l p i) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ => (if i = l then x else 1) * (if i = p then x else 1))
      (gaussianReal 0 1) := by
    by_cases hl : i = l
    · subst hl
      by_cases hp : i = p
      · subst hp; simpa [pow_two] using int_x2
      · simpa [hp] using int_x
    · by_cases hp : i = p
      · subst hp; simpa [hl] using int_x
      · simp [hl, hp]
  have hg : gfac l p i = fun x => ((if i = l then x else 1) * (if i = p then x else 1)) *
      (if i = 0 then Real.exp (-(x ^ 2 / 2)) else 1) := rfl
  rw [hg]
  by_cases h0 : i = 0
  · simp only [h0, if_true]
    subst h0
    exact int_mul_bdd h1 _ cont_exp abs_exp_le
  · simp only [h0, if_false, mul_one]; exact h1
lemma integral_gfac_off (l p : Fin d) (h : l ≠ p) :
    ∫ x, gfac l p l x ∂gaussianReal 0 1 = 0 := by
  unfold gfac
  simp only [if_true, h, if_false, mul_one]
  by_cases h0 : l = 0
  · subst h0; simp only [if_true]; exact e_x_exp
  · simp only [h0, if_false, mul_one]; exact e_x
lemma integral_gfac_diag (l i : Fin d) :
    ∫ x, gfac l l i x ∂gaussianReal 0 1 =
      (if i = l then (if i = 0 then 1 / (2 * Real.sqrt 2) else 1)
        else (if i = 0 then 1 / Real.sqrt 2 else 1)) := by
  by_cases hl : i = l
  · subst hl
    by_cases h0 : i = 0
    · subst h0
      have : gfac (0 : Fin d) 0 0 = fun x => x ^ 2 * Real.exp (-(x ^ 2 / 2)) := by
        funext x; simp [gfac]; ring
      rw [this, e_x2_exp]; simp
    · have : gfac i i i = fun x => x ^ 2 := by
        funext x; simp [gfac, h0]; ring
      rw [this, e_x2]; simp [h0]
  · by_cases h0 : i = 0
    · subst h0
      have : gfac l l 0 = fun x => Real.exp (-(x ^ 2 / 2)) := by
        funext x; simp [gfac, hl]
      rw [this, e_exp]; simp [hl]
    · have : gfac l l i = fun _ => 1 := by
        funext x; simp [gfac, hl, h0]
      rw [this]; simp [hl, h0]
def gfac0 (i : Fin d) (x : ℝ) : ℝ := if i = 0 then Real.exp (-(x ^ 2 / 2)) else 1
lemma moment_e0 (l p : Fin d) :
    Integrable (fun b : Fin d → ℝ => b l * b p * Real.exp (-(b 0 ^ 2 / 2))) (gvec d) ∧
    ∫ b, b l * b p * Real.exp (-(b 0 ^ 2 / 2)) ∂gvec d =
      if l = p then (if l = 0 then 1 / (2 * Real.sqrt 2) else 1 / Real.sqrt 2) else 0 := by
  have hrep : (fun b : Fin d → ℝ => b l * b p * Real.exp (-(b 0 ^ 2 / 2))) =
      fun b => ∏ i, gfac l p i (b i) := by
    funext b; rw [prod_gfac]
  rw [hrep]
  refine ⟨Integrable.fintype_prod (fun i => int_gfac l p i), ?_⟩
  rw [integral_fintype_prod_eq_prod]
  by_cases hlp : l = p
  · subst hlp
    simp only [if_true]
    simp_rw [integral_gfac_diag]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ l)]
    simp only [if_true]
    have : ∀ i ∈ Finset.univ \ {l}, (if i = l then (if i = 0 then 1 / (2 * Real.sqrt 2) else 1)
        else (if i = 0 then 1 / Real.sqrt 2 else (1 : ℝ))) =
        (if i = 0 then 1 / Real.sqrt 2 else 1) := by
      intro i hi
      have : i ≠ l := by simpa using hi
      simp [this]
    rw [Finset.prod_congr rfl this, Finset.prod_ite_eq' (Finset.univ \ {l}) 0]
    by_cases h0 : l = 0
    · subst h0; simp
    · have : (0 : Fin d) ∈ Finset.univ \ {l} := by simpa using Ne.symm h0
      simp [h0, this]
  · simp only [hlp, if_false]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (integral_gfac_off l p hlp)
lemma moment_e0_const :
    Integrable (fun b : Fin d → ℝ => Real.exp (-(b 0 ^ 2 / 2))) (gvec d) ∧
    ∫ b, Real.exp (-(b 0 ^ 2 / 2)) ∂gvec d = 1 / Real.sqrt 2 := by
  have hrep : (fun b : Fin d → ℝ => Real.exp (-(b 0 ^ 2 / 2))) =
      fun b => ∏ i, gfac0 i (b i) := by
    funext b; simp only [gfac0]; rw [Finset.prod_ite_eq' Finset.univ 0]; simp
  rw [hrep]
  refine ⟨Integrable.fintype_prod (f := gfac0) (fun i => ?_), ?_⟩
  · by_cases h0 : i = 0
    · subst h0
      have : gfac0 (0 : Fin d) = fun x => 1 * Real.exp (-(x ^ 2 / 2)) := by
        funext x; simp [gfac0]
      rw [this]
      exact int_mul_bdd (integrable_const (1 : ℝ)) _ cont_exp abs_exp_le
    · have : gfac0 i = fun _ => 1 := by funext x; simp [gfac0, h0]
      rw [this]; simp
  · rw [integral_fintype_prod_eq_prod]
    have : ∀ i : Fin d, ∫ x, gfac0 i x ∂gaussianReal 0 1 =
        if i = 0 then 1 / Real.sqrt 2 else 1 := by
      intro i; by_cases h0 : i = 0
      · subst h0; simp only [gfac0, if_true]; exact e_exp
      · simp [gfac0, h0]
    simp_rw [this]
    rw [Finset.prod_ite_eq' Finset.univ 0]; simp
end Prod
section GV
variable {d : ℕ} [NeZero d]
lemma gvec_integral_hh (ν : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (hf : Continuous f) :
    ∫ a, f a ∂gvec d = ∫ b, f (hh ν *ᵥ b) ∂gvec d := by
  have hmeas : Measurable (fun b : Fin d → ℝ => hh ν *ᵥ b) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  conv_lhs => rw [← gvec_map_mulVec (hh ν) (hh_orth ν)]
  rw [integral_map hmeas.aemeasurable hf.aestronglyMeasurable]
lemma gvec_integrable_hh (ν : Fin d → ℝ) (f : (Fin d → ℝ) → ℝ) (hf : Continuous f)
    (h : Integrable (fun b => f (hh ν *ᵥ b)) (gvec d)) : Integrable f (gvec d) := by
  have hmeas : Measurable (fun b : Fin d → ℝ => hh ν *ᵥ b) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  rw [← gvec_map_mulVec (hh ν) (hh_orth ν)]
  exact (integrable_map_measure hf.aestronglyMeasurable hmeas.aemeasurable).2 h
lemma gv_const (ν : Fin d → ℝ) (hν : ν ⬝ᵥ ν = 1) :
    Integrable (fun a : Fin d → ℝ => Real.exp (-((a ⬝ᵥ ν) ^ 2 / 2))) (gvec d) ∧
    ∫ a, Real.exp (-((a ⬝ᵥ ν) ^ 2 / 2)) ∂gvec d = 1 / Real.sqrt 2 := by
  have hc : Continuous (fun a : Fin d → ℝ => Real.exp (-((a ⬝ᵥ ν) ^ 2 / 2))) := by
    unfold dotProduct; fun_prop
  have key : (fun b : Fin d → ℝ => Real.exp (-(((hh ν *ᵥ b) ⬝ᵥ ν) ^ 2 / 2))) =
      fun b => Real.exp (-(b 0 ^ 2 / 2)) := by
    funext b; rw [hh_dot ν hν]
  refine ⟨gvec_integrable_hh ν _ hc ?_, ?_⟩
  · rw [key]; exact moment_e0_const.1
  · rw [gvec_integral_hh ν _ hc, key]; exact moment_e0_const.2
lemma gv_quad (ν : Fin d → ℝ) (hν : ν ⬝ᵥ ν = 1) (j k : Fin d) :
    Integrable (fun a : Fin d → ℝ => a j * a k * Real.exp (-((a ⬝ᵥ ν) ^ 2 / 2))) (gvec d) ∧
    ∫ a, a j * a k * Real.exp (-((a ⬝ᵥ ν) ^ 2 / 2)) ∂gvec d =
      ((if j = k then 1 else 0) - ν j * ν k / 2) / Real.sqrt 2 := by
  have hc : Continuous (fun a : Fin d → ℝ => a j * a k * Real.exp (-((a ⬝ᵥ ν) ^ 2 / 2))) := by
    unfold dotProduct; fun_prop
  set H := hh ν with hH
  have key : (fun b : Fin d → ℝ =>
      (H *ᵥ b) j * (H *ᵥ b) k * Real.exp (-(((H *ᵥ b) ⬝ᵥ ν) ^ 2 / 2))) =
      fun b => ∑ l, ∑ p, (H j l * H k p) * (b l * b p * Real.exp (-(b 0 ^ 2 / 2))) := by
    funext b
    rw [hH, hh_dot ν hν, ← hH]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro p _; ring
  have hint : ∀ l p : Fin d, Integrable
      (fun b : Fin d → ℝ => (H j l * H k p) * (b l * b p * Real.exp (-(b 0 ^ 2 / 2)))) (gvec d) :=
    fun l p => (moment_e0 l p).1.const_mul _
  refine ⟨gvec_integrable_hh ν _ hc ?_, ?_⟩
  · rw [key]
    exact integrable_finsetSum _ (fun l _ => integrable_finsetSum _ (fun p _ => hint l p))
  · rw [gvec_integral_hh ν _ hc, key, integral_finsetSum _ (fun l _ =>
      integrable_finsetSum _ (fun p _ => hint l p))]
    simp_rw [integral_finsetSum _ (fun p _ => hint _ p), integral_const_mul, (moment_e0 _ _).2]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have horth : ∑ l, H j l * H k l = if j = k then 1 else 0 := by
      have := congrFun (congrFun (hh_mul_self ν) j) k
      rw [Matrix.mul_apply] at this
      rw [← hH] at this
      have hsym : ∀ l, H l k = H k l := fun l => by
        have := congrFun (congrFun (hh_transpose ν) k) l
        rw [← hH] at this; simpa using this
      simp only [hsym] at this
      rw [this, Matrix.one_apply]
    have h0j := hh_apply_zero ν hν j
    have h0k := hh_apply_zero ν hν k
    rw [← hH] at h0j h0k
    have : ∀ l : Fin d, (if l = 0 then H j l * H k l * (1 / (2 * Real.sqrt 2))
        else H j l * H k l * (1 / Real.sqrt 2))
        = H j l * H k l / Real.sqrt 2 - (if l = 0 then H j l * H k l / (2 * Real.sqrt 2) else 0) := by
      intro l
      have : Real.sqrt 2 ≠ 0 := by positivity
      by_cases h0 : l = 0 <;> simp [h0] <;> field_simp <;> ring
    rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_sub_distrib, ← Finset.sum_div,
      horth, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), h0j, h0k]
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
lemma gvec_hyperplane (w : Fin d → ℝ) (hw : w ≠ 0) :
    gvec d {a | a ⬝ᵥ w = 0} = 0 := by
  have hpos : 0 < w ⬝ᵥ w := by
    have : ∃ i, w i ≠ 0 := by
      by_contra h; push_neg at h; exact hw (funext h)
    obtain ⟨i, hi⟩ := this
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ w j * w j := fun j _ => mul_self_nonneg _
    have : 0 < w i * w i := mul_self_pos.2 hi
    exact lt_of_lt_of_le this (Finset.single_le_sum hnn (Finset.mem_univ i))
  set r := Real.sqrt (w ⬝ᵥ w) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  set ν := r⁻¹ • w with hνdef
  have hν : ν ⬝ᵥ ν = 1 := by
    rw [hνdef, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
    have : r * r = w ⬝ᵥ w := Real.mul_self_sqrt hpos.le
    field_simp; rw [← this]; ring
  have hset : {a : Fin d → ℝ | a ⬝ᵥ w = 0} = {a | a ⬝ᵥ ν = 0} := by
    ext a; simp only [Set.mem_setOf_eq, hνdef, dotProduct_smul, smul_eq_mul]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; rcases mul_eq_zero.1 h with h | h
      · exact absurd h (inv_ne_zero hr0.ne')
      · exact h
  rw [hset]
  have hmeas : Measurable (fun b : Fin d → ℝ => hh ν *ᵥ b) :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hS : MeasurableSet {a : Fin d → ℝ | a ⬝ᵥ ν = 0} := by
    have : Continuous (fun a : Fin d → ℝ => a ⬝ᵥ ν) := by unfold dotProduct; fun_prop
    exact (isClosed_eq this continuous_const).measurableSet
  rw [← gvec_map_mulVec (hh ν) (hh_orth ν), Measure.map_apply hmeas hS]
  have hpre : (fun b : Fin d → ℝ => hh ν *ᵥ b) ⁻¹' {a | a ⬝ᵥ ν = 0} =
      (fun b : Fin d → ℝ => b 0) ⁻¹' {0} := by
    ext b; simp [hh_dot ν hν]
  rw [hpre, (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) 0).measure_preimage
    (measurableSet_singleton _).nullMeasurableSet]
  exact gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
end GV
end QMatVecLB.CO2.CORR
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt Polynomial
open scoped BigOperators Matrix NNReal
set_option autoImplicit false
noncomputable section
namespace QMatVecLB.CO2.CORR
open QMatVecLB.CO2 QMatVecLB.CO2.Core
lemma lagL_zero : lagL 0 = 0 := by simp [lagL]
lemma lagL_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    lagL (∑ i ∈ s, f i) = ∑ i ∈ s, lagL (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lagL_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lagL_add, ih]
lemma lagL_C_mul (c : ℝ) (p : ℝ[X]) : lagL (C c * p) = c * lagL p := by
  rw [← smul_eq_C_mul, lagL_smul]
lemma gram_updateRow {n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (hN : ∀ l, N i l = 0)
    (a : Fin n → ℝ) :
    (N.updateRow i a)ᵀ * N.updateRow i a = Nᵀ * N + Matrix.vecMulVec a a := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
    Matrix.updateRow_apply]
  have : ∀ r : Fin n, ((if r = i then a p else N r p) * if r = i then a q else N r q) =
      N r p * N r q + (if r = i then a p * a q else 0) := by
    intro r
    by_cases h : r = i
    · subst h; simp [hN]
    · simp [h]
  rw [Finset.sum_congr rfl (fun r _ => this r), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
lemma charmatrix_add_vecMulVec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    Matrix.charmatrix (S + Matrix.vecMulVec a a) =
      Matrix.charmatrix S + Matrix.vecMulVec (fun i => -C (a i)) (fun k => C (a k)) := by
  ext i j
  simp only [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, map_add, map_mul]
  ring
lemma charpoly_rankOne {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    (S + Matrix.vecMulVec a a).charpoly =
      S.charpoly - ∑ i, ∑ k, C (a i * a k) * (Matrix.charmatrix S).adjugate i k := by
  rw [Matrix.charpoly, charmatrix_add_vecMulVec, det_add_vecMulVec, ← Matrix.charpoly]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [C_mul]; ring
section RowZero
variable {n : ℕ} [NeZero n]
def A0 (A : RMat n) : RMat n := A.updateRow 0 0
def S0 (A : RMat n) : RMat n := (A0 A)ᵀ * A0 A
def wv (A : RMat n) : Fin n → ℝ := fun j => A.adjugate j 0
def kap (A : RMat n) : ℝ := (-1 : ℝ) ^ n * lagL (S0 A).charpoly
def Gm (A : RMat n) (i k : Fin n) : ℝ :=
  (-1 : ℝ) ^ n * lagL ((Matrix.charmatrix (S0 A)).adjugate i k)
def Rv (A : RMat n) : ℝ := (-1 : ℝ) ^ n * lagL (S0 A).charpoly.divX
lemma adjugate_updateRow_col (A : RMat n) (i j : Fin n) (a : Fin n → ℝ) :
    (A.updateRow i a).adjugate j i = A.adjugate j i := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.updateRow_idem]
lemma wv_updateRow (A : RMat n) (a : Fin n → ℝ) : wv (A.updateRow 0 a) = wv A := by
  funext j; exact adjugate_updateRow_col A 0 j a
lemma A0_updateRow (A : RMat n) (a : Fin n → ℝ) : A0 (A.updateRow 0 a) = A0 A := by
  simp [A0]
lemma S0_updateRow (A : RMat n) (a : Fin n → ℝ) : S0 (A.updateRow 0 a) = S0 A := by
  simp [S0, A0_updateRow]
lemma gram_row0 (A : RMat n) (a : Fin n → ℝ) :
    (A.updateRow 0 a)ᵀ * A.updateRow 0 a = S0 A + Matrix.vecMulVec a a := by
  have h := gram_updateRow (A0 A) 0 (fun l => by simp [A0]) a
  simp only [A0, Matrix.updateRow_idem] at h
  rw [h]; rfl
lemma witness_row0 (A : RMat n) (a : Fin n → ℝ) :
    witness (A.updateRow 0 a) = kap A - ∑ i, ∑ k, a i * a k * Gm A i k := by
  unfold witness kap Gm
  rw [gram_row0, charpoly_rankOne, lagL_sub, lagL_sum]
  simp_rw [lagL_sum, lagL_C_mul]
  rw [mul_sub, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  ring
lemma det_A0 (A : RMat n) : (A0 A).det = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero 0 (fun l => by simp [A0])
lemma det_S0 (A : RMat n) : (S0 A).det = 0 := by
  simp [S0, Matrix.det_mul, det_A0]
lemma charpoly_coeff_zero_S0 (A : RMat n) : (S0 A).charpoly.coeff 0 = 0 := by
  have h := Matrix.det_eq_sign_charpoly_coeff (S0 A)
  rw [det_S0] at h
  have : ((-1 : ℝ) ^ Fintype.card (Fin n)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact (mul_eq_zero.1 h.symm).resolve_left this
lemma kap_sub_trace (A : RMat n) : kap A - ∑ i, Gm A i i = 0 := by
  unfold kap Gm
  rw [← Finset.mul_sum, ← lagL_sum, ← mul_sub]
  have : ∑ i, (Matrix.charmatrix (S0 A)).adjugate i i = derivative (S0 A).charpoly := by
    rw [← trace_adjugate_charmatrix]; rfl
  rw [this, lagL_sub_derivative, charpoly_coeff_zero_S0, mul_zero]
lemma mulVec_wv (A : RMat n) : A0 A *ᵥ wv A = 0 := by
  have h := Matrix.mul_adjugate (A0 A)
  rw [det_A0, zero_smul] at h
  funext i
  have := congrFun (congrFun h i) 0
  rw [Matrix.mul_apply, Matrix.zero_apply] at this
  simp only [Matrix.mulVec, dotProduct, wv, Pi.zero_apply]
  rw [← this]
  apply Finset.sum_congr rfl; intro j _
  rw [show (A0 A).adjugate j 0 = A.adjugate j 0 from adjugate_updateRow_col A 0 j 0]
lemma S0_mulVec_wv (A : RMat n) : S0 A *ᵥ wv A = 0 := by
  rw [S0, ← Matrix.mulVec_mulVec, mulVec_wv, Matrix.mulVec_zero]
lemma charmatrix_mulVec_of_ker {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ)
    (hw : S *ᵥ w = 0) :
    Matrix.charmatrix S *ᵥ (fun i => C (w i)) = (X : ℝ[X]) • (fun i => C (w i)) := by
  funext i
  have hi := congrFun hw i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hi
  simp only [Matrix.mulVec, dotProduct, Matrix.charmatrix_apply, sub_mul, Finset.sum_sub_distrib,
    Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Pi.smul_apply, smul_eq_mul]
  have : ∑ j, C (S i j) * C (w j) = 0 := by
    simp_rw [← C_mul]; rw [← map_sum, hi, C_0]
  rw [this, sub_zero]
lemma quad_poly (A : RMat n) :
    ∑ i, ∑ k, C (wv A i * wv A k) * (Matrix.charmatrix (S0 A)).adjugate i k =
      (S0 A).charpoly.divX * C (wv A ⬝ᵥ wv A) := by
  set M := Matrix.charmatrix (S0 A) with hM
  set Cw : Fin n → ℝ[X] := fun i => C (wv A i) with hCw
  have h1 : M *ᵥ Cw = (X : ℝ[X]) • Cw := charmatrix_mulVec_of_ker _ _ (S0_mulVec_wv A)
  have h2 : M.adjugate *ᵥ (M *ᵥ Cw) = (S0 A).charpoly • Cw := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [h1, Matrix.mulVec_smul] at h2
  have h3 : (X : ℝ[X]) * (Cw ⬝ᵥ (M.adjugate *ᵥ Cw)) =
      (S0 A).charpoly * C (wv A ⬝ᵥ wv A) := by
    rw [← smul_eq_mul, ← dotProduct_smul, h2, dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [hCw, dotProduct, ← C_mul]; rw [map_sum]
  have h4 : Cw ⬝ᵥ (M.adjugate *ᵥ Cw) =
      ∑ i, ∑ k, C (wv A i * wv A k) * M.adjugate i k := by
    simp only [hCw, dotProduct, Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    rw [C_mul]; ring
  rw [← h4]
  have h5 : (S0 A).charpoly = (S0 A).charpoly.divX * X := by
    have := divX_mul_X_add (S0 A).charpoly
    rw [charpoly_coeff_zero_S0, C_0, add_zero] at this
    exact this.symm
  apply mul_left_cancel₀ (X_ne_zero : (X : ℝ[X]) ≠ 0)
  rw [h3]
  conv_lhs => rw [h5]
  ring
lemma quad_w (A : RMat n) :
    ∑ i, ∑ k, wv A i * wv A k * Gm A i k = (wv A ⬝ᵥ wv A) * Rv A := by
  have h := congrArg lagL (quad_poly A)
  rw [lagL_sum] at h
  simp_rw [lagL_sum, lagL_C_mul] at h
  rw [mul_comm _ (C _), lagL_C_mul] at h
  unfold Gm Rv
  have e : ∀ i k, wv A i * wv A k * ((-1 : ℝ) ^ n * lagL ((Matrix.charmatrix (S0 A)).adjugate i k))
      = (-1 : ℝ) ^ n * (wv A i * wv A k * lagL ((Matrix.charmatrix (S0 A)).adjugate i k)) :=
    fun i k => by ring
  simp_rw [e, ← Finset.mul_sum, h]; ring
lemma det_row0 (A : RMat n) (a : Fin n → ℝ) : (A.updateRow 0 a).det = a ⬝ᵥ wv A := by
  rw [Matrix.det_eq_sum_mul_adjugate_row _ 0]
  simp only [dotProduct, wv, Matrix.updateRow_self]
  apply Finset.sum_congr rfl; intro j _
  rw [adjugate_updateRow_col]
lemma invCorner_eq (B : RMat n) (hB : B.det ≠ 0) :
    invCorner B = (∑ l, B.adjugate l 0 ^ 2) / B.det ^ 2 := by
  unfold invCorner
  rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro l _
  field_simp
lemma invCorner_row0 (A : RMat n) (a : Fin n → ℝ) (h : a ⬝ᵥ wv A ≠ 0) :
    invCorner (A.updateRow 0 a) = (wv A ⬝ᵥ wv A) / (a ⬝ᵥ wv A) ^ 2 := by
  have hd := det_row0 A a
  rw [invCorner_eq _ (by rw [hd]; exact h), hd]
  congr 1
  simp only [dotProduct, wv, pow_two]
  apply Finset.sum_congr rfl; intro l _
  rw [adjugate_updateRow_col]
end RowZero
end QMatVecLB.CO2.CORR
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt Polynomial
open scoped BigOperators Matrix NNReal
set_option autoImplicit false
noncomputable section
namespace QMatVecLB.CO2.CORR
open QMatVecLB.CO2 QMatVecLB.CO2.Core
lemma dot_self_pos {d : ℕ} (w : Fin d → ℝ) (hw : w ≠ 0) : 0 < w ⬝ᵥ w := by
  have : ∃ i, w i ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  obtain ⟨i, hi⟩ := this
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ w j * w j := fun j _ => mul_self_nonneg _
  have : 0 < w i * w i := mul_self_pos.2 hi
  exact lt_of_lt_of_le this (Finset.single_le_sum hnn (Finset.mem_univ i))
section Inner
variable {n : ℕ} [NeZero n]
lemma inner_corr (A : RMat n) (hw : wv A ≠ 0) :
    ∫ a, witness (A.updateRow 0 a) * decPsi (invCorner (A.updateRow 0 a)) ∂gvec n =
      Rv A / (2 * Real.sqrt 2) := by
  set w := wv A with hwdef
  have hpos : 0 < w ⬝ᵥ w := dot_self_pos w hw
  set r := Real.sqrt (w ⬝ᵥ w) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hrr : r ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hpos.le
  set ν : Fin n → ℝ := r⁻¹ • w with hνdef
  have hν : ν ⬝ᵥ ν = 1 := by
    rw [hνdef, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← hrr]
    field_simp
  set e : (Fin n → ℝ) → ℝ := fun a => Real.exp (-((a ⬝ᵥ ν) ^ 2 / 2)) with he
  have hae : ∀ᵐ a ∂gvec n, witness (A.updateRow 0 a) * decPsi (invCorner (A.updateRow 0 a)) =
      (kap A - ∑ i, ∑ k, a i * a k * Gm A i k) * e a := by
    have hnull := gvec_hyperplane w hw
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with a ha
    have hd : a ⬝ᵥ w ≠ 0 := ha
    rw [witness_row0, invCorner_row0 A a hd]
    congr 1
    unfold decPsi
    rw [if_pos (by positivity)]
    simp only [he]
    congr 1
    rw [hνdef, dotProduct_smul, smul_eq_mul, mul_pow, inv_pow, hrr, ← hwdef]
    field_simp
  rw [integral_congr_ae hae]
  have hI0 := gv_const ν hν
  have hI1 : ∀ j k : Fin n, Integrable (fun a : Fin n → ℝ => a j * a k * e a) (gvec n) :=
    fun j k => (gv_quad ν hν j k).1
  have hI2 : ∀ j k : Fin n, ∫ a, a j * a k * e a ∂gvec n =
      ((if j = k then 1 else 0) - ν j * ν k / 2) / Real.sqrt 2 :=
    fun j k => (gv_quad ν hν j k).2
  have expand : (fun a => (kap A - ∑ i, ∑ k, a i * a k * Gm A i k) * e a) =
      fun a => kap A * e a - ∑ i, ∑ k, Gm A i k * (a i * a k * e a) := by
    funext a
    rw [sub_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k _
    ring
  have hint : ∀ i : Fin n, Integrable (fun a : Fin n → ℝ => ∑ k, Gm A i k * (a i * a k * e a))
      (gvec n) := fun i => integrable_finsetSum _ (fun k _ => (hI1 i k).const_mul _)
  rw [expand, integral_sub (hI0.1.const_mul _) (integrable_finsetSum _ (fun i _ => hint i)),
    integral_const_mul, hI0.2, integral_finsetSum _ (fun i _ => hint i)]
  have hinner : ∀ i : Fin n, ∫ a, ∑ k, Gm A i k * (a i * a k * e a) ∂gvec n =
      ∑ k, Gm A i k * (((if i = k then 1 else 0) - ν i * ν k / 2) / Real.sqrt 2) := by
    intro i
    rw [integral_finsetSum _ (fun k _ => (hI1 i k).const_mul _)]
    apply Finset.sum_congr rfl; intro k _
    rw [integral_const_mul, hI2]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have e1 : ∀ i k : Fin n, Gm A i k * (((if i = k then 1 else 0) - ν i * ν k / 2) / Real.sqrt 2) =
      (if i = k then Gm A i k / Real.sqrt 2 else 0) - (ν i * ν k * Gm A i k) / (2 * Real.sqrt 2) := by
    intro i k
    split_ifs <;> field_simp <;> ring
  simp_rw [e1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hQ : ∑ i, ∑ k, ν i * ν k * Gm A i k = Rv A := by
    have h := quad_w A
    rw [← hwdef] at h
    have : ∑ i, ∑ k, ν i * ν k * Gm A i k = (r ^ 2)⁻¹ * ∑ i, ∑ k, w i * w k * Gm A i k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      simp only [hνdef, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, h, hrr]
    field_simp
  have hk := kap_sub_trace A
  have hkap : kap A = ∑ i, Gm A i i := by linarith
  simp_rw [← Finset.sum_div]
  rw [hQ, hkap]
  field_simp
  ring
end Inner
section DetAS
variable {m : ℕ}
instance corrBorel (n : ℕ) : BorelSpace (RMat n) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℝ))
def Emat (j : ℕ) (A : RMat (m + 1)) : RMat (m + 1) :=
  Matrix.of fun i l => if i.val < j then (if l = i then 1 else 0) else A i l
lemma continuous_Emat (j : ℕ) : Continuous (fun A : RMat (m + 1) => Emat j A) := by
  apply continuous_matrix
  intro i l
  simp only [Emat, Matrix.of_apply]
  split_ifs <;> first
    | exact continuous_const
    | exact Continuous.matrix_elem (A := fun A : RMat (m + 1) => A) continuous_id i l
lemma measurableSet_det_Emat (j : ℕ) :
    MeasurableSet {A : RMat (m + 1) | (Emat j A).det = 0} :=
  (isClosed_eq (continuous_Emat j).matrix_det continuous_const).measurableSet
lemma Emat_full (A : RMat (m + 1)) : Emat (m + 1) A = 1 := by
  ext i l
  simp only [Emat, Matrix.of_apply, Matrix.one_apply]
  rw [if_pos i.isLt]
  by_cases h : i = l
  · subst h; simp
  · simp [h, Ne.symm h]
lemma Emat_zero (A : RMat (m + 1)) : Emat 0 A = A := by
  ext i l; simp [Emat]
lemma Emat_step (j : ℕ) (hj : j < m + 1) (A : RMat (m + 1)) :
    Emat j A = (Emat (j + 1) A).updateRow ⟨j, hj⟩ (A ⟨j, hj⟩) := by
  ext i l
  simp only [Emat, Matrix.of_apply, Matrix.updateRow_apply]
  by_cases h : i = ⟨j, hj⟩
  · subst h; simp
  · have : i.val ≠ j := fun h' => h (Fin.ext h')
    simp only [h, if_false]
    have e : (i.val < j) ↔ (i.val < j + 1) := by omega
    by_cases h2 : i.val < j
    · simp [h2, e.1 h2]
    · have h3 : ¬ i.val < j + 1 := fun h' => h2 (e.2 h')
      simp [h2, h3]
lemma Emat_updateRow (j : ℕ) (hj : j < m + 1) (A : RMat (m + 1)) (a : Fin (m + 1) → ℝ) :
    Emat (j + 1) (A.updateRow ⟨j, hj⟩ a) = Emat (j + 1) A := by
  ext i l
  simp only [Emat, Matrix.of_apply, Matrix.updateRow_apply]
  by_cases h : i = ⟨j, hj⟩
  · subst h; simp
  · simp [h]
def cvec (j : ℕ) (hj : j < m + 1) (A : RMat (m + 1)) : Fin (m + 1) → ℝ :=
  fun l => (Emat (j + 1) A).adjugate l ⟨j, hj⟩
lemma det_Emat_eq (j : ℕ) (hj : j < m + 1) (A : RMat (m + 1)) :
    (Emat j A).det = A ⟨j, hj⟩ ⬝ᵥ cvec j hj A := by
  rw [Emat_step j hj, Matrix.det_eq_sum_mul_adjugate_row _ ⟨j, hj⟩]
  simp only [dotProduct, cvec, Matrix.updateRow_self]
  apply Finset.sum_congr rfl; intro l _
  rw [adjugate_updateRow_col]
lemma cvec_self (j : ℕ) (hj : j < m + 1) (A : RMat (m + 1)) :
    cvec j hj A ⟨j, hj⟩ = (Emat (j + 1) A).det := by
  show (Emat (j + 1) A).adjugate ⟨j, hj⟩ ⟨j, hj⟩ = _
  rw [Matrix.adjugate_apply]
  congr 1
  have : Pi.single (⟨j, hj⟩ : Fin (m + 1)) (1 : ℝ) = Emat (j + 1) A ⟨j, hj⟩ := by
    funext l
    simp [Emat, Pi.single_apply]
  rw [this, Matrix.updateRow_eq_self]
lemma cvec_updateRow (j : ℕ) (hj : j < m + 1) (A : RMat (m + 1)) (a : Fin (m + 1) → ℝ) :
    cvec j hj (A.updateRow ⟨j, hj⟩ a) = cvec j hj A := by
  unfold cvec; rw [Emat_updateRow]
lemma ae_det_Emat (k : ℕ) (hk : k ≤ m + 1) :
    gaussMat (m + 1) {A | (Emat (m + 1 - k) A).det = 0} = 0 := by
  induction k with
  | zero =>
    have : {A : RMat (m + 1) | (Emat (m + 1 - 0) A).det = 0} = ∅ := by
      ext A; simp [Emat_full]
    rw [this, measure_empty]
  | succ k ih =>
    have ih := ih (by omega)
    set j := m + 1 - (k + 1) with hjdef
    have hj : j < m + 1 := by omega
    have hj1 : j + 1 = m + 1 - k := by omega
    rw [← hj1] at ih
    set T := {A : RMat (m + 1) | (Emat j A).det = 0} with hT
    have hTm : MeasurableSet T := measurableSet_det_Emat j
    have hF : Integrable (T.indicator (1 : RMat (m + 1) → ℝ)) (gaussMat (m + 1)) :=
      (integrable_const (1 : ℝ)).indicator hTm
    have hrow := integral_gaussMat_row ⟨j, hj⟩ _ hF
    rw [integral_indicator_one hTm] at hrow
    have hzero : ∀ᵐ A ∂gaussMat (m + 1),
        ∫ a, T.indicator (1 : RMat (m + 1) → ℝ) (A.updateRow ⟨j, hj⟩ a) ∂gvec (m + 1) = 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 ih] with A hA
      have hc : cvec j hj A ≠ 0 := by
        intro h0
        apply hA
        show (Emat (j + 1) A).det = 0
        rw [← cvec_self j hj A, h0]; rfl
      have hset : (fun a => T.indicator (1 : RMat (m + 1) → ℝ) (A.updateRow ⟨j, hj⟩ a)) =
          {a : Fin (m + 1) → ℝ | a ⬝ᵥ cvec j hj A = 0}.indicator 1 := by
        funext a
        simp only [Set.indicator_apply, hT, Set.mem_setOf_eq, det_Emat_eq j hj,
          Matrix.updateRow_self, cvec_updateRow, Pi.one_apply]
      have hmc : MeasurableSet {a : Fin (m + 1) → ℝ | a ⬝ᵥ cvec j hj A = 0} := by
        have : Continuous (fun a : Fin (m + 1) → ℝ => a ⬝ᵥ cvec j hj A) := by
          unfold dotProduct; fun_prop
        exact (isClosed_eq this continuous_const).measurableSet
      rw [hset, integral_indicator_one hmc, measureReal_def, gvec_hyperplane _ hc]
      simp
    rw [integral_congr_ae hzero, integral_zero] at hrow
    exact (measureReal_eq_zero_iff (by finiteness)).1 hrow
lemma ae_det_ne_zero :
    ∀ᵐ A ∂gaussMat (m + 1), A.det ≠ 0 := by
  have h := ae_det_Emat (m := m) (m + 1) le_rfl
  simp only [Nat.sub_self, Emat_zero] at h
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with A hA
  exact hA
lemma ae_wv_ne_zero :
    ∀ᵐ A ∂gaussMat (m + 1), wv A ≠ 0 := by
  filter_upwards [ae_det_ne_zero] with A hA
  intro h0
  apply hA
  have := det_row0 A (A 0)
  rw [Matrix.updateRow_eq_self, h0, dotProduct_zero] at this
  exact this
end DetAS
end QMatVecLB.CO2.CORR
end
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt Polynomial
open scoped BigOperators Matrix NNReal
set_option autoImplicit false
noncomputable section
namespace QMatVecLB.CO2.CORR
open QMatVecLB.CO2 QMatVecLB.CO2.Core
def lstep (p : ℝ[X]) : ℝ[X] := p - derivative p
lemma lstep_sub (p q : ℝ[X]) : lstep (p - q) = lstep p - lstep q := by
  simp only [lstep, derivative_sub]; ring
lemma lstep_C_mul (c : ℝ) (p : ℝ[X]) : lstep (C c * p) = C c * lstep p := by
  simp only [lstep, derivative_C_mul]; ring
lemma iter_sub (k : ℕ) (p q : ℝ[X]) : lstep^[k] (p - q) = lstep^[k] p - lstep^[k] q := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, lstep_sub, ih]
lemma iter_C_mul (k : ℕ) (c : ℝ) (p : ℝ[X]) : lstep^[k] (C c * p) = C c * lstep^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, lstep_C_mul, ih]
lemma natDegree_lstep_le (p : ℝ[X]) : (lstep p).natDegree ≤ p.natDegree := by
  unfold lstep
  refine (natDegree_sub_le _ _).trans (max_le le_rfl ?_)
  exact (natDegree_derivative_le p).trans (Nat.sub_le _ _)
lemma natDegree_iter_le (k : ℕ) (p : ℝ[X]) : (lstep^[k] p).natDegree ≤ p.natDegree := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (natDegree_lstep_le _).trans (ih p)
lemma divX_sub' (p q : ℝ[X]) : divX (p - q) = divX p - divX q := by
  ext c; simp [coeff_divX]
lemma lagL_X_pow (j : ℕ) : lagL (X ^ j : ℝ[X]) = (j.factorial : ℝ) := by
  rw [lagL_eq_sum _ (j + 1) (by simp)]
  simp [coeff_X_pow, Finset.sum_ite_eq', Finset.mem_range]
def aval (k N : ℕ) : ℝ := lagL (divX (lstep^[k] (X ^ N)))
lemma aval_succ (k N : ℕ) (hN : 1 ≤ N) : aval (k + 1) N = aval k N - (N : ℝ) * aval k (N - 1) := by
  unfold aval
  rw [Function.iterate_succ_apply]
  have : lstep (X ^ N) = X ^ N - C (N : ℝ) * X ^ (N - 1) := by
    simp [lstep, derivative_X_pow]
  rw [this, iter_sub, iter_C_mul, divX_sub', divX_C_mul, lagL_sub, lagL_C_mul]
lemma aval_zero (N : ℕ) (hN : 1 ≤ N) : aval 0 N = ((N - 1).factorial : ℝ) := by
  unfold aval
  simp only [Function.iterate_zero, id_eq, divX_X_pow]
  rw [if_neg (by omega), lagL_X_pow]
lemma aval_eq (k : ℕ) : ∀ N, k < N →
    aval k N = (-1 : ℝ) ^ k * (k.factorial : ℝ) * ((N - k - 1).factorial : ℝ) := by
  induction k with
  | zero => intro N hN; rw [aval_zero N hN]; simp
  | succ k ih =>
    intro N hN
    obtain ⟨t, rfl⟩ : ∃ t, N = k + 2 + t := ⟨N - (k + 2), by omega⟩
    rw [aval_succ k _ (by omega), ih _ (by omega), ih _ (by omega)]
    have e1 : k + 2 + t - k - 1 = t + 1 := by omega
    have e2 : k + 2 + t - 1 - k - 1 = t := by omega
    have e3 : k + 2 + t - (k + 1) - 1 = t := by omega
    rw [e1, e2, e3, Nat.factorial_succ, Nat.factorial_succ k]
    push_cast
    ring
section Zrows
variable {m : ℕ}
def Zmat (j : ℕ) (A : RMat (m + 1)) : RMat (m + 1) :=
  Matrix.of fun i l => if i.val < j then 0 else A i l
def ZmatP (j : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ) :=
  Matrix.of fun i l => if i.val < j then 0 else MvPolynomial.X (i, l)
lemma ZmatP_eval (j : ℕ) (A : RMat (m + 1)) :
    (ZmatP j).map (MvPolynomial.eval fun ij : Fin (m + 1) × Fin (m + 1) => A ij.1 ij.2) =
      Zmat j A := by
  ext i l
  simp only [ZmatP, Zmat, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp
lemma integrable_coeff_gram (j c : ℕ) :
    Integrable (fun A : RMat (m + 1) => ((Zmat j A)ᵀ * Zmat j A).charpoly.coeff c)
      (gaussMat (m + 1)) := by
  have h := memLp_mvPolynomial (((ZmatP (m := m) j)ᵀ * ZmatP j).charpoly.coeff c) 1
    (by simp)
  have h' := memLp_one_iff_integrable.1 h
  convert h' using 2 with A
  rw [← ZmatP_eval j A, ← Matrix.transpose_map, ← Matrix.map_mul]
  have h1 := Matrix.charpoly_map ((ZmatP (m := m) j)ᵀ * ZmatP j)
    (MvPolynomial.eval fun ij : Fin (m + 1) × Fin (m + 1) => A ij.1 ij.2)
  exact (congrArg (fun p : ℝ[X] => p.coeff c) h1).trans (coeff_map _ _)
lemma Zmat_full (A : RMat (m + 1)) : Zmat (m + 1) A = 0 := by
  ext i l
  simp only [Zmat, Matrix.of_apply, Matrix.zero_apply]
  rw [if_pos i.isLt]
lemma Zmat_one (A : RMat (m + 1)) : Zmat 1 A = A0 A := by
  ext i l
  simp only [Zmat, A0, Matrix.of_apply, Matrix.updateRow_apply]
  by_cases h : i = 0
  · subst h; simp
  · have : ¬ i.val < 1 := by
      intro h'; exact h (Fin.ext (by rw [Fin.val_zero]; omega))
    simp [h, this]
lemma Zmat_updateRow (j : ℕ) (hj : j < m + 1) (A : RMat (m + 1)) (a : Fin (m + 1) → ℝ) :
    Zmat j (A.updateRow ⟨j, hj⟩ a) = (Zmat (j + 1) A).updateRow ⟨j, hj⟩ a := by
  ext i l
  simp only [Zmat, Matrix.of_apply, Matrix.updateRow_apply]
  by_cases h : i = ⟨j, hj⟩
  · subst h; simp
  · have : i.val ≠ j := fun h' => h (Fin.ext h')
    simp only [h, if_false]
    have e : (i.val < j) ↔ (i.val < j + 1) := by omega
    by_cases h2 : i.val < j
    · simp [h2, e.1 h2]
    · have h3 : ¬ i.val < j + 1 := fun h' => h2 (e.2 h')
      simp [h2, h3]
lemma gram_Zmat_updateRow (j : ℕ) (hj : j < m + 1) (A : RMat (m + 1)) (a : Fin (m + 1) → ℝ) :
    (Zmat j (A.updateRow ⟨j, hj⟩ a))ᵀ * Zmat j (A.updateRow ⟨j, hj⟩ a) =
      (Zmat (j + 1) A)ᵀ * Zmat (j + 1) A + Matrix.vecMulVec a a := by
  rw [Zmat_updateRow]
  exact gram_updateRow _ _ (fun l => by simp [Zmat]) a
lemma integral_coeff_gram (k : ℕ) (hk : k ≤ m + 1) (c : ℕ) :
    ∫ A, ((Zmat (m + 1 - k) A)ᵀ * Zmat (m + 1 - k) A).charpoly.coeff c ∂gaussMat (m + 1) =
      (lstep^[k] (X ^ (m + 1))).coeff c := by
  induction k generalizing c with
  | zero =>
    simp only [Nat.sub_zero, Zmat_full, Matrix.transpose_zero, Matrix.zero_mul,
      Matrix.charpoly_zero, Fintype.card_fin, Function.iterate_zero, id_eq]
    simp
  | succ k ih =>
    have ih := fun c => ih (by omega) c
    set j := m + 1 - (k + 1) with hjdef
    have hj : j < m + 1 := by omega
    have hj1 : j + 1 = m + 1 - k := by omega
    rw [integral_gaussMat_row ⟨j, hj⟩ _ (integrable_coeff_gram j c)]
    simp_rw [gram_Zmat_updateRow j hj, integral_charpoly_coeff_rankOne]
    simp only [coeff_sub, coeff_derivative]
    rw [integral_sub (integrable_coeff_gram _ c)
      ((integrable_coeff_gram _ (c + 1)).mul_const _), integral_mul_const, hj1, ih c, ih (c + 1),
      Function.iterate_succ_apply']
    simp [lstep, coeff_derivative]
end Zrows
section ER
variable {m : ℕ}
lemma Rv_eq_sum (A : RMat (m + 1)) :
    Rv A = (-1 : ℝ) ^ (m + 1) * ∑ c ∈ Finset.range (m + 1),
      (c.factorial : ℝ) * ((Zmat 1 A)ᵀ * Zmat 1 A).charpoly.coeff (c + 1) := by
  unfold Rv
  rw [lagL_eq_sum _ (m + 1)]
  · simp only [coeff_divX, S0, Zmat_one]
  · rw [natDegree_divX_eq_natDegree_tsub_one, Matrix.charpoly_natDegree_eq_dim]
    simp
lemma integrable_Rv : Integrable (fun A : RMat (m + 1) => Rv A) (gaussMat (m + 1)) := by
  simp_rw [Rv_eq_sum]
  exact (integrable_finsetSum _ (fun c _ => (integrable_coeff_gram 1 (c + 1)).const_mul _)).const_mul _
lemma integral_Rv : ∫ A, Rv A ∂gaussMat (m + 1) = -((m.factorial : ℝ)) := by
  simp_rw [Rv_eq_sum]
  rw [integral_const_mul, integral_finsetSum _ (fun c _ =>
    (integrable_coeff_gram 1 (c + 1)).const_mul _)]
  have h1 : (1 : ℕ) = m + 1 - m := by omega
  have hc : ∀ c ∈ Finset.range (m + 1),
      ∫ A, (c.factorial : ℝ) * ((Zmat 1 A)ᵀ * Zmat 1 A).charpoly.coeff (c + 1) ∂gaussMat (m + 1) =
        (c.factorial : ℝ) * (divX (lstep^[m] (X ^ (m + 1)))).coeff c := by
    intro c _
    rw [integral_const_mul, coeff_divX]
    congr 1
    have := integral_coeff_gram (m := m) m (by omega) (c + 1)
    rwa [← h1] at this
  rw [Finset.sum_congr rfl hc, ← lagL_eq_sum]
  · have := aval_eq m (m + 1) (by omega)
    unfold aval at this
    rw [this]
    have e : m + 1 - m - 1 = 0 := by omega
    rw [e, Nat.factorial_zero]
    have hpow : (-1 : ℝ) ^ (m + 1) * (-1) ^ m = -1 := by
      rw [← pow_add, show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]; simp
    linear_combination (m.factorial : ℝ) * hpow
  · rw [natDegree_divX_eq_natDegree_tsub_one]
    have := natDegree_iter_le m (X ^ (m + 1) : ℝ[X])
    rw [natDegree_X_pow] at this
    omega
end ER
section Target
variable {m : ℕ}
lemma measurable_decPsi : Measurable decPsi := by
  unfold decPsi
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  fun_prop
lemma measurable_invCorner : Measurable (fun A : RMat (m + 1) => invCorner A) := by
  have e : (fun A : RMat (m + 1) => invCorner A) =
      fun A => (A * Aᵀ).det⁻¹ * (A * Aᵀ).adjugate 0 0 := by
    funext A
    simp [invCorner, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have hc : Continuous (fun A : RMat (m + 1) => A * Aᵀ) :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  exact (measurable_inv.comp hc.matrix_det.measurable).mul
    ((hc.matrix_adjugate.matrix_elem 0 0).measurable)
lemma abs_decPsi_le (V : ℝ) : |decPsi V| ≤ 1 := by
  unfold decPsi
  split_ifs
  · rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.2
    have : 0 ≤ 1 / (2 * V) := by positivity
    linarith
  · simp
lemma integrable_target :
    Integrable (fun A : RMat (m + 1) => witness A * decPsi (invCorner A)) (gaussMat (m + 1)) := by
  have hw := memLp_one_iff_integrable.1 (memLp_witness (m + 1) 1 (by simp))
  refine hw.mono ((continuous_witness (m + 1)).aestronglyMeasurable.mul
    (measurable_decPsi.comp measurable_invCorner).aestronglyMeasurable) (ae_of_all _ fun A => ?_)
  rw [norm_mul]
  calc ‖witness A‖ * ‖decPsi (invCorner A)‖ ≤ ‖witness A‖ * 1 := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        rw [Real.norm_eq_abs]; exact abs_decPsi_le _
    _ = ‖witness A‖ := mul_one _
lemma main_corr :
    Integrable (fun A : RMat (m + 1) => witness A * decPsi (invCorner A)) (gaussMat (m + 1)) ∧
    ∫ A, witness A * decPsi (invCorner A) ∂gaussMat (m + 1) =
      -((m.factorial : ℝ)) / (2 * Real.sqrt 2) := by
  refine ⟨integrable_target, ?_⟩
  rw [integral_gaussMat_row 0 _ integrable_target]
  have hae : ∀ᵐ A ∂gaussMat (m + 1),
      ∫ a, witness (A.updateRow 0 a) * decPsi (invCorner (A.updateRow 0 a)) ∂gvec (m + 1) =
        Rv A / (2 * Real.sqrt 2) := by
    filter_upwards [ae_wv_ne_zero] with A hA
    exact inner_corr A hA
  rw [integral_congr_ae hae, integral_div, integral_Rv]
end Target
end QMatVecLB.CO2.CORR
end
open QMatVecLB.CO2 in
theorem solution (n : ℕ) [NeZero n] :
    MeasureTheory.Integrable (fun A : QMatVecLB.ConvexOpt.RMat n => witness A * decPsi (invCorner A))
      (gaussMat n) ∧
    ∫ A, witness A * decPsi (invCorner A) ∂gaussMat n =
      -((n - 1).factorial : ℝ) / (2 * Real.sqrt 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne n)).symm⟩
  have h := QMatVecLB.CO2.CORR.main_corr (m := m)
  simpa using h
