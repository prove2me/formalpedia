-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P01.lemma3_spectralMoments
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:31:24.854559+00:00
-- url     : https://prove2.me/submissions/94eaf69a-6521-4a51-9383-c722a7735966

import Definitions.hex_82.hex_64.Def_QAlgorithms_Papers_Independent_Advance50_P01

noncomputable section

open Filter
open scoped Topology Matrix ComplexOrder ComplexConjugate

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P01

attribute [local instance] Classical.propDecidable

namespace L3Helpers

variable {I : Type} [Fintype I] [DecidableEq I]

lemma inner_eq (ψ φ : EuclideanSpace ℂ I) : inner ℂ ψ φ = ∑ k, conj (ψ k) * φ k := by
  simp [PiLp.inner_apply, mul_comm]

lemma pd_mul (ψ φ : EuclideanSpace ℂ I) :
    pureDensity ψ * pureDensity φ = inner ℂ ψ φ • Matrix.of (fun i j => ψ i * conj (φ j)) := by
  ext i j
  simp only [pureDensity, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    inner_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma pd_orth (b : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (x y : I) :
    pureDensity (b x) * pureDensity (b y) = if x = y then pureDensity (b x) else 0 := by
  rw [pd_mul]
  by_cases h : x = y
  · subst h
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.1 x]
    ext i j; simp [pureDensity]
  · rw [if_neg h, b.orthonormal.2 h, zero_smul]

lemma pd_sum (b : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) :
    ∑ x, pureDensity (b x) = 1 := by
  let U : Matrix I I ℂ := Matrix.of fun i x => b x i
  have h1 : Uᴴ * U = 1 := by
    ext x y
    have := (orthonormal_iff_ite.1 b.orthonormal) x y
    rw [inner_eq] at this
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← this]; rfl
  have h2 : U * Uᴴ = 1 := mul_eq_one_comm.1 h1
  rw [← h2]
  ext i j
  simp [U, Matrix.mul_apply, Matrix.sum_apply, pureDensity, Matrix.conjTranspose_apply]

lemma pd_trace_mul (ψ φ : EuclideanSpace ℂ I) :
    (pureDensity ψ * pureDensity φ).trace = ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [pd_mul, Matrix.trace_smul]
  have : (Matrix.of (fun i j => ψ i * conj (φ j))).trace = inner ℂ φ ψ := by
    simp [Matrix.trace, inner_eq, mul_comm]
  rw [this, smul_eq_mul, ← inner_conj_symm, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma pd_trace (b : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (x : I) :
    (pureDensity (b x)).trace = 1 := by
  have h := pd_trace_mul (b x) (b x)
  rw [pd_orth, if_pos rfl, inner_self_eq_norm_sq_to_K, b.orthonormal.1 x] at h
  simpa using h

lemma sum_law (b c : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (x : I) :
    ∑ y, ‖inner ℂ (c y) (b x)‖ ^ 2 = 1 := by
  rw [OrthonormalBasis.sum_sq_norm_inner_right, b.orthonormal.1 x]; simp

lemma aeval_decomp {M : Matrix I I ℂ} (r : SpectralDecomposition M) (p : Polynomial ℝ) :
    Polynomial.aeval M p = ∑ x, ((p.eval (r.values x) : ℝ) : ℂ) • pureDensity (r.basis x) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.aeval_C, Polynomial.eval_C, Algebra.algebraMap_eq_smul_one]
    rw [← Finset.smul_sum, pd_sum]
    rw [← Complex.coe_smul]
  | add p q hp hq =>
    simp only [map_add, Polynomial.eval_add, hp, hq, Complex.ofReal_add, add_smul,
      Finset.sum_add_distrib]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, h, Polynomial.aeval_X]
    have hR := r.reconstruct
    calc _ = (∑ x, ((Polynomial.eval (r.values x) (Polynomial.C a * Polynomial.X ^ n) : ℝ) : ℂ) •
          pureDensity (r.basis x)) * (∑ y, (r.values y : ℂ) • pureDensity (r.basis y)) :=
            congrArg _ hR
      _ = _ := ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    simp only [Matrix.smul_mul, Matrix.mul_smul, pd_orth, smul_ite, smul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul]
    congr 1
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    push_cast; ring

lemma cfc_decomp {M : Matrix I I ℂ} (r : SpectralDecomposition M) (hM : IsSelfAdjoint M)
    (f : ℝ → ℝ) :
    cfc f M = ∑ x, ((f (r.values x) : ℝ) : ℂ) • pureDensity (r.basis x) := by
  have hfin := Matrix.finite_real_spectrum (A := M)
  let S : Finset ℝ := hfin.toFinset ∪ Finset.univ.image r.values
  let p : Polynomial ℝ := Lagrange.interpolate S id f
  have hp : ∀ t ∈ S, p.eval t = f t := fun t ht =>
    Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) ht
  have h1 : cfc f M = cfc (fun t => p.eval t) M := by
    rw [cfc_eq_cfc_iff_eqOn hM (hfin.continuousOn _) (hfin.continuousOn _)]
    intro t ht
    exact (hp t (Finset.mem_union_left _ (hfin.mem_toFinset.2 ht))).symm
  rw [h1, cfc_polynomial p M hM, aeval_decomp r]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hp _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))]


lemma mulP_left (b : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (k : I → ℂ) (z : I) :
    pureDensity (b z) * (∑ x, k x • pureDensity (b x)) = k z • pureDensity (b z) := by
  rw [Finset.mul_sum]
  simp only [Matrix.mul_smul, pd_orth, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

lemma mulP_right (b : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (k : I → ℂ) (z : I) :
    (∑ x, k x • pureDensity (b x)) * pureDensity (b z) = k z • pureDensity (b z) := by
  rw [Finset.sum_mul]
  simp only [Matrix.smul_mul, pd_orth, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]

lemma sq_sum (b : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (k : I → ℂ) :
    (∑ x, k x • pureDensity (b x)) * (∑ x, k x • pureDensity (b x)) =
      ∑ x, (k x * k x) • pureDensity (b x) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.smul_mul, mulP_left, smul_smul]

lemma tr_P_sum (a b : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (k : I → ℂ) (x : I) :
    (pureDensity (a x) * ∑ y, k y • pureDensity (b y)).trace =
      ∑ y, k y * ((‖inner ℂ (b y) (a x)‖ ^ 2 : ℝ) : ℂ) := by
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, pd_trace_mul, smul_eq_mul]

end L3Helpers

open L3Helpers in
theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] (rho sigma : Matrix I I ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma)
    (hsupport : QAlgorithms.Papers.Independent.Information100.P71.SupportIncluded rho sigma)
    (r : SpectralDecomposition rho) (s : SpectralDecomposition sigma)
    (hmu : ∀ y, 0 < s.values y) :
    relativeEntropyNats rho sigma = spectralLogMean r s ∧
      relativeVarianceNats rho sigma = spectralVariance r s := by
  have hsr : IsSelfAdjoint rho := hrho.1.isHermitian
  have hss : IsSelfAdjoint sigma := hsigma.1.isHermitian
  have hl2 : Real.log 2 ≠ 0 := by positivity
  set c : I → I → ℝ := fun x y => ‖inner ℂ (s.basis y) (r.basis x)‖ ^ 2 with hc
  have hcsum : ∀ x, ∑ y, c x y = 1 := fun x => sum_law r.basis s.basis x
  have hlaw : ∀ x y, spectralLaw r s x y = r.values x * c x y := fun x y => rfl
  have hterm : ∀ x y, spectralLaw r s x y * spectralLogRatio r s x y =
      r.values x * c x y * (Real.log (r.values x) - Real.log (s.values y)) := by
    intro x y
    rw [hlaw]
    by_cases hx : r.values x = 0
    · simp [hx]
    · simp only [spectralLogRatio, hx, (hmu y).ne', or_self, if_false]
      rw [Real.log_div hx (hmu y).ne']
  -- Part 1
  have hD : relativeEntropyNats rho sigma =
      ∑ x, ∑ y, r.values x * c x y * (Real.log (r.values x) - Real.log (s.values y)) := by
    simp only [relativeEntropyNats,
      QAlgorithms.Papers.Independent.Dependency50.P36.relativeEntropyFinite]
    rw [mul_div_cancel₀ _ hl2]
    rw [cfc_decomp r hsr, cfc_decomp s hss]
    have h1 : rho * ∑ y, ((Real.log (s.values y) : ℝ) : ℂ) • pureDensity (s.basis y) =
        ∑ x, (r.values x : ℂ) • (pureDensity (r.basis x) *
          ∑ y, ((Real.log (s.values y) : ℝ) : ℂ) • pureDensity (s.basis y)) := by
      conv_lhs => rw [r.reconstruct]
      rw [Finset.sum_mul]
      simp only [Matrix.smul_mul]
    rw [h1, Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_sum]
    simp only [Matrix.trace_smul, tr_P_sum, pd_trace, smul_eq_mul]
    have : ∀ x, ∑ y, r.values x * c x y * (Real.log (r.values x) - Real.log (s.values y)) =
        r.values x * Real.log (r.values x) - r.values x * ∑ y, Real.log (s.values y) * c x y := by
      intro x
      rw [Finset.mul_sum, ← mul_one (r.values x * Real.log (r.values x)), ← hcsum x, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_sub_distrib]
    simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_one, mul_zero, sub_zero, zero_mul]
    rfl
  have hDm : relativeEntropyNats rho sigma = spectralLogMean r s := by
    rw [hD]; simp only [spectralLogMean, hterm]
  refine ⟨hDm, ?_⟩
  -- Part 2
  set Db := QAlgorithms.Papers.Independent.Dependency50.P36.relativeEntropyFinite rho sigma
    with hDb
  have hDDb : relativeEntropyNats rho sigma = Real.log 2 * Db := rfl
  let l : I → ℝ := fun x => Real.log (r.values x) / Real.log 2
  let m : I → ℝ := fun y => Real.log (s.values y) / Real.log 2 + Db
  have hA : QAlgorithms.Papers.Independent.Bridge50.P01.operatorLog2 rho =
      ∑ x, ((l x : ℝ) : ℂ) • pureDensity (r.basis x) := by
    simp only [QAlgorithms.Papers.Independent.Bridge50.P01.operatorLog2]
    rw [cfc_decomp r hsr]; rfl
  have hB : QAlgorithms.Papers.Independent.Bridge50.P01.operatorLog2 sigma + (Db : ℂ) • 1 =
      ∑ y, ((m y : ℝ) : ℂ) • pureDensity (s.basis y) := by
    simp only [QAlgorithms.Papers.Independent.Bridge50.P01.operatorLog2]
    rw [cfc_decomp s hss, ← pd_sum s.basis, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← add_smul]
    congr 1
    simp only [m, QAlgorithms.Papers.Independent.Information100.P80.log2]
    push_cast; ring
  set A := ∑ x, ((l x : ℝ) : ℂ) • pureDensity (r.basis x) with hAdef
  set B := ∑ y, ((m y : ℝ) : ℂ) • pureDensity (s.basis y) with hBdef
  have hsq : ∀ z, ∑ y, c z y * (l z - m y) ^ 2 =
      l z ^ 2 - 2 * l z * (∑ y, m y * c z y) + ∑ y, m y ^ 2 * c z y := by
    intro z
    have : ∑ y, c z y * (l z - m y) ^ 2 =
        ∑ y, (l z ^ 2 * c z y - 2 * l z * (m y * c z y) + m y ^ 2 * c z y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hcsum, mul_one]
  have hz : ∀ z, (pureDensity (r.basis z) * ((A - B) * (A - B))).trace =
      ((∑ y, c z y * (l z - m y) ^ 2 : ℝ) : ℂ) := by
    intro z
    have e : pureDensity (r.basis z) * ((A - B) * (A - B)) =
        pureDensity (r.basis z) * A * A - pureDensity (r.basis z) * A * B -
          pureDensity (r.basis z) * B * A + pureDensity (r.basis z) * (B * B) := by noncomm_ring
    have hPA : pureDensity (r.basis z) * A = ((l z : ℝ) : ℂ) • pureDensity (r.basis z) :=
      mulP_left r.basis (fun x => ((l x : ℝ) : ℂ)) z
    have hAP : A * pureDensity (r.basis z) = ((l z : ℝ) : ℂ) • pureDensity (r.basis z) :=
      mulP_right r.basis (fun x => ((l x : ℝ) : ℂ)) z
    have hBA : (pureDensity (r.basis z) * B * A).trace =
        ((l z : ℝ) : ℂ) * (pureDensity (r.basis z) * B).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hAP, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
    have hBB : B * B = ∑ y, (((m y : ℝ) : ℂ) * ((m y : ℝ) : ℂ)) • pureDensity (s.basis y) :=
      sq_sum s.basis _
    rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, hBA, hPA, Matrix.smul_mul,
      Matrix.smul_mul, hPA, smul_smul, Matrix.trace_smul, Matrix.trace_smul, pd_trace, hBB,
      hBdef, tr_P_sum, tr_P_sum, hsq]
    simp only [smul_eq_mul, c]
    push_cast
    ring
  have hTr : (rho * ((A - B) * (A - B))).trace =
      ((∑ z, r.values z * ∑ y, c z y * (l z - m y) ^ 2 : ℝ) : ℂ) := by
    rw [show rho * ((A - B) * (A - B)) =
        (∑ x, (r.values x : ℂ) • pureDensity (r.basis x)) * ((A - B) * (A - B)) from
        congrArg (· * ((A - B) * (A - B))) r.reconstruct]
    rw [Finset.sum_mul, Matrix.trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, hz, smul_eq_mul]
    push_cast; ring
  have hV : relativeVarianceNats rho sigma =
      (Real.log 2) ^ 2 * ∑ z, r.values z * ∑ y, c z y * (l z - m y) ^ 2 := by
    simp only [relativeVarianceNats, QAlgorithms.Papers.Independent.Bridge50.P01.relativeVariance]
    rw [← hDb, sub_sub, hA, hB, hTr, Complex.ofReal_re]
  rw [hV, spectralVariance, ← hDm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hlaw]
  by_cases hx : r.values x = 0
  · simp [hx]
  · simp only [spectralLogRatio, hx, (hmu y).ne', or_self, if_false]
    rw [Real.log_div hx (hmu y).ne', hDDb]
    simp only [l, m]
    field_simp
    ring
