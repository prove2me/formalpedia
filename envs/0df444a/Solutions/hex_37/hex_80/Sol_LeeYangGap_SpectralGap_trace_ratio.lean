-- Prove2me | solution 1 for LeeYangGap.SpectralGap.trace_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:29:59.148774+00:00
-- url     : https://prove2.me/submissions/85d6f7dc-3315-4f27-b2a4-cfac91f38f83

import Mathlib
import Definitions.hex_fc.hex_60.Def_LeeYangGap_SpectralGap_Analytic
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem TR_conj_diag_entry {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ)
    (d : ι → ℝ) (l : ι) :
    ((V * Matrix.diagonal (fun k => (d k : ℂ)) * star V) l l).re = ∑ k, ‖V l k‖ ^ 2 * d k := by
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def,
    show V l k * (d k : ℂ) * (starRingEnd ℂ) (V l k) = (d k : ℂ) * (V l k * (starRingEnd ℂ) (V l k))
      by ring, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [mul_comm, ← Complex.ofReal_pow]

theorem TR_conj_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y D : Matrix ι ι ℂ)
    (hYX : Y * X = 1) (hXY : X * Y = 1) (n : ℕ) :
    (X * D * Y) ^ n = X * D ^ n * Y := by
  induction n with
  | zero => simp [hXY]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc X * D ^ n * Y * (X * D * Y) = X * D ^ n * (Y * X) * D * Y := by
            simp only [mul_assoc]
      _ = X * (D ^ n * D) * Y := by rw [hYX, mul_one]; simp only [mul_assoc]

theorem TR_psd_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.PosSemidef) :
    ∃ U : Matrix ι ι ℂ, ∃ a : ι → ℝ, U * star U = 1 ∧ star U * U = 1 ∧ (∀ k, 0 ≤ a k) ∧
      A = U * Matrix.diagonal (fun k => (a k : ℂ)) * star U := by
  refine ⟨(hA.1.eigenvectorUnitary : Matrix ι ι ℂ), hA.1.eigenvalues,
    Matrix.mem_unitaryGroup_iff.mp hA.1.eigenvectorUnitary.2,
    Matrix.mem_unitaryGroup_iff'.mp hA.1.eigenvectorUnitary.2, hA.eigenvalues_nonneg, ?_⟩
  have := hA.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  simpa [Function.comp_def] using this

theorem TR_jensen_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Matrix ι ι ℂ)
    (hC : C.PosSemidef) (N : ℕ) (l : ι) :
    ((C l l).re) ^ N ≤ ((C ^ N) l l).re := by
  obtain ⟨V, c, h1, h2, hc, hspec⟩ := TR_psd_spectral C hC
  subst hspec
  have hpow : (V * Matrix.diagonal (fun k => (c k : ℂ)) * star V) ^ N =
      V * Matrix.diagonal (fun k => ((c k ^ N : ℝ) : ℂ)) * star V := by
    have e : (fun k => (c k : ℂ)) ^ N = fun k => ((c k ^ N : ℝ) : ℂ) := by
      funext k; simp
    rw [TR_conj_pow _ _ _ h2 h1, Matrix.diagonal_pow, e]
  have hw : ∑ k, ‖V l k‖ ^ 2 = 1 := by
    have := TR_conj_diag_entry V (fun _ => 1) l
    simp only [Complex.ofReal_one, mul_one] at this
    rw [← this]
    have e : Matrix.diagonal (fun _ : ι => (1 : ℂ)) = 1 := rfl
    rw [e, mul_one, h1]
    simp
  rw [hpow, TR_conj_diag_entry, TR_conj_diag_entry]
  exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _ (fun k _ => by positivity) hw
    (fun k _ => hc k) N

theorem TR_trace_pow_mono {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) (N : ℕ) :
    (Matrix.trace (A ^ N)).re ≤ (Matrix.trace (B ^ N)).re := by
  have hB : B.PosSemidef := by simpa using hA.add hBA
  obtain ⟨U, a, h1, h2, ha, hspec⟩ := TR_psd_spectral A hA
  subst hspec
  set D : Matrix ι ι ℂ := Matrix.diagonal (fun k => (a k : ℂ)) with hD
  set B' : Matrix ι ι ℂ := star U * B * U with hB'def
  have hB' : B'.PosSemidef := by
    have := hB.conjTranspose_mul_mul_same U
    rw [hB'def, Matrix.star_eq_conjTranspose]; exact this
  have eA : star U * (U * D * star U) * U = D := by
    simp only [← mul_assoc]
    rw [h2, one_mul, mul_assoc, h2, mul_one]
  have hdiff : (B' - D).PosSemidef := by
    have := hBA.conjTranspose_mul_mul_same U
    rw [← Matrix.star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, eA] at this
    exact this
  have hle : ∀ k, a k ≤ (B' k k).re := by
    intro k
    have := (Complex.nonneg_iff.mp (hdiff.diag_nonneg (i := k))).1
    simp [hD] at this
    linarith
  -- trace of A^N
  have htrA : (Matrix.trace ((U * D * star U) ^ N)).re = ∑ k, a k ^ N := by
    rw [TR_conj_pow _ _ _ h2 h1, Matrix.trace_mul_comm, ← mul_assoc, h2, one_mul, hD,
      Matrix.diagonal_pow, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [← Complex.ofReal_pow]
  have htrB : (Matrix.trace (B ^ N)).re = ∑ k, ((B' ^ N) k k).re := by
    have e : ∑ k, ((B' ^ N) k k).re = (Matrix.trace (B' ^ N)).re := by
      rw [Matrix.trace, Complex.re_sum]; rfl
    rw [e, hB'def, TR_conj_pow _ _ _ h1 h2, Matrix.trace_mul_comm, ← mul_assoc, h1, one_mul]
  rw [htrA, htrB]
  refine Finset.sum_le_sum fun k _ => ?_
  calc a k ^ N ≤ ((B' k k).re) ^ N := pow_le_pow_left₀ (ha k) (hle k) N
    _ ≤ ((B' ^ N) k k).re := TR_jensen_diag B' hB' N k

theorem TR_le_of_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : X.IsHermitian) (η : ℝ) (hη : ‖X‖ ≤ η) :
    ((η : ℂ) • (1 : Matrix ι ι ℂ) - X).PosSemidef := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hs : ((η : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast hη0)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hs.1.sub hX) fun x => ?_
  set v : EuclideanSpace ℂ ι := WithLp.toLp 2 x with hv
  set w : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (X *ᵥ x) with hw
  have hvw : inner ℂ v w = star x ⬝ᵥ (X *ᵥ x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  have hvv : inner ℂ v v = star x ⬝ᵥ x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hwn : ‖w‖ ≤ ‖X‖ * ‖v‖ := Matrix.l2_opNorm_mulVec X v
  have hre : (star x ⬝ᵥ (X *ᵥ x)).re ≤ ‖X‖ * ‖v‖ ^ 2 := by
    rw [← hvw]
    calc (inner ℂ v w).re ≤ ‖inner ℂ v w‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖w‖ := norm_inner_le_norm v w
      _ ≤ ‖v‖ * (‖X‖ * ‖v‖) := mul_le_mul_of_nonneg_left hwn (norm_nonneg _)
      _ = ‖X‖ * ‖v‖ ^ 2 := by ring
  have hvv' : (star x ⬝ᵥ x).re = ‖v‖ ^ 2 := by
    rw [← hvv]; exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  have hvvim : (star x ⬝ᵥ x).im = 0 := by
    rw [← hvv]; exact inner_self_im (𝕜 := ℂ) v
  have him : (star x ⬝ᵥ (X *ᵥ x)).im = 0 := hX.im_star_dotProduct_mulVec_self x
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, Complex.nonneg_iff]
  simp only [Complex.sub_re, Complex.sub_im, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, hvv', hvvim, him]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hη (sq_nonneg ‖v‖)]
  · ring

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P Q : Operator ι) (b η : ℝ) (hb : 0 < b)
    (hP : (P - (b : ℂ) • 1).PosSemidef)
    (hQ : (Q - (b : ℂ) • 1).PosSemidef) (hη : ‖P - Q‖ ≤ η)
    (N : ℕ) (hN : 1 ≤ N) :
    Real.exp (- (N : ℝ) * (η/b)) ≤ ((1 + η/b)^N)⁻¹ ∧
    ((1 + η/b)^N)⁻¹ ≤ (Matrix.trace (P^N)).re / (Matrix.trace (Q^N)).re ∧
    (Matrix.trace (P^N)).re / (Matrix.trace (Q^N)).re ≤ (1 + η/b)^N ∧
    (1 + η/b)^N ≤ Real.exp ((N : ℝ) * (η/b)) := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  set δ : ℝ := η / b with hδ
  have hδ0 : 0 ≤ δ := div_nonneg hη0 hb.le
  have hs : ((b : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast hb.le)
  have hPpsd : P.PosSemidef := by simpa using hP.add hs
  have hQpsd : Q.PosSemidef := by simpa using hQ.add hs
  -- positivity of the traces
  have hbtr : 0 < (Matrix.trace (((b : ℂ) • (1 : Matrix ι ι ℂ)) ^ N)).re := by
    rw [smul_pow, one_pow, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_pos (pow_pos hb N) (by exact_mod_cast Fintype.card_pos)
  have hPtr : 0 < (Matrix.trace (P ^ N)).re :=
    hbtr.trans_le (TR_trace_pow_mono _ _ hs hP N)
  have hQtr : 0 < (Matrix.trace (Q ^ N)).re :=
    hbtr.trans_le (TR_trace_pow_mono _ _ hs hQ N)
  -- the Loewner comparisons
  have hdec : ∀ (X Y : Operator ι), (Y - (b : ℂ) • 1).PosSemidef → ‖X - Y‖ ≤ η →
      X.PosSemidef → Y.PosSemidef →
      (Matrix.trace (X ^ N)).re ≤ (1 + δ) ^ N * (Matrix.trace (Y ^ N)).re := by
    intro X Y hY hXY hX hY'
    have h1 := TR_le_of_norm (X - Y) (hX.1.sub hY'.1) η hXY
    have h2 : ((δ : ℂ) • (Y - (b : ℂ) • 1)).PosSemidef := hY.smul (by exact_mod_cast hδ0)
    have h3 := h1.add h2
    have e : (η : ℂ) • (1 : Matrix ι ι ℂ) - (X - Y) + (δ : ℂ) • (Y - (b : ℂ) • 1) =
        ((1 + δ : ℝ) : ℂ) • Y - X := by
      have hδb : (δ : ℂ) * (b : ℂ) = (η : ℂ) := by
        rw [hδ]; push_cast; field_simp
      rw [smul_sub, smul_smul, hδb]
      push_cast
      rw [add_smul, one_smul]
      abel
    rw [e] at h3
    have := TR_trace_pow_mono _ _ hX h3 N
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
      at this
    exact this
  have hPQ := hdec P Q hQ hη hPpsd hQpsd
  have hQP := hdec Q P hP (by rwa [norm_sub_rev]) hQpsd hPpsd
  have hpos : 0 < (1 + δ) ^ N := by positivity
  have hexp : (1 + δ) ^ N ≤ Real.exp ((N : ℝ) * δ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp δ]) N
  refine ⟨?_, ?_, ?_, hexp⟩
  · rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ hpos hexp
  · rw [inv_le_iff_one_le_mul₀' hpos, mul_div_assoc', le_div_iff₀ hQtr, one_mul]
    exact hQP
  · rw [div_le_iff₀ hQtr]
    exact hPQ
