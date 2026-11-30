-- Prove2me | solution 1 for LeeYangGap.SpectralGap.trace_three_insertion_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:24:17.341972+00:00
-- url     : https://prove2.me/submissions/83e77e12-e95f-49d0-98b6-37cb84700bee

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open LeeYangGap.SpectralGap

namespace HOLaux
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma entry_le (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  calc ‖A i j‖ = ‖(T (WithLp.toLp 2 (Pi.single j (1 : ℂ)))) i‖ := by
        rw [Matrix.toEuclideanCLM_toLp]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    _ ≤ ‖T (WithLp.toLp 2 (Pi.single j (1 : ℂ)))‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖(WithLp.toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ ι)‖ := T.le_opNorm _
    _ = ‖T‖ := by simp

lemma trace_norm_le (A : Matrix ι ι ℂ) : ‖Matrix.trace A‖ ≤ Fintype.card ι * ‖A‖ := by
  unfold Matrix.trace
  calc ‖∑ i, Matrix.diag A i‖ ≤ ∑ i, ‖Matrix.diag A i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ => entry_le A i i
    _ = _ := by simp

lemma diag_norm_le (d : ι → ℂ) (C : ℝ) (hC : 0 ≤ C) (hd : ∀ l, ‖d l‖ ≤ C) :
    ‖(Matrix.diagonal d : Matrix ι ι ℂ)‖ ≤ C := by
  rw [Matrix.l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg hC).2 hd

/-- base case: |Tr (A * diag q)| ≤ ‖A‖ ∑ q for q ≥ 0 -/
lemma base_le (A : Matrix ι ι ℂ) (q : ι → ℝ) (hq : ∀ l, 0 ≤ q l) :
    ‖Matrix.trace (A * Matrix.diagonal (fun l => (q l : ℂ)))‖ ≤ ‖A‖ * ∑ l, q l := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  calc ‖∑ l, A l l * (q l : ℂ)‖ ≤ ∑ l, ‖A l l * (q l : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ l, ‖A‖ * q l := Finset.sum_le_sum fun l _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq l)]
        exact mul_le_mul_of_nonneg_right (entry_le A l l) (hq l)
    _ = _ := by rw [Finset.mul_sum]


lemma trace_expand2 (A B : Matrix ι ι ℂ) (d e : ι → ℂ) :
    Matrix.trace (A * Matrix.diagonal d * B * Matrix.diagonal e) =
      ∑ l, ∑ m, A l m * d m * B m l * e l := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  simp [Matrix.diagonal_apply, mul_ite, ite_mul]

lemma trace_expand3 (A B C : Matrix ι ι ℂ) (d e g : ι → ℂ) :
    Matrix.trace (A * Matrix.diagonal d * B * Matrix.diagonal e * C * Matrix.diagonal g) =
      ∑ l, ∑ k, ∑ m, A l m * d m * B m k * e k * C k l * g l := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  simp [Matrix.diagonal_apply, mul_ite, ite_mul]

/-- complex powers of a positive vector -/
def dp (p : ι → ℝ) (z : ℂ) : ι → ℂ := fun l => Complex.exp (z * (Real.log (p l) : ℂ))

lemma dp_add (p : ι → ℝ) (z w : ℂ) : dp p (z + w) = fun l => dp p z l * dp p w l := by
  funext l; simp [dp, add_mul, Complex.exp_add]

lemma diag_dp_add (p : ι → ℝ) (z w : ℂ) :
    (Matrix.diagonal (dp p (z + w)) : Matrix ι ι ℂ) =
      Matrix.diagonal (dp p z) * Matrix.diagonal (dp p w) := by
  rw [Matrix.diagonal_mul_diagonal, dp_add]

lemma dp_zero (p : ι → ℝ) : (Matrix.diagonal (dp p 0) : Matrix ι ι ℂ) = 1 := by
  have : dp p 0 = fun _ => (1 : ℂ) := by funext l; simp [dp]
  rw [this]; exact Matrix.diagonal_one

lemma norm_dp (p : ι → ℝ) (z : ℂ) (l : ι) : ‖dp p z l‖ = Real.exp (z.re * Real.log (p l)) := by
  simp [dp, Complex.norm_exp]

lemma dp_real (p : ι → ℝ) (hp : ∀ l, 0 < p l) (a : ℝ) :
    dp p (a : ℂ) = fun l => ((p l ^ a : ℝ) : ℂ) := by
  funext l
  rw [Real.rpow_def_of_pos (hp l)]
  simp [dp, Complex.ofReal_exp, mul_comm]

lemma norm_diag_imag (p : ι → ℝ) (y : ℝ) :
    ‖(Matrix.diagonal (dp p (y * Complex.I)) : Matrix ι ι ℂ)‖ ≤ 1 :=
  diag_norm_le _ 1 zero_le_one fun l => by simp [norm_dp]

lemma dp_bound (p : ι → ℝ) (s : ℝ) (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ s) (l : ι) :
    ‖dp p z l‖ ≤ ∑ m, Real.exp (s * |Real.log (p m)|) := by
  rw [norm_dp]
  calc Real.exp (z.re * Real.log (p l)) ≤ Real.exp (s * |Real.log (p l)|) := by
        apply Real.exp_le_exp.2
        calc z.re * Real.log (p l) ≤ |z.re * Real.log (p l)| := le_abs_self _
          _ = z.re * |Real.log (p l)| := by rw [abs_mul, abs_of_nonneg h0]
          _ ≤ s * |Real.log (p l)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ ≤ _ := Finset.single_le_sum (f := fun m => Real.exp (s * |Real.log (p m)|))
          (fun m _ => (Real.exp_pos _).le) (Finset.mem_univ l)

lemma diag_dp_bound (p : ι → ℝ) (s : ℝ) (z : ℂ) (h0 : 0 ≤ z.re) (h1 : z.re ≤ s) :
    ‖(Matrix.diagonal (dp p z) : Matrix ι ι ℂ)‖ ≤ ∑ m, Real.exp (s * |Real.log (p m)|) :=
  diag_norm_le _ _ (Finset.sum_nonneg fun m _ => (Real.exp_pos _).le) (dp_bound p s z h0 h1)

/-- three lines with equal bounds -/
lemma interp (f : ℂ → ℂ) (s K : ℝ) (hs : 0 < s) (hf : Differentiable ℂ f)
    (hB : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 s))
    (h0 : ∀ y : ℝ, ‖f (y * Complex.I)‖ ≤ K) (h1 : ∀ y : ℝ, ‖f (s + y * Complex.I)‖ ≤ K)
    (t : ℝ) (ht0 : 0 ≤ t) (hts : t ≤ s) : ‖f t‖ ≤ K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (h0 0)
  have hmem : (t : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 s := by
    simp [Complex.HadamardThreeLines.verticalClosedStrip, ht0, hts]
  have := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (a := K) (b := K)
    hs hmem hf.diffContOnCl hB
    (fun z hz => by
      have hz' : z.re = 0 := hz
      have : z = (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hz']
      rw [this]; exact h0 _)
    (fun z hz => by
      have hz' : z.re = s := hz
      have : z = (s : ℂ) + (z.im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hz']
      rw [this]; exact h1 _)
  rw [← Real.rpow_add' hK (by simp)] at this
  simpa using this


section
variable (p : ι → ℝ) (hp : ∀ l, 0 < p l)
include hp

lemma H1 (A : Matrix ι ι ℂ) (a : ℝ) :
    ‖Matrix.trace (A * Matrix.diagonal (dp p a))‖ ≤ ‖A‖ * ∑ l, p l ^ a := by
  rw [dp_real p hp]
  exact base_le A (fun l => p l ^ a) fun l => Real.rpow_nonneg (hp l).le a

lemma H2 (A B : Matrix ι ι ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖Matrix.trace (A * Matrix.diagonal (dp p a) * B * Matrix.diagonal (dp p b))‖ ≤
      ‖A‖ * ‖B‖ * ∑ l, p l ^ (a + b) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    have := H1 p hp (A * B) 0
    simp only [Complex.ofReal_zero, dp_zero, mul_one] at this ⊢
    calc _ ≤ ‖A * B‖ * ∑ l, p l ^ (0 : ℝ) := this
      _ ≤ ‖A‖ * ‖B‖ * ∑ l, p l ^ (0 : ℝ) := by
          exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul A B)
            (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hp l).le _)
      _ = _ := by simp
  set s := a + b with hsdef
  set Cs := ∑ m, Real.exp (s * |Real.log (p m)|)
  let f : ℂ → ℂ := fun z =>
    Matrix.trace (A * Matrix.diagonal (dp p z) * B * Matrix.diagonal (dp p ((s : ℂ) - z)))
  have hfe : f = fun z => ∑ l, ∑ m, A l m * Complex.exp (z * (Real.log (p m) : ℂ)) * B m l *
      Complex.exp (((s : ℂ) - z) * (Real.log (p l) : ℂ)) := by
    funext z; simp only [f, trace_expand2]; rfl
  have hdiff : Differentiable ℂ f := by rw [hfe]; fun_prop
  have hB : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 s) := by
    refine ⟨Fintype.card ι * (‖A‖ * Cs * ‖B‖ * Cs), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz0, hz1⟩ := hz
    simp only [Function.comp]
    refine (trace_norm_le _).trans ?_
    gcongr
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have h1 := diag_dp_bound p s z hz0 hz1
    have h2 := diag_dp_bound p s ((s : ℂ) - z) (by simp; linarith) (by simp; linarith)
    calc _ ≤ ‖A * Matrix.diagonal (dp p z) * B‖ * ‖(Matrix.diagonal (dp p (↑s - z)) : Matrix ι ι ℂ)‖ :=
          le_refl _
      _ ≤ (‖A‖ * Cs * ‖B‖) * Cs := by
          gcongr
          · refine (Matrix.l2_opNorm_mul _ _).trans ?_
            gcongr
            exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
  have hsum0 : 0 ≤ ∑ l, p l ^ s := Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hp l).le _
  have key := interp f s (‖A‖ * ‖B‖ * ∑ l, p l ^ s) hs hdiff hB
    (fun y => by
      simp only [f]
      have e1 : ((s : ℂ) - y * Complex.I) = (-(y : ℂ)) * Complex.I + s := by ring
      rw [e1, diag_dp_add]
      have : A * Matrix.diagonal (dp p (↑y * Complex.I)) * B *
          (Matrix.diagonal (dp p (-(y:ℂ) * Complex.I)) * Matrix.diagonal (dp p s)) =
          (A * Matrix.diagonal (dp p (↑y * Complex.I)) * B *
            Matrix.diagonal (dp p (-(y:ℂ) * Complex.I))) * Matrix.diagonal (dp p s) := by
        simp [mul_assoc]
      rw [this]
      refine (H1 p hp _ s).trans ?_
      gcongr
      have hu := norm_diag_imag p y
      have hv := norm_diag_imag p (-y)
      simp only [Complex.ofReal_neg] at hv
      calc _ ≤ ‖A * Matrix.diagonal (dp p (↑y * Complex.I)) * B‖ *
            ‖(Matrix.diagonal (dp p (-(y:ℂ) * Complex.I)) : Matrix ι ι ℂ)‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖A‖ * 1 * ‖B‖) * 1 := by
          gcongr
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          gcongr
          exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
        _ = _ := by ring)
    (fun y => by
      simp only [f]
      have e1 : ((s : ℂ) - (s + y * Complex.I)) = (-(y : ℂ)) * Complex.I := by ring
      rw [e1, diag_dp_add]
      set U := (Matrix.diagonal (dp p (↑y * Complex.I)) : Matrix ι ι ℂ)
      set V := (Matrix.diagonal (dp p (-(y:ℂ) * Complex.I)) : Matrix ι ι ℂ)
      set D := (Matrix.diagonal (dp p s) : Matrix ι ι ℂ)
      have : Matrix.trace (A * (D * U) * B * V) = Matrix.trace ((U * B * V * A) * D) := by
        rw [show A * (D * U) * B * V = (A * D) * (U * B * V) by simp [mul_assoc],
          Matrix.trace_mul_comm]
        simp [mul_assoc]
      rw [this]
      refine (H1 p hp _ s).trans ?_
      gcongr
      have hu := norm_diag_imag p y
      have hv := norm_diag_imag p (-y)
      simp only [Complex.ofReal_neg] at hv
      calc ‖U * B * V * A‖ ≤ ‖U * B * V‖ * ‖A‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ((1 * ‖B‖) * 1) * ‖A‖ := by
          gcongr
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          gcongr
          exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
        _ = _ := by ring)
    a ha (by linarith)
  have e2 : ((s : ℂ) - a) = (b : ℂ) := by rw [hsdef]; push_cast; ring
  simpa only [f, e2] using key

lemma H3 (A B C : Matrix ι ι ℂ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ‖Matrix.trace (A * Matrix.diagonal (dp p a) * B * Matrix.diagonal (dp p b) * C *
        Matrix.diagonal (dp p c))‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ∑ l, p l ^ (a + b + c) := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hs | hs
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0 hb0
    have := H2 p hp (A * B) C 0 c le_rfl hc
    simp only [Complex.ofReal_zero, dp_zero, mul_one] at this ⊢
    calc _ ≤ ‖A * B‖ * ‖C‖ * ∑ l, p l ^ ((0 : ℝ) + c) := this
      _ ≤ ‖A‖ * ‖B‖ * ‖C‖ * ∑ l, p l ^ ((0 : ℝ) + c) := by
          apply mul_le_mul_of_nonneg_right _
            (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hp l).le _)
          exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul A B) (norm_nonneg _)
      _ = _ := by simp
  set s := a + b with hsdef
  set Cs := ∑ m, Real.exp (s * |Real.log (p m)|)
  set D3 := (Matrix.diagonal (dp p c) : Matrix ι ι ℂ)
  let f : ℂ → ℂ := fun z =>
    Matrix.trace (A * Matrix.diagonal (dp p z) * B * Matrix.diagonal (dp p ((s : ℂ) - z)) * C * D3)
  have hfe : f = fun z => ∑ l, ∑ k, ∑ m, A l m * Complex.exp (z * (Real.log (p m) : ℂ)) * B m k *
      Complex.exp (((s : ℂ) - z) * (Real.log (p k) : ℂ)) * C k l * dp p c l := by
    funext z; simp only [f, D3, trace_expand3]; rfl
  have hdiff : Differentiable ℂ f := by rw [hfe]; fun_prop
  have hB : BddAbove ((norm ∘ f) '' Complex.HadamardThreeLines.verticalClosedStrip 0 s) := by
    refine ⟨Fintype.card ι * (‖A‖ * Cs * ‖B‖ * Cs * ‖C‖ * ‖D3‖), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz0, hz1⟩ := hz
    simp only [Function.comp]
    refine (trace_norm_le _).trans ?_
    gcongr
    have h1 := diag_dp_bound p s z hz0 hz1
    have h2 := diag_dp_bound p s ((s : ℂ) - z) (by simp; linarith) (by simp; linarith)
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    gcongr
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    gcongr
    exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
  have key := interp f s (‖A‖ * ‖B‖ * ‖C‖ * ∑ l, p l ^ (s + c)) hs hdiff hB
    (fun y => by
      simp only [f]
      have e1 : ((s : ℂ) - y * Complex.I) = (-(y : ℂ)) * Complex.I + s := by ring
      rw [e1, diag_dp_add]
      set U := (Matrix.diagonal (dp p (↑y * Complex.I)) : Matrix ι ι ℂ)
      set V := (Matrix.diagonal (dp p (-(y:ℂ) * Complex.I)) : Matrix ι ι ℂ)
      have : A * U * B * (V * Matrix.diagonal (dp p s)) * C * D3 =
          (A * U * B * V) * Matrix.diagonal (dp p s) * C * D3 := by
        simp [mul_assoc]
      rw [this]
      refine (H2 p hp _ C s c (by linarith) hc).trans ?_
      have hu := norm_diag_imag p y
      have hv := norm_diag_imag p (-y)
      simp only [Complex.ofReal_neg] at hv
      apply mul_le_mul_of_nonneg_right _
        (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hp l).le _)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc ‖A * U * B * V‖ ≤ ‖A * U * B‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖A‖ * 1 * ‖B‖) * 1 := by
          gcongr
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          gcongr
          exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
        _ = _ := by ring)
    (fun y => by
      simp only [f]
      have e1 : ((s : ℂ) - (s + y * Complex.I)) = (-(y : ℂ)) * Complex.I := by ring
      rw [e1, diag_dp_add]
      set U := (Matrix.diagonal (dp p (↑y * Complex.I)) : Matrix ι ι ℂ)
      set V := (Matrix.diagonal (dp p (-(y:ℂ) * Complex.I)) : Matrix ι ι ℂ)
      have : A * (Matrix.diagonal (dp p s) * U) * B * V * C * D3 =
          A * Matrix.diagonal (dp p s) * (U * B * V * C) * D3 := by
        simp [mul_assoc]
      rw [this]
      refine (H2 p hp A _ s c (by linarith) hc).trans ?_
      have hu := norm_diag_imag p y
      have hv := norm_diag_imag p (-y)
      simp only [Complex.ofReal_neg] at hv
      apply mul_le_mul_of_nonneg_right _
        (Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hp l).le _)
      rw [mul_assoc ‖A‖ ‖B‖]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      calc ‖U * B * V * C‖ ≤ ‖U * B * V‖ * ‖C‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ((1 * ‖B‖) * 1) * ‖C‖ := by
          gcongr
          refine (Matrix.l2_opNorm_mul _ _).trans ?_
          gcongr
          exact (Matrix.l2_opNorm_mul _ _).trans (by gcongr)
        _ = _ := by ring)
    a ha (by linarith)
  have e2 : ((s : ℂ) - a) = (b : ℂ) := by rw [hsdef]; push_cast; ring
  simpa only [f, e2] using key

end

end HOLaux

namespace HOLaux
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma conj_norm_le (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    ‖star (U : Matrix ι ι ℂ) * A * U‖ ≤ ‖A‖ := by
  rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]

theorem three_insertion (P : Operator ι) (hP : P.PosDef) (A B C : Operator ι) (a b c : ℕ) :
    ‖Matrix.trace (A * P ^ a * B * P ^ b * C * P ^ c)‖ ≤
      ‖A‖ * ‖B‖ * ‖C‖ * (Matrix.trace (P ^ (a + b + c))).re := by
  have hH := hP.isHermitian
  set U := hH.eigenvectorUnitary
  set ev := hH.eigenvalues
  have hpos : ∀ l, 0 < ev l := hP.eigenvalues_pos
  have hpow : ∀ k : ℕ, P ^ k =
      (U : Matrix ι ι ℂ) * Matrix.diagonal (dp ev ((k : ℝ) : ℂ)) * star (U : Matrix ι ι ℂ) := by
    intro k
    conv_lhs => rw [hH.spectral_theorem]
    rw [← map_pow, Matrix.diagonal_pow, Unitary.conjStarAlgAut_apply, dp_real ev hpos]
    have : (RCLike.ofReal ∘ hH.eigenvalues : ι → ℂ) ^ k = fun l => ((ev l ^ (k:ℝ) : ℝ) : ℂ) := by
      funext l; simp [ev, Real.rpow_natCast]
    rw [this]
  have hUU : star (U : Matrix ι ι ℂ) * U = 1 := Unitary.coe_star_mul_self U
  set Da := (Matrix.diagonal (dp ev ((a : ℝ) : ℂ)) : Matrix ι ι ℂ)
  set Db := (Matrix.diagonal (dp ev ((b : ℝ) : ℂ)) : Matrix ι ι ℂ)
  set Dc := (Matrix.diagonal (dp ev ((c : ℝ) : ℂ)) : Matrix ι ι ℂ)
  have htr : Matrix.trace (A * P ^ a * B * P ^ b * C * P ^ c) =
      Matrix.trace ((star (U : Matrix ι ι ℂ) * A * (U : Matrix ι ι ℂ)) * Da *
        (star (U : Matrix ι ι ℂ) * B * (U : Matrix ι ι ℂ)) * Db *
        (star (U : Matrix ι ι ℂ) * C * (U : Matrix ι ι ℂ)) * Dc) := by
    rw [hpow a, hpow b, hpow c]
    set Um := (U : Matrix ι ι ℂ)
    calc _ = Matrix.trace ((A * Um * Da * star Um * B * Um * Db *
            star Um * C * Um * Dc) * star Um) := by
          simp only [mul_assoc, Da, Db, Dc]
      _ = Matrix.trace (star Um * (A * Um * Da * star Um * B * Um *
            Db * star Um * C * Um * Dc)) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [mul_assoc]
  have hN : (Matrix.trace (P ^ (a + b + c))).re = ∑ l, ev l ^ ((a : ℝ) + b + c) := by
    rw [hpow, Matrix.trace_mul_comm, ← mul_assoc, hUU, one_mul, Matrix.trace_diagonal,
      dp_real ev hpos]
    simp only [Complex.re_sum, Complex.ofReal_re]
    push_cast; rfl
  rw [htr, hN]
  refine (H3 ev hpos _ _ _ a b c (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ?_
  have hs : 0 ≤ ∑ l, ev l ^ ((a : ℝ) + b + c) :=
    Finset.sum_nonneg fun l _ => Real.rpow_nonneg (hpos l).le _
  apply mul_le_mul_of_nonneg_right _ hs
  gcongr <;> exact conj_norm_le U _

end HOLaux

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Operator ι)
    (hP : P.PosDef) (A B C : Operator ι) (a b c : ℕ) :
    ‖Matrix.trace (A * P ^ a * B * P ^ b * C * P ^ c)‖ ≤
      ‖A‖ * ‖B‖ * ‖C‖ * (Matrix.trace (P ^ (a + b + c))).re :=
  HOLaux.three_insertion P hP A B C a b c
