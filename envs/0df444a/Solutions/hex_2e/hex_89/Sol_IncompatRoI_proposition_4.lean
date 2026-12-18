-- Prove2me | solution 1 for IncompatRoI.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:49:02.499351+00:00
-- url     : https://prove2.me/submissions/c797c32f-138d-45f8-861f-846ccfc7e29e

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

open IncompatRoI

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

private lemma normE_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

private lemma norm_dot_le {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    ‖star v ⬝ᵥ w‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ := by
  have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  simpa [dotProduct_comm] using this

private lemma normE_sq_eq_re {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [normE_sq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

/-- Cauchy–Schwarz for finite sums of complex numbers, squared form. -/
private lemma cs_sum {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    ‖∑ i, v i * w i‖ ^ 2 ≤ (∑ i, ‖v i‖ ^ 2) * (∑ i, ‖w i‖ ^ 2) := by
  have h := norm_dot_le (fun i => star (v i)) w
  have h1 : star (fun i => star (v i)) ⬝ᵥ w = ∑ i, v i * w i := by
    simp [dotProduct]
  rw [h1] at h
  have h2 : ‖∑ i, v i * w i‖ ^ 2 ≤ (‖(WithLp.toLp 2 (fun i => star (v i)) : EuclideanSpace ℂ ι)‖ *
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, normE_sq, normE_sq] at h2
  simpa using h2

/-- Pythagoras for the component along a unit vector. -/
private lemma pyth {ι : Type} [Fintype ι] (x ψ : ι → ℂ) (hψ : ∑ a, ‖ψ a‖ ^ 2 = 1) :
    ∑ a, ‖x a - (∑ a', star (ψ a') * x a') * ψ a‖ ^ 2 =
      ∑ a, ‖x a‖ ^ 2 - ‖∑ a', star (ψ a') * x a'‖ ^ 2 := by
  set g := ∑ a', star (ψ a') * x a' with hg
  have hψψ : star ψ ⬝ᵥ ψ = 1 := by
    have := normE_sq_eq_re ψ
    rw [normE_sq, hψ] at this
    have him : (star ψ ⬝ᵥ ψ).im = 0 := by
      simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def]
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [Complex.mul_im]; ring
    exact Complex.ext (by simpa using this.symm) (by simpa using him)
  have hψx : star ψ ⬝ᵥ x = g := by simp [dotProduct, hg]
  have hxψ : star x ⬝ᵥ ψ = star g := by
    rw [hg, star_sum]; simp [dotProduct, mul_comm]
  have hexp : star (x - g • ψ) ⬝ᵥ (x - g • ψ) = star x ⬝ᵥ x - star g * g := by
    rw [star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, hψx, hxψ, hψψ]
    simp only [smul_eq_mul]
    ring
  have h1 := normE_sq_eq_re (x - g • ψ)
  have h2 := normE_sq_eq_re x
  rw [hexp] at h1
  rw [normE_sq] at h1 h2
  have h3 : (star g * g).re = ‖g‖ ^ 2 := by
    rw [Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [Complex.mul_re]
  have h4 : ∑ a, ‖(x - g • ψ) a‖ ^ 2 = ∑ a, ‖x a - g * ψ a‖ ^ 2 := by simp
  rw [← h4, h1, Complex.sub_re, h3, ← h2]

private lemma normsq_mul_conj (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `Σ_{a,b} |δ_{ab} − ψ_b ψ̄_a|² = d − 1` for a unit vector `ψ`. -/
private lemma sum_K_sq {A : Type} [Fintype A] [DecidableEq A] (ψ : A → ℂ)
    (hψ : ∑ a, ‖ψ a‖ ^ 2 = 1) :
    ∑ b, ∑ a, ‖(if a = b then (1 : ℂ) else 0) - ψ b * star (ψ a)‖ ^ 2 =
      (Fintype.card A : ℝ) - 1 := by
  have hterm : ∀ b a, ‖(if a = b then (1 : ℂ) else 0) - ψ b * star (ψ a)‖ ^ 2 =
      ‖ψ b‖ ^ 2 * ‖ψ a‖ ^ 2 + (if a = b then 1 - 2 * ‖ψ b‖ ^ 2 else 0) := by
    intro b a
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, if_pos rfl, normsq_mul_conj]
      rw [show (1 : ℂ) - ((‖ψ a‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖ψ a‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
    · rw [if_neg hab, if_neg hab, zero_sub, norm_neg, norm_mul, norm_star, mul_pow, add_zero]
  have h2 : ∀ b, ∑ a, (‖ψ b‖ ^ 2 * ‖ψ a‖ ^ 2 + (if a = b then 1 - 2 * ‖ψ b‖ ^ 2 else 0)) =
      1 - ‖ψ b‖ ^ 2 := by
    intro b
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hψ, mul_one, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    ring
  simp only [hterm, h2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hψ]

/-- The vector inequality behind the dual feasible point of Proposition 4. -/
private lemma vec_ineq {A : Type} [Fintype A] [DecidableEq A] (hd : 2 ≤ Fintype.card A)
    (ψ : A → ℂ) (hψ : ∑ a, ‖ψ a‖ ^ 2 = 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u : A × A → ℂ) :
    (1 - t) / (Fintype.card A : ℝ) ^ 2 * ‖∑ b, u (b, b)‖ ^ 2 +
        t / (1 + ((Fintype.card A : ℝ) - 1) * t) *
          ∑ b, ‖∑ a, star (ψ a) * u (b, a)‖ ^ 2 ≤
      1 / (Fintype.card A : ℝ) * ∑ b, ∑ a, ‖u (b, a)‖ ^ 2 := by
  set d : ℝ := (Fintype.card A : ℝ) with hd'
  have hd2 : (2 : ℝ) ≤ d := by rw [hd']; exact_mod_cast hd
  set g : A → ℂ := fun b => ∑ a, star (ψ a) * u (b, a) with hg
  set r : A → A → ℂ := fun b a => u (b, a) - g b * ψ a with hr
  set K : A → A → ℂ := fun b a => (if a = b then (1 : ℂ) else 0) - ψ b * star (ψ a) with hK
  set s2 : ℝ := ∑ b, ‖g b‖ ^ 2 with hs2
  set w2 : ℝ := ∑ b, ∑ a, ‖u (b, a)‖ ^ 2 with hw2
  -- Pythagoras
  have hr2 : ∑ b, ∑ a, ‖r b a‖ ^ 2 = w2 - s2 := by
    rw [hw2, hs2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact pyth (fun a => u (b, a)) ψ hψ
  have hs2le : s2 ≤ w2 := by
    have : 0 ≤ ∑ b, ∑ a, ‖r b a‖ ^ 2 := Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hs20 : 0 ≤ s2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- the orthogonality `Σ_a ψ̄_a r_{ba} = 0`
  have horth : ∀ b, ∑ a, star (ψ a) * r b a = 0 := by
    intro b
    have hψψ : ∑ a, star (ψ a) * ψ a = 1 := by
      have : ∀ a, star (ψ a) * ψ a = ((‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
        intro a; rw [mul_comm]; exact normsq_mul_conj _
      simp only [this]
      rw [← Complex.ofReal_sum, hψ, Complex.ofReal_one]
    simp only [hr, mul_sub, Finset.sum_sub_distrib]
    have : ∑ a, star (ψ a) * (g b * ψ a) = g b * ∑ a, star (ψ a) * ψ a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, hψψ, mul_one]
    simp [hg]
  -- the splitting of the diagonal sum
  have hsplit : ∑ b, u (b, b) = ∑ b, g b * ψ b + ∑ b, ∑ a, K b a * r b a := by
    have h1 : ∀ b, ∑ a, K b a * r b a = r b b := by
      intro b
      simp only [hK, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have : ∑ a, ψ b * star (ψ a) * r b a = ψ b * ∑ a, star (ψ a) * r b a := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
      rw [this, horth b, mul_zero, sub_zero]
    rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by simp only [hr]; ring
  -- Cauchy–Schwarz bounds
  have hc1 : ‖∑ b, g b * ψ b‖ ^ 2 ≤ s2 := by
    have := cs_sum g ψ
    rw [hψ, mul_one] at this
    exact this
  have hc2 : ‖∑ b, ∑ a, K b a * r b a‖ ^ 2 ≤ (d - 1) * (w2 - s2) := by
    have := cs_sum (fun p : A × A => K p.1 p.2) (fun p : A × A => r p.1 p.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at this
    rw [hr2, sum_K_sq ψ hψ] at this
    exact this
  -- combine
  set p := Real.sqrt s2 with hp
  set q := Real.sqrt (w2 - s2) with hq
  set sq := Real.sqrt (d - 1) with hsq
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hsq0 : 0 ≤ sq := Real.sqrt_nonneg _
  have hpp : p ^ 2 = s2 := Real.sq_sqrt hs20
  have hqq : q ^ 2 = w2 - s2 := Real.sq_sqrt (by linarith)
  have hss : sq ^ 2 = d - 1 := Real.sq_sqrt (by linarith)
  have hn1 : ‖∑ b, g b * ψ b‖ ≤ p := by
    rw [hp]; apply Real.le_sqrt_of_sq_le hc1
  have hn2 : ‖∑ b, ∑ a, K b a * r b a‖ ≤ sq * q := by
    rw [hsq, hq, ← Real.sqrt_mul (by linarith)]
    exact Real.le_sqrt_of_sq_le hc2
  have hdiag : ‖∑ b, u (b, b)‖ ≤ p + sq * q := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hn1 hn2)
  have hdiag2 : ‖∑ b, u (b, b)‖ ^ 2 ≤ (p + sq * q) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdiag 2
  have hα : 0 ≤ (1 - t) / d ^ 2 := div_nonneg (by linarith) (by positivity)
  have hD : 0 < 1 + (d - 1) * t := by nlinarith
  -- the 2×2 inequality
  have hquad : (1 - t) / d ^ 2 * (p + sq * q) ^ 2 + t / (1 + (d - 1) * t) * p ^ 2 ≤
      1 / d * (p ^ 2 + q ^ 2) := by
    have hdpos : 0 < d := by linarith
    obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = 1 + (d - 1) * t := ⟨_, rfl⟩
    rw [← hDdef]
    have hDpos : 0 < D := by rw [hDdef]; exact hD
    have e1 : (p + sq * q) ^ 2 = p ^ 2 + 2 * sq * p * q + (d - 1) * q ^ 2 := by
      rw [add_sq, mul_pow, hss]; ring
    have e2 : (D * q - (1 - t) * sq * p) ^ 2 =
        D ^ 2 * q ^ 2 - 2 * D * (1 - t) * sq * p * q + (1 - t) ^ 2 * (d - 1) * p ^ 2 := by
      rw [sub_sq, show ((1 - t) * sq * p) ^ 2 = (1 - t) ^ 2 * (d - 1) * p ^ 2 by
        rw [mul_pow, mul_pow, hss]]
      ring
    have key : 1 / d * (p ^ 2 + q ^ 2) - ((1 - t) / d ^ 2 * (p + sq * q) ^ 2 + t / D * p ^ 2) =
        (D * q - (1 - t) * sq * p) ^ 2 / (d ^ 2 * D) := by
      rw [e1, e2]
      have hd0 : d ≠ 0 := ne_of_gt hdpos
      have hD0 : D ≠ 0 := ne_of_gt hDpos
      field_simp
      rw [hDdef]
      ring
    have : 0 ≤ (D * q - (1 - t) * sq * p) ^ 2 / (d ^ 2 * D) := by positivity
    linarith
  calc (1 - t) / d ^ 2 * ‖∑ b, u (b, b)‖ ^ 2 + t / (1 + (d - 1) * t) * s2
      ≤ (1 - t) / d ^ 2 * (p + sq * q) ^ 2 + t / (1 + (d - 1) * t) * p ^ 2 := by
        rw [hpp]; linarith [mul_le_mul_of_nonneg_left hdiag2 hα]
    _ ≤ 1 / d * (p ^ 2 + q ^ 2) := hquad
    _ = 1 / d * w2 := by rw [hpp, hqq]; ring

/-- The unnormalized maximally entangled vector `|ϕ⟩ = Σ_a |a⟩|a⟩` on `A × A`. -/
private def phiV (A : Type) [DecidableEq A] : A × A → ℂ := fun p => if p.1 = p.2 then 1 else 0

private lemma ptraceLeft_sum {A : Type} [Fintype A] {m : ℕ}
    (M : Fin m → Matrix (A × A) (A × A) ℂ) :
    ptraceLeft (∑ i, M i) = ∑ i, ptraceLeft (M i) := by
  ext a a'
  simp only [ptraceLeft, Matrix.of_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

/-- The trace inequality behind the dual feasible point of Proposition 4. -/
private lemma trace_ineq {A : Type} [Fintype A] [DecidableEq A] (hd : 2 ≤ Fintype.card A)
    (ψ : A → ℂ) (hψ : ∑ a, ‖ψ a‖ ^ 2 = 1) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (C : Matrix (A × A) (A × A) ℂ) (hC : C.PosSemidef) :
    (1 - t) / (Fintype.card A : ℝ) ^ 2 * (star (phiV A) ⬝ᵥ (C *ᵥ phiV A)).re +
        t / (1 + ((Fintype.card A : ℝ) - 1) * t) * (star ψ ⬝ᵥ (ptraceLeft C *ᵥ ψ)).re ≤
      1 / (Fintype.card A : ℝ) * (C.trace).re := by
  obtain ⟨m, u, hu⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hC
  have h1 : (star (phiV A) ⬝ᵥ (C *ᵥ phiV A)).re = ∑ i, ‖∑ b, u i (b, b)‖ ^ 2 := by
    rw [hu, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e0 : star (phiV A) ⬝ᵥ (Matrix.vecMulVec (u i) (star (u i)) *ᵥ phiV A) =
        (star (phiV A) ⬝ᵥ u i) * (star (u i) ⬝ᵥ phiV A) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [e0]
    have e1 : star (phiV A) ⬝ᵥ u i = ∑ b, u i (b, b) := by
      simp only [dotProduct, phiV, Pi.star_apply, apply_ite star, star_one, star_zero, ite_mul,
        one_mul, zero_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq]; simp
    have e2 : star (u i) ⬝ᵥ phiV A = star (∑ b, u i (b, b)) := by
      simp only [dotProduct, phiV, Pi.star_apply, mul_ite, mul_one, mul_zero,
        Fintype.sum_prod_type, star_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq]; simp
    rw [e2, e1, normsq_mul_conj, Complex.ofReal_re]
  have h2 : (star ψ ⬝ᵥ (ptraceLeft C *ᵥ ψ)).re =
      ∑ i, ∑ b, ‖∑ a, star (ψ a) * u i (b, a)‖ ^ 2 := by
    rw [hu, ptraceLeft_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : star ψ ⬝ᵥ (ptraceLeft (Matrix.vecMulVec (u i) (star (u i))) *ᵥ ψ) =
        ∑ b, (∑ a, star (ψ a) * u i (b, a)) * star (∑ a, star (ψ a) * u i (b, a)) := by
      have lhs : star ψ ⬝ᵥ (ptraceLeft (Matrix.vecMulVec (u i) (star (u i))) *ᵥ ψ) =
          ∑ a, ∑ a', ∑ b, star (ψ a) * u i (b, a) * (star (u i (b, a')) * ψ a') := by
        simp only [dotProduct, Matrix.mulVec, ptraceLeft, Matrix.of_apply, Matrix.vecMulVec_apply,
          Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ =>
          Finset.sum_congr rfl fun b _ => ?_
        ring
      have rhs : ∑ b, (∑ a, star (ψ a) * u i (b, a)) * star (∑ a, star (ψ a) * u i (b, a)) =
          ∑ b, ∑ a, ∑ a', star (ψ a) * u i (b, a) * (star (u i (b, a')) * ψ a') := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [star_mul, star_star]
      rw [lhs, rhs]
      have swap1 : ∀ a, ∑ a', ∑ b, star (ψ a) * u i (b, a) * (star (u i (b, a')) * ψ a') =
          ∑ b, ∑ a', star (ψ a) * u i (b, a) * (star (u i (b, a')) * ψ a') :=
        fun a => Finset.sum_comm
      rw [Finset.sum_congr rfl fun a _ => swap1 a, Finset.sum_comm]
    rw [e, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [normsq_mul_conj, Complex.ofReal_re]
  have h3 : (C.trace).re = ∑ i, ∑ b, ∑ a, ‖u i (b, a)‖ ^ 2 := by
    rw [hu, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Pi.star_apply,
      Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [normsq_mul_conj, Complex.ofReal_re]
  rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => vec_ineq hd ψ hψ t ht0 ht1 (u i)

/-- Top eigen-data of a positive semidefinite matrix. -/
private lemma top_eig {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (E : Matrix A A ℂ) (hE : E.PosSemidef) :
    ∃ (μ : ℝ) (v : A → ℂ), (∑ a, ‖v a‖ ^ 2 = 1) ∧ E *ᵥ v = (μ : ℂ) • v ∧
      ((μ : ℂ) • (1 : Matrix A A ℂ) - E).PosSemidef ∧ 0 ≤ μ ∧ μ ≤ (E.trace).re ∧
      (E.trace).re ≤ (Fintype.card A : ℝ) * μ := by
  have hH := hE.isHermitian
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues Finset.univ_nonempty
  set μ := hH.eigenvalues i0 with hμ
  have hle : ∀ i, hH.eigenvalues i ≤ μ := fun i => hi0 i (Finset.mem_univ _)
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hE.eigenvalues_nonneg
  have htr : (E.trace).re = ∑ i, hH.eigenvalues i := by
    rw [hH.trace_eq_sum_eigenvalues, Complex.re_sum]; simp
  refine ⟨μ, ⇑(hH.eigenvectorBasis i0), ?_, ?_, ?_, hnn i0, ?_, ?_⟩
  · have hnorm : ‖hH.eigenvectorBasis i0‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i0
    have h2 := EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis i0)
    rw [hnorm, one_pow] at h2
    exact h2.symm
  · rw [hH.mulVec_eigenvectorBasis i0]
    ext a
    simp [hμ]
  · have h1 : (μ : ℂ) • (1 : Matrix A A ℂ) - E =
        Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary
          (Matrix.diagonal (fun i => ((μ - hH.eigenvalues i : ℝ) : ℂ))) := by
      conv_lhs => rw [hH.spectral_theorem]
      rw [← map_one (Unitary.conjStarAlgAut ℂ _ hH.eigenvectorUnitary), ← map_smul, ← map_sub]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [h1, Unitary.conjStarAlgAut_apply]
    have hd : (Matrix.diagonal (fun i => ((μ - hH.eigenvalues i : ℝ) : ℂ))).PosSemidef :=
      Matrix.PosSemidef.diagonal (fun i => by
        rw [Pi.zero_apply]
        exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hle i)))
    have := hd.mul_mul_conjTranspose_same (hH.eigenvectorUnitary : Matrix A A ℂ)
    simpa [Matrix.star_eq_conjTranspose] using this
  · rw [htr]
    exact Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i0)
  · rw [htr]
    calc ∑ i, hH.eigenvalues i ≤ ∑ _i : A, μ := Finset.sum_le_sum fun i _ => hle i
      _ = (Fintype.card A : ℝ) * μ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma one_add_ne' (r : ℝ) (hr : 0 ≤ r) : (1 + (r : ℂ)) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

/-- Upper bound on the robustness of measurement: `I(E) ≤ Σ_x λ_max(E^x) − 1`. -/
private lemma robMeas_le {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) (μ : X → ℝ)
    (hμE : ∀ x, ((μ x : ℂ) • (1 : Matrix A A ℂ) - E x).PosSemidef) (hμ0 : ∀ x, 0 ≤ μ x)
    (hS : 1 ≤ ∑ x, μ x) : robMeas E ≤ ∑ x, μ x - 1 := by
  set S := ∑ x, μ x with hSdef
  have hSpos : 0 < S := by linarith
  have key : ∀ r : ℝ, 0 < r → S ≤ 1 + r → robMeas E ≤ r := by
    intro r hr hSr
    unfold robMeas
    apply csInf_le ⟨0, fun y hy => hy.1⟩
    set q : X → ℝ := fun x => μ x / S with hq
    have hq0 : ∀ x, 0 ≤ q x := fun x => div_nonneg (hμ0 x) hSpos.le
    have hqsum : ∑ x, q x = 1 := by
      rw [hq]; simp only; rw [← Finset.sum_div, ← hSdef, div_self hSpos.ne']
    set N : X → Matrix A A ℂ := fun x =>
      (r : ℂ)⁻¹ • ((((1 + r) * q x : ℝ) : ℂ) • (1 : Matrix A A ℂ) - E x) with hN
    have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    refine ⟨hr.le, N, q, ⟨?_, ?_⟩, hq0, hqsum, ?_⟩
    · intro x
      have hc : 0 ≤ (1 + r) * q x - μ x := by
        rw [hq]; simp only
        rw [show (1 + r) * (μ x / S) - μ x = μ x * ((1 + r) / S - 1) by field_simp]
        apply mul_nonneg (hμ0 x)
        rw [sub_nonneg, le_div_iff₀ hSpos]; linarith
      have hdec : (((1 + r) * q x : ℝ) : ℂ) • (1 : Matrix A A ℂ) - E x =
          (((1 + r) * q x - μ x : ℝ) : ℂ) • (1 : Matrix A A ℂ) +
            ((μ x : ℂ) • (1 : Matrix A A ℂ) - E x) := by
        rw [Complex.ofReal_sub, sub_smul]; abel
      have h1 : ((((1 + r) * q x - μ x : ℝ) : ℂ) • (1 : Matrix A A ℂ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hc)
      have h2 := h1.add (hμE x)
      rw [← hdec] at h2
      have hri : (0 : ℂ) ≤ (r : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr hr.le)
      exact h2.smul hri
    · simp only [hN]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.sum_smul, hE.2]
      rw [show ∑ x, (((1 + r) * q x : ℝ) : ℂ) = ((1 + r : ℝ) : ℂ) by
        rw [← Complex.ofReal_sum, ← Finset.mul_sum, hqsum, mul_one]]
      rw [show ((1 + r : ℝ) : ℂ) • (1 : Matrix A A ℂ) - 1 = (r : ℂ) • 1 by
        push_cast; rw [add_smul, one_smul]; abel]
      rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
    · intro x
      have h1r := one_add_ne' r hr.le
      rw [inv_smul_eq_iff₀ h1r]
      simp only [hN]
      rw [smul_smul, mul_inv_cancel₀ hr0, one_smul, add_sub_cancel, smul_smul]
      congr 1
      push_cast
      ring
  apply le_of_forall_pos_le_add
  intro ε hε
  apply key (S - 1 + ε) (by linarith) (by linarith)

private lemma robMeas_nonneg {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
    (E : X → Matrix A A ℂ) : 0 ≤ robMeas E := by
  unfold robMeas
  exact Real.sInf_nonneg (fun r hr => hr.1)
/-- The map with Choi operator `C`: `ρ ↦ Σ_{r,r'} ρ_{rr'} C_{(·,r),(·,r')}`. -/
private noncomputable def choiInvP5 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (C : Matrix (B × A) (B × A) ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun ρ := Matrix.of fun b b' => ∑ r, ∑ r', ρ r r' * C (b, r) (b', r')
  map_add' ρ σ := by
    ext b b'
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext b b'
    simp [Finset.mul_sum, mul_assoc]

section P5

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma choiInvP5_apply (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) (b b' : B) :
    choiInvP5 C ρ b b' = ∑ r, ∑ r', ρ r r' * C (b, r) (b', r') := rfl

private lemma choi_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) : choi (choiInvP5 C) = C := by
  ext p q
  simp only [choi, Matrix.of_apply, choiInvP5_apply, Matrix.single_apply]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq']

private lemma choiInvP5_choi (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : choiInvP5 (choi Ψ) = Ψ := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  rw [choiInvP5_apply]
  conv_rhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum, Matrix.sum_apply, choi, Matrix.of_apply]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun r' _ => ?_))
  rw [show Matrix.single r r' (ρ r r') = ρ r r' • Matrix.single r r' (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, Matrix.smul_apply, smul_eq_mul]

private lemma choi_sum {X : Type} [Fintype X] (I : X → (Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ)) :
    choi (∑ x, I x) = ∑ x, choi (I x) := by
  ext p q
  simp [choi, LinearMap.sum_apply, Matrix.sum_apply]

private lemma choiInvP5_sum {X : Type} [Fintype X] (C : X → Matrix (B × A) (B × A) ℂ) :
    ∑ x, choiInvP5 (C x) = choiInvP5 (∑ x, C x) := by
  apply LinearMap.ext
  intro ρ
  ext b b'
  simp only [LinearMap.sum_apply, Matrix.sum_apply, choiInvP5_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma trace_choiInvP5 (C : Matrix (B × A) (B × A) ℂ) (ρ : Matrix A A ℂ) :
    (choiInvP5 C ρ).trace = ∑ r, ∑ r', ρ r r' * ptraceLeft C r r' := by
  simp only [Matrix.trace, Matrix.diag, choiInvP5_apply, ptraceLeft, Matrix.of_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Finset.sum_comm]

private lemma choi_psd_of_CP (Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΨ : IsCP Ψ) :
    (choi Ψ).PosSemidef := by
  let e := Fintype.equivFin A
  let w : (A × Fin (Fintype.card A)) → ℂ := fun p => if p.1 = e.symm p.2 then 1 else 0
  have hΩ : (Matrix.vecMulVec w (star w)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star w
  have h := hΨ (Fintype.card A) _ hΩ
  have heq : choi Ψ = (ampliate (Fin (Fintype.card A)) Ψ (Matrix.vecMulVec w (star w))).submatrix
      (Prod.map id e) (Prod.map id e) := by
    ext p q
    simp only [Matrix.submatrix_apply, Prod.map, ampliate, choi, Matrix.of_apply, id]
    have hm : Matrix.single p.2 q.2 (1 : ℂ) = Matrix.of fun a a' =>
        Matrix.vecMulVec w (star w) (a, e p.2) (a', e q.2) := by
      ext a a'
      simp only [Matrix.of_apply, Matrix.vecMulVec_apply, w, Matrix.single_apply, Pi.star_apply,
        Equiv.symm_apply_apply]
      by_cases h1 : a = p.2 <;> by_cases h2 : a' = q.2 <;> simp [h1, h2, eq_comm]
    rw [hm]
  rw [heq]
  exact h.submatrix _

/-- Entries of the congruence `K_iᴴ C K_i` used for complete positivity. -/
private lemma congr_entry (C : Matrix (B × A) (B × A) ℂ) {k : ℕ} (u : A × Fin k → ℂ)
    (p q : B × Fin k) :
    ((Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0)ᴴ *
        C * (Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (u (s.2, t.2)) else 0))
        p q =
      ∑ r, ∑ r', u (r, p.2) * C (p.1, r) (q.1, r') * star (u (r', q.2)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [apply_ite star, star_star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero]
  have hin : ∀ (y : B) (z : A), (∑ x2 : B, ∑ x3 : A, if x2 = p.1 then u (x3, p.2) * C (x2, x3) (y, z)
      else 0) = ∑ x3 : A, u (x3, p.2) * C (p.1, x3) (y, z) := by
    intro y z
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hin, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma CP_of_psd (C : Matrix (B × A) (B × A) ℂ) (hC : C.PosSemidef) :
    IsCP (choiInvP5 C) := by
  intro k X hX
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hX
  let K : Fin m → Matrix (B × A) (B × Fin k) ℂ := fun i =>
    Matrix.of fun (s : B × A) (t : B × Fin k) => if s.1 = t.1 then star (v i (s.2, t.2)) else 0
  have heq : ampliate (Fin k) (choiInvP5 C) X = ∑ i, (K i)ᴴ * C * K i := by
    ext p q
    rw [Matrix.sum_apply]
    simp only [K, congr_entry]
    simp only [ampliate, Matrix.of_apply, choiInvP5_apply, hv, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r' _ => Finset.sum_congr rfl (fun i _ => by ring))
  rw [heq]
  exact Matrix.posSemidef_sum _ (fun i _ => hC.conjTranspose_mul_mul_same (K i))

end P5

/-! ## General facts on Choi operators -/

section Gen

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

private lemma choi_inj {Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (h : choi Φ = choi Ψ) : Φ = Ψ := by
  rw [← choiInvP5_choi Φ, ← choiInvP5_choi Ψ, h]

private lemma isCP_iff (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : IsCP Φ ↔ (choi Φ).PosSemidef := by
  refine ⟨choi_psd_of_CP Φ, fun h => ?_⟩
  rw [← choiInvP5_choi Φ]
  exact CP_of_psd _ h

private lemma isTP_of_ptrace (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : ptraceLeft (choi Φ) = 1) :
    IsTP Φ := by
  intro ρ
  rw [← choiInvP5_choi Φ, trace_choiInvP5, h]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Matrix.trace, Matrix.diag]

private lemma ptrace_of_isTP (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (h : IsTP Φ) :
    ptraceLeft (choi Φ) = 1 := by
  ext r r'
  have h2 : ptraceLeft (choi Φ) r r' = (Φ (Matrix.single r r' 1)).trace := rfl
  rw [h2, h]
  by_cases hrr : r = r'
  · subst hrr; simp [Matrix.trace, Matrix.single_apply]
  · simp [Matrix.trace, Matrix.single_apply, Matrix.one_apply, hrr]

private lemma choi_smul_add (c r : ℂ) (Φ Ψ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) :
    choi (c • (Φ + r • Ψ)) = c • (choi Φ + r • choi Ψ) := by
  ext p q
  simp [choi]
  ring

end Gen

private lemma trace_mul_single' {A : Type} [Fintype A] [DecidableEq A] (K : Matrix A A ℂ) (a a' : A) :
    (K * Matrix.single a a' (1 : ℂ)).trace = K a' a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one,
    mul_zero]
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private lemma trace_mul_eq {A : Type} [Fintype A] [DecidableEq A] (K ρ : Matrix A A ℂ) :
    (K * ρ).trace = ∑ a, ∑ a', ρ a a' * K a' a := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring

private lemma isTP_comb {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (r : ℝ) (hr : 0 ≤ r) (Λ N : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hΛ : IsTP Λ) (hN : IsTP N) :
    IsTP ((1 + (r : ℂ))⁻¹ • (Λ + (r : ℂ) • N)) := by
  intro ρ
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Matrix.trace_smul, Matrix.trace_add,
    hΛ ρ, hN ρ, smul_eq_mul]
  have := one_add_ne' r hr
  field_simp


private lemma trace_eq_ptrace {A B : Type} [Fintype A] [Fintype B] (M : Matrix (B × A) (B × A) ℂ) :
    M.trace = ∑ a, ptraceLeft M a a := by
  simp only [Matrix.trace, Matrix.diag, ptraceLeft, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

private lemma choi_id_eq {A : Type} [Fintype A] [DecidableEq A] :
    choi (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) =
      Matrix.vecMulVec (phiV A) (star (phiV A)) := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  simp only [choi, Matrix.of_apply, LinearMap.id_apply, Matrix.single_apply, Matrix.vecMulVec_apply,
    phiV, Pi.star_apply]
  by_cases h1 : a = b <;> by_cases h2 : a' = b'
  · subst h1; subst h2; simp
  · subst h1
    have : ¬ b' = a' := fun h => h2 h.symm
    simp [h2, this]
  · subst h2
    have : ¬ b = a := fun h => h1 h.symm
    simp [h1, this]
  · have h1' : ¬ b = a := fun h => h1 h.symm
    have h2' : ¬ b' = a' := fun h => h2 h.symm
    simp [h1, h2, h1', h2']

private lemma dot_vecMulVec {ι : Type} [Fintype ι] (w u : ι → ℂ) :
    star w ⬝ᵥ (Matrix.vecMulVec u (star u) *ᵥ w) = (star w ⬝ᵥ u) * (star u ⬝ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

private lemma re_nonneg_of_psd {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ)
    (hP : P.PosSemidef) (w : ι → ℂ) : 0 ≤ (star w ⬝ᵥ (P *ᵥ w)).re :=
  (Complex.nonneg_iff.1 (hP.dotProduct_mulVec_nonneg w)).1

/-- The dual-feasible-point bound: every feasible `r` for `R(id, E)` is at least
`(√S − 1)² / (d − 1)`, where `S = Σ_x λ_max(E^x)`. -/
private lemma dual_bound {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
    (hd : 2 ≤ Fintype.card A) (E : X → Matrix A A ℂ) (μ : X → ℝ) (v : X → A → ℂ)
    (hv1 : ∀ x, ∑ a, ‖v x a‖ ^ 2 = 1) (hEv : ∀ x, E x *ᵥ v x = (μ x : ℂ) • v x)
    (hS1 : 1 ≤ ∑ x, μ x) (hSd : ∑ x, μ x ≤ (Fintype.card A : ℝ)) (r : ℝ)
    (hr : 0 ≤ r ∧ ∃ (N : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) (M : X → Matrix A A ℂ),
      IsChannel N ∧ IsPOVM M ∧
        ChannelPOVMCompatible (((1 + (r : ℂ))⁻¹) • (LinearMap.id + (r : ℂ) • N))
          (fun x => ((1 + (r : ℂ))⁻¹) • (E x + (r : ℂ) • M x))) :
    (Real.sqrt (∑ x, μ x) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ≤ r := by
  obtain ⟨hr0, N, M, hN, hM, I, hCP, hTP, hsum, htr⟩ := hr
  set d : ℝ := (Fintype.card A : ℝ) with hd'
  have hd2 : (2 : ℝ) ≤ d := by rw [hd']; exact_mod_cast hd
  set S := ∑ x, μ x with hSdef
  set cr : ℝ := (1 + r)⁻¹ with hcr
  have hcrpos : 0 < cr := by rw [hcr]; positivity
  have hc : (1 + (r : ℂ))⁻¹ = ((cr : ℝ) : ℂ) := by rw [hcr]; push_cast; ring
  set C : X → Matrix (A × A) (A × A) ℂ := fun x => choi (I x) with hC
  have hCpsd : ∀ x, (C x).PosSemidef := fun x => choi_psd_of_CP _ (hCP x)
  have hCsum' : ∑ x, C x = choi (((1 + (r : ℂ))⁻¹) • (LinearMap.id + (r : ℂ) • N)) := by
    rw [hC]; simp only; rw [← choi_sum, hsum]
  have hCsum : ∑ x, C x = (1 + (r : ℂ))⁻¹ •
      (choi (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) + (r : ℂ) • choi N) := by
    rw [hCsum', choi_smul_add]
  have hCtr : ∀ x, ptraceLeft (C x) = ((1 + (r : ℂ))⁻¹ • (E x + (r : ℂ) • M x))ᵀ := by
    intro x
    ext a a'
    have h2 : ptraceLeft (C x) a a' = ((I x) (Matrix.single a a' 1)).trace := rfl
    rw [h2, htr x, trace_mul_single', Matrix.transpose_apply]
  -- the parameter `t`
  have hsqS1 : 1 ≤ Real.sqrt S := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hS1
  have hsqSd : Real.sqrt S ≤ d := by
    rw [show d = Real.sqrt (d ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hd1 : 0 < d - 1 := by linarith
  set t : ℝ := (Real.sqrt S - 1) / (d - 1) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hd1.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hd1]; linarith
  have hD : 1 + (d - 1) * t = Real.sqrt S := by rw [ht]; field_simp; ring
  -- apply the trace inequality to each block and sum
  have hineq : ∀ x, (1 - t) / d ^ 2 * (star (phiV A) ⬝ᵥ (C x *ᵥ phiV A)).re +
      t / (1 + (d - 1) * t) * (star (star (v x)) ⬝ᵥ (ptraceLeft (C x) *ᵥ star (v x))).re ≤
      1 / d * ((C x).trace).re := by
    intro x
    have hψ : ∑ a, ‖(star (v x)) a‖ ^ 2 = 1 := by simpa using hv1 x
    exact trace_ineq hd (star (v x)) hψ t ht0 ht1 (C x) (hCpsd x)
  have hsum_ineq := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hineq x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ineq
  -- the first sum
  have hT1 : cr * d ^ 2 ≤ ∑ x, (star (phiV A) ⬝ᵥ (C x *ᵥ phiV A)).re := by
    have e : ∑ x, star (phiV A) ⬝ᵥ (C x *ᵥ phiV A) = star (phiV A) ⬝ᵥ ((∑ x, C x) *ᵥ phiV A) := by
      rw [Matrix.sum_mulVec, dotProduct_sum]
    have hpp : star (phiV A) ⬝ᵥ phiV A = (d : ℂ) := by
      have hp : ∀ p : A × A, star (phiV A p) * phiV A p = if p.1 = p.2 then 1 else 0 := by
        intro p; unfold phiV; split_ifs <;> simp
      rw [dotProduct]
      simp only [Pi.star_apply, hp, Fintype.sum_prod_type, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hd', Complex.ofReal_natCast]
    rw [← Complex.re_sum, e, hCsum, hc, choi_id_eq, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, dot_vecMulVec, hpp]
    have hN0 := re_nonneg_of_psd (choi N) (choi_psd_of_CP _ hN.1) (phiV A)
    have hpp' : star (phiV A) ⬝ᵥ phiV A = (d : ℂ) := hpp
    simp only [Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.mul_im]
    nlinarith [mul_nonneg hcrpos.le (mul_nonneg hr0 hN0)]
  -- the second sum
  have hT2 : cr * S ≤ ∑ x, (star (star (v x)) ⬝ᵥ (ptraceLeft (C x) *ᵥ star (v x))).re := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hvv : star (v x) ⬝ᵥ v x = 1 := by
      have h := hv1 x
      have : ∀ a, star (v x a) * v x a = ((‖v x a‖ ^ 2 : ℝ) : ℂ) := by
        intro a; rw [mul_comm]; exact normsq_mul_conj _
      simp only [dotProduct, Pi.star_apply, this]
      rw [← Complex.ofReal_sum, h, Complex.ofReal_one]
    have key : ∀ P : Matrix A A ℂ, star (star (v x)) ⬝ᵥ (Pᵀ *ᵥ star (v x)) =
        star (v x) ⬝ᵥ (P *ᵥ v x) := by
      intro P
      rw [star_star, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hCtr x, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul, hc,
      Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec,
      dotProduct_smul, key, key, hEv x, dotProduct_smul, hvv]
    have hM0 := re_nonneg_of_psd (M x) (hM.1 x) (v x)
    simp only [Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, mul_one, Complex.one_re,
      Complex.one_im, mul_zero]
    nlinarith [mul_nonneg hcrpos.le (mul_nonneg hr0 hM0)]
  -- the third sum
  have hT3 : ∑ x, ((C x).trace).re = d := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hCsum', trace_eq_ptrace]
    have hTP' : IsTP (((1 + (r : ℂ))⁻¹) • (LinearMap.id + (r : ℂ) • N)) :=
      isTP_comb r hr0 LinearMap.id N (fun _ => rfl) hN.2
    rw [ptrace_of_isTP _ hTP']
    simp [hd']
  rw [hT3] at hsum_ineq
  -- conclude
  have hβ : t / (1 + (d - 1) * t) = t / Real.sqrt S := by rw [hD]
  rw [hβ] at hsum_ineq
  have hsqpos : 0 < Real.sqrt S := by linarith
  have hSS : S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt (by linarith)).symm
  have h1 : (1 - t) / d ^ 2 * (cr * d ^ 2) ≤ (1 - t) / d ^ 2 *
      ∑ x, (star (phiV A) ⬝ᵥ (C x *ᵥ phiV A)).re :=
    mul_le_mul_of_nonneg_left hT1 (div_nonneg (by linarith) (by positivity))
  have h2 : t / Real.sqrt S * (cr * S) ≤ t / Real.sqrt S *
      ∑ x, (star (star (v x)) ⬝ᵥ (ptraceLeft (C x) *ᵥ star (v x))).re :=
    mul_le_mul_of_nonneg_left hT2 (div_nonneg ht0 hsqpos.le)
  have h3 : (1 - t) / d ^ 2 * (cr * d ^ 2) + t / Real.sqrt S * (cr * S) =
      cr * (1 - t + t * Real.sqrt S) := by
    have hd0 : d ≠ 0 := by linarith
    have e1 : (1 - t) / d ^ 2 * (cr * d ^ 2) = cr * (1 - t) := by field_simp
    have e2 : t / Real.sqrt S * (cr * S) = cr * (t * Real.sqrt S) := by
      obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt S := ⟨_, rfl⟩
      rw [← hq]
      have hqS : S = q * q := by rw [hq]; exact hSS
      have hq0 : q ≠ 0 := by rw [hq]; exact hsqpos.ne'
      rw [hqS]; field_simp
    rw [e1, e2]; ring
  have h4 : cr * (1 - t + t * Real.sqrt S) ≤ 1 := by
    have : 1 / d * d = 1 := by field_simp
    linarith
  have h5 : 1 - t + t * Real.sqrt S ≤ 1 + r := by
    rw [hcr] at h4
    have h1r : 0 < 1 + r := by linarith
    rw [inv_mul_le_iff₀ h1r] at h4
    linarith
  have h6 : (Real.sqrt S - 1) ^ 2 / (d - 1) = t * (Real.sqrt S - 1) := by
    rw [ht]; field_simp
  rw [h6]
  linarith

open scoped Kronecker

/-- The completely depolarizing channel `ρ ↦ Tr[ρ] 1/d`. -/
private noncomputable def depol (A : Type) [Fintype A] [DecidableEq A] :
    Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ :=
  (Matrix.traceLinearMap A ℂ ℂ).smulRight (((Fintype.card A : ℂ))⁻¹ • (1 : Matrix A A ℂ))

private lemma trace_single' {A : Type} [Fintype A] [DecidableEq A] (a a' : A) :
    (Matrix.single a a' (1 : ℂ)).trace = if a = a' then 1 else 0 := by
  have := trace_mul_single' (1 : Matrix A A ℂ) a a'
  rw [one_mul] at this
  rw [this, Matrix.one_apply]
  by_cases h : a = a'
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]

private lemma choi_depol {A : Type} [Fintype A] [DecidableEq A] :
    choi (depol A) = ((Fintype.card A : ℂ))⁻¹ • (1 : Matrix (A × A) (A × A) ℂ) := by
  ext ⟨b, a⟩ ⟨b', a'⟩
  simp only [choi, Matrix.of_apply, depol, LinearMap.smulRight_apply, Matrix.traceLinearMap_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, trace_single', Prod.mk.injEq]
  by_cases h1 : b = b' <;> by_cases h2 : a = a' <;> simp [h1, h2]

private lemma isChannel_depol {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] :
    IsChannel (depol A) := by
  have hd0 : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(isCP_iff _).mpr ?_, ?_⟩
  · rw [choi_depol]
    refine Matrix.PosSemidef.one.smul ?_
    rw [show ((Fintype.card A : ℂ))⁻¹ = (((Fintype.card A : ℝ))⁻¹ : ℝ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by positivity)
  · intro ρ
    simp only [depol, LinearMap.smulRight_apply, Matrix.traceLinearMap_apply, Matrix.trace_smul,
      Matrix.trace_one, smul_eq_mul]
    field_simp

/-- The point `r = 1` is feasible for `R(id_A, E)`: noise `(D, Tr[E^x]/d · 1)`. -/
private lemma feasible_one {A X : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype X]
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) :
    ∃ (N : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) (M : X → Matrix A A ℂ),
      IsChannel N ∧ IsPOVM M ∧
        ChannelPOVMCompatible (((1 + ((1 : ℝ) : ℂ))⁻¹) • (LinearMap.id + ((1 : ℝ) : ℂ) • N))
          (fun x => ((1 + ((1 : ℝ) : ℂ))⁻¹) • (E x + ((1 : ℝ) : ℂ) • M x)) := by
  set dN := Fintype.card A with hdN
  have hd0 : (dN : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hdpos : (0 : ℝ) < dN := by exact_mod_cast Fintype.card_pos
  set q0 : X → ℝ := fun x => (E x).trace.re / dN with hq0def
  have hq0 : ∀ x, 0 ≤ q0 x := fun x =>
    div_nonneg (Complex.nonneg_iff.1 (hE.1 x).trace_nonneg).1 hdpos.le
  have htrsum : ∑ x, (E x).trace.re = dN := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hE.2, Matrix.trace_one]; simp [hdN]
  have hqsum : ∑ x, q0 x = 1 := by
    rw [hq0def]; simp only; rw [← Finset.sum_div, htrsum, div_self hdpos.ne']
  set M : X → Matrix A A ℂ := fun x => ((q0 x : ℝ) : ℂ) • (1 : Matrix A A ℂ) with hMdef
  have hM : IsPOVM M := by
    refine ⟨fun x => Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (hq0 x)), ?_⟩
    rw [hMdef]; simp only
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hqsum, Complex.ofReal_one, one_smul]
  set c : ℂ := (1 + ((1 : ℝ) : ℂ))⁻¹ with hc
  have hc0 : (0 : ℂ) ≤ c := by
    rw [hc, show (1 + ((1 : ℝ) : ℂ))⁻¹ = (((1 + 1 : ℝ))⁻¹ : ℝ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num)
  have hdinv0 : (0 : ℂ) ≤ ((dN : ℂ))⁻¹ := by
    rw [show ((dN : ℂ))⁻¹ = (((dN : ℝ))⁻¹ : ℝ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by positivity)
  set C : X → Matrix (A × A) (A × A) ℂ := fun x =>
    c • (((dN : ℂ))⁻¹ • ((1 : Matrix A A ℂ) ⊗ₖ (E x)ᵀ) +
      ((q0 x : ℝ) : ℂ) • Matrix.vecMulVec (phiV A) (star (phiV A))) with hCdef
  have hCpsd : ∀ x, (C x).PosSemidef := by
    intro x
    have h1 : ((1 : Matrix A A ℂ) ⊗ₖ (E x)ᵀ).PosSemidef :=
      Matrix.PosSemidef.one.kronecker (hE.1 x).transpose
    have h2 : (Matrix.vecMulVec (phiV A) (star (phiV A))).PosSemidef :=
      Matrix.posSemidef_vecMulVec_self_star _
    exact ((h1.smul hdinv0).add (h2.smul (Complex.zero_le_real.mpr (hq0 x)))).smul hc0
  have hK : ∑ x, ((1 : Matrix A A ℂ) ⊗ₖ (E x)ᵀ) = 1 := by
    ext ⟨b, a⟩ ⟨b', a'⟩
    rw [Matrix.sum_apply]
    simp only [Matrix.kronecker_apply, Matrix.transpose_apply]
    rw [← Finset.mul_sum, ← Matrix.sum_apply, hE.2]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : b = b' <;> by_cases h2 : a = a'
    · subst h1; subst h2; simp
    · have h2' : ¬ a' = a := fun h => h2 h.symm
      simp [h1, h2, h2']
    · simp [h1]
    · simp [h1]
  have hCsum : ∑ x, C x =
      choi (c • (LinearMap.id + ((1 : ℝ) : ℂ) • depol A)) := by
    rw [choi_smul_add, choi_id_eq, choi_depol, hCdef]
    simp only
    rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, hK,
      ← Complex.ofReal_sum, hqsum, Complex.ofReal_one, one_smul, one_smul, add_comm]
  have hCtr : ∀ x, ptraceLeft (C x) = (c • (E x + ((1 : ℝ) : ℂ) • M x))ᵀ := by
    intro x
    ext a a'
    have hterm : ∀ b, C x (b, a) (b, a') = c * (((dN : ℂ))⁻¹ * E x a' a) +
        c * (((q0 x : ℝ) : ℂ) * (if b = a then (if b = a' then 1 else 0) else 0)) := by
      intro b
      have hP : (if b = a then (1 : ℂ) else 0) * star (if b = a' then (1 : ℂ) else 0) =
          if b = a then (if b = a' then 1 else 0) else 0 := by
        split_ifs <;> simp
      simp only [hCdef, Matrix.smul_apply, Matrix.add_apply, Matrix.kronecker_apply,
        Matrix.one_apply_eq, one_mul, Matrix.transpose_apply, Matrix.vecMulVec_apply, phiV,
        Pi.star_apply, smul_eq_mul, hP]
      ring
    simp only [ptraceLeft, Matrix.of_apply, hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.add_apply, hMdef, Matrix.one_apply, smul_eq_mul, Complex.ofReal_one, one_mul]
    rw [← hdN]
    field_simp
    by_cases h : a = a'
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h)]
  refine ⟨depol A, M, isChannel_depol, hM, fun x => choiInvP5 (C x),
    fun x => CP_of_psd _ (hCpsd x), ?_, ?_, ?_⟩
  · rw [choiInvP5_sum, hCsum, choiInvP5_choi]
    exact isTP_comb 1 zero_le_one LinearMap.id (depol A) (fun _ => rfl) isChannel_depol.2
  · rw [choiInvP5_sum, hCsum, choiInvP5_choi]
  · intro x ρ
    rw [trace_choiInvP5, trace_mul_eq]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    rw [hCtr x, Matrix.transpose_apply]

theorem solution {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
    (hd : 2 ≤ Fintype.card A) (E : X → Matrix A A ℂ) (hE : IsPOVM E) :
    (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ≤
      RoIChannelPOVM (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) E := by
  have hA : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  choose μ v hv1 hEv hμE hμ0 hμtr htrμ using fun x => top_eig (E x) (hE.1 x)
  have hd2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hd
  have htrsum : ∑ x, (E x).trace.re = (Fintype.card A : ℝ) := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, hE.2, Matrix.trace_one]; simp
  have hS1 : 1 ≤ ∑ x, μ x := by
    have h : ∑ x, (E x).trace.re ≤ ∑ x, (Fintype.card A : ℝ) * μ x :=
      Finset.sum_le_sum fun x _ => htrμ x
    rw [htrsum, ← Finset.mul_sum] at h
    nlinarith
  have hSd : ∑ x, μ x ≤ (Fintype.card A : ℝ) := by
    rw [← htrsum]; exact Finset.sum_le_sum fun x _ => hμtr x
  have hI0 := robMeas_nonneg E
  have hIle := robMeas_le E hE μ hμE hμ0 hS1
  have hmono : (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ≤
      (Real.sqrt (∑ x, μ x) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) := by
    apply div_le_div_of_nonneg_right _ (by linarith)
    have h1 : 1 ≤ Real.sqrt (robMeas E + 1) := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ robMeas E + 1 by linarith)
      rwa [Real.sqrt_one] at this
    have h2 : Real.sqrt (robMeas E + 1) ≤ Real.sqrt (∑ x, μ x) :=
      Real.sqrt_le_sqrt (by linarith)
    nlinarith
  refine hmono.trans ?_
  unfold RoIChannelPOVM
  apply le_csInf
  · exact ⟨1, zero_le_one, feasible_one E hE⟩
  · intro r hr
    exact dual_bound hd E μ v hv1 hEv hS1 hSd r hr
