-- Prove2me | solution 1 for ExtraConsensus.Sublinear.eq_3_17
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:14:58.862396+00:00
-- url     : https://prove2.me/submissions/77837a9f-2d16-4cbd-93cb-4e5a1f607b4e

import Mathlib
import Definitions.hex_58.hex_07.Def_ExtraConsensus_Sublinear_Model
import Theorems.hex_62.hex_32.Thm_ExtraConsensus_Sublinear_lemma_3_2

open ExtraConsensus.Sublinear Matrix

section CoCoercive

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma cc_hasDerivAt {g : E → ℝ} (hg : Differentiable ℝ g) (x y : E) (t : ℝ) :
    HasDerivAt (fun s => g (AffineMap.lineMap x y s))
      (inner ℝ (gradient g (AffineMap.lineMap x y t)) (y - x)) t := by
  have h := (hg (AffineMap.lineMap x y t)).hasFDerivAt.comp_hasDerivAt t
    (AffineMap.hasDerivAt_lineMap (a := x) (b := y) (x := t))
  rw [inner_gradient_left]
  exact h

lemma cc_first_order {g : E → ℝ} (hc : ConvexOn ℝ Set.univ g) (hg : Differentiable ℝ g)
    (x y : E) : g x + inner ℝ (gradient g x) (y - x) ≤ g y := by
  have hconv : ConvexOn ℝ Set.univ (g ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)) := by
    simpa using hc.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
  have h := hconv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one
    (cc_hasDerivAt hg x y 0)
  simp only [slope_def_field, Function.comp_apply, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, sub_zero, div_one] at h
  linarith

lemma cc_descent {g : E → ℝ} {L : ℝ} (hg : Differentiable ℝ g)
    (hL : ∀ a b, ‖gradient g a - gradient g b‖ ≤ L * ‖a - b‖) (x y : E) :
    g y ≤ g x + inner ℝ (gradient g x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  set d := y - x
  let ψ : ℝ → ℝ := fun t => g (AffineMap.lineMap x y t) - t * inner ℝ (gradient g x) d
    - L / 2 * t ^ 2 * ‖d‖ ^ 2
  have hψ : ∀ t, HasDerivAt ψ (inner ℝ (gradient g (AffineMap.lineMap x y t)) d
      - inner ℝ (gradient g x) d - L * t * ‖d‖ ^ 2) t := by
    intro t
    have h1 := cc_hasDerivAt hg x y t
    have h2 := (hasDerivAt_id t).mul_const (inner ℝ (gradient g x) d)
    have h3 := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖d‖ ^ 2)
    refine HasDerivAt.congr_deriv ((h1.sub h2).sub h3) ?_
    rw [show y - x = d from rfl, show (2 : ℕ) - 1 = 1 from rfl]
    push_cast
    ring
  have hanti : AntitoneOn ψ (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ => (hψ t).continuousAt.continuousWithinAt)
      (fun t _ => (hψ t).hasDerivWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have hsub : AffineMap.lineMap x y t - x = t • d := by
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]
    have hcs := real_inner_le_norm (gradient g (AffineMap.lineMap x y t) - gradient g x) d
    have hl := hL (AffineMap.lineMap x y t) x
    rw [hsub, norm_smul, Real.norm_of_nonneg ht.1.le] at hl
    rw [inner_sub_left] at hcs
    have := mul_le_mul_of_nonneg_right hl (norm_nonneg d)
    nlinarith
  have := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [ψ, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at this
  linarith

lemma cc_key {g : E → ℝ} {L : ℝ} (hLpos : 0 < L) (hc : ConvexOn ℝ Set.univ g)
    (hg : Differentiable ℝ g)
    (hL : ∀ a b, ‖gradient g a - gradient g b‖ ≤ L * ‖a - b‖) (a b : E) :
    g a + inner ℝ (gradient g a) (b - a)
      + 1 / (2 * L) * ‖gradient g b - gradient g a‖ ^ 2 ≤ g b := by
  set w := gradient g b - gradient g a with hw
  set y := b - (1 / L) • w
  have h1 := cc_first_order hc hg a y
  have h2 := cc_descent hg hL b y
  have e1 : y - a = (b - a) - (1 / L) • w := by simp [y]; abel
  have e2 : y - b = -((1 / L) • w) := by simp [y]
  rw [e1, inner_sub_right, inner_smul_right] at h1
  rw [e2, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity)] at h2
  have hww : inner ℝ (gradient g b) w - inner ℝ (gradient g a) w = ‖w‖ ^ 2 := by
    rw [← inner_sub_left, ← hw, real_inner_self_eq_norm_sq]
  have h3 : 1 / L * inner ℝ (gradient g b) w - 1 / L * inner ℝ (gradient g a) w =
      1 / L * ‖w‖ ^ 2 := by rw [← mul_sub, hww]
  have h4 : 1 / L * ‖w‖ ^ 2 = 2 * (1 / (2 * L) * ‖w‖ ^ 2) := by field_simp
  have : L / 2 * (1 / L * ‖w‖) ^ 2 = 1 / (2 * L) * ‖w‖ ^ 2 := by field_simp
  linarith

lemma cc_cocoercive {g : E → ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hc : ConvexOn ℝ Set.univ g)
    (hg : Differentiable ℝ g)
    (hL : ∀ a b, ‖gradient g a - gradient g b‖ ≤ L * ‖a - b‖) (a b : E) :
    inner ℝ (gradient g a - gradient g b) (gradient g a - gradient g b) ≤
      L * inner ℝ (a - b) (gradient g a - gradient g b) := by
  rw [real_inner_self_eq_norm_sq]
  rcases hL0.eq_or_lt with h0 | hpos
  · have := hL a b
    rw [← h0, zero_mul] at this
    have : ‖gradient g a - gradient g b‖ = 0 := le_antisymm this (norm_nonneg _)
    rw [this, ← h0]; simp
  · have k1 := cc_key hpos hc hg hL a b
    have k2 := cc_key hpos hc hg hL b a
    have hn : ‖gradient g a - gradient g b‖ = ‖gradient g b - gradient g a‖ := norm_sub_rev _ _
    have hi : inner ℝ (a - b) (gradient g a - gradient g b) =
        -(inner ℝ (gradient g a) (b - a) + inner ℝ (gradient g b) (a - b)) := by
      simp only [inner_sub_left, inner_sub_right, real_inner_comm a, real_inner_comm b]; ring
    rw [hi, hn]
    have hs : 1 / L * ‖gradient g b - gradient g a‖ ^ 2 ≤
        -(inner ℝ (gradient g a) (b - a) + inner ℝ (gradient g b) (a - b)) := by
      have h5 : 1 / L * ‖gradient g b - gradient g a‖ ^ 2 =
          1 / (2 * L) * ‖gradient g b - gradient g a‖ ^ 2 +
            1 / (2 * L) * ‖gradient g b - gradient g a‖ ^ 2 := by field_simp; ring
      rw [hn] at k2
      linarith
    have := mul_le_mul_of_nonneg_left hs hpos.le
    rw [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at this
    exact this

end CoCoercive

section Frob

variable {n p : ℕ}

lemma frob_sub_left (a b c : Stack n p) : frob (a - b) c = frob a c - frob b c := by
  simp [frob, inner_sub_left, Finset.sum_sub_distrib]

lemma frob_sub_right (a b c : Stack n p) : frob a (b - c) = frob a b - frob a c := by
  simp [frob, inner_sub_right, Finset.sum_sub_distrib]

lemma frob_add_left (a b c : Stack n p) : frob (a + b) c = frob a c + frob b c := by
  simp [frob, inner_add_left, Finset.sum_add_distrib]

lemma frob_add_right (a b c : Stack n p) : frob a (b + c) = frob a b + frob a c := by
  simp [frob, inner_add_right, Finset.sum_add_distrib]

lemma frob_neg_right (a b : Stack n p) : frob a (-b) = -frob a b := by
  simp [frob, inner_neg_right]

lemma frob_smul_left (t : ℝ) (a b : Stack n p) : frob (t • a) b = t * frob a b := by
  simp [frob, inner_smul_left, Finset.mul_sum]

lemma frob_smul_right (t : ℝ) (a b : Stack n p) : frob a (t • b) = t * frob a b := by
  simp [frob, inner_smul_right, Finset.mul_sum]

lemma frob_comm (a b : Stack n p) : frob a b = frob b a := by
  simp [frob, real_inner_comm]

lemma frob_self_nonneg (a : Stack n p) : 0 ≤ frob a a :=
  Finset.sum_nonneg fun i _ => real_inner_self_nonneg

lemma eq_zero_of_frob_self (a : Stack n p) (h : frob a a = 0) : a = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg (x := a i))).1 h
  funext i
  simpa using this i (Finset.mem_univ i)

lemma mix_sub (A : Matrix (Fin n) (Fin n) ℝ) (a b : Stack n p) :
    mix A (a - b) = mix A a - mix A b := by
  funext i; simp [mix, smul_sub, Finset.sum_sub_distrib]

lemma frob_mix_symm (S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (u v : Stack n p) :
    frob u (mix S v) = frob v (mix S u) := by
  have hS' : ∀ i j, S i j = S j i := fun i j => by
    rw [← Matrix.transpose_apply S j i, hS]
  simp only [frob, mix, inner_sum, inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hS' j i, real_inner_comm]

lemma polar (B : Stack n p → Stack n p → ℝ)
    (hsl : ∀ a b c, B (a - b) c = B a c - B b c) (hsr : ∀ a b c, B a (b - c) = B a b - B a c)
    (hc : ∀ a b, B a b = B b a) (a b c : Stack n p) :
    2 * B (a - b) (a - c) = B (a - b) (a - b) + B (a - c) (a - c) - B (b - c) (b - c) := by
  simp only [hsl, hsr]; rw [hc b a, hc c a, hc c b]; ring

lemma polar_frob (a b c : Stack n p) :
    2 * frob (a - b) (a - c) = frob (a - b) (a - b) + frob (a - c) (a - c) - frob (b - c) (b - c) :=
  polar frob frob_sub_left frob_sub_right frob_comm a b c

lemma polar_mix (S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (a b c : Stack n p) :
    2 * frob (a - b) (mix S (a - c)) =
      mnormSq S (a - b) + mnormSq S (a - c) - mnormSq S (b - c) := by
  unfold mnormSq
  exact polar (fun u v => frob u (mix S v)) (fun a b c => frob_sub_left a b (mix S c))
    (fun a b c => by rw [mix_sub, frob_sub_right])
    (fun a b => frob_mix_symm S hS a b) a b c

lemma frob_swap (a b : Stack n p) : frob (a - b) (a - b) = frob (b - a) (b - a) := by
  simp only [frob_sub_left, frob_sub_right]; rw [frob_comm b a]; ring

lemma mnormSq_swap (S : Matrix (Fin n) (Fin n) ℝ) (hS : Sᵀ = S) (a b : Stack n p) :
    mnormSq S (a - b) = mnormSq S (b - a) := by
  simp only [mnormSq, mix_sub, frob_sub_left, frob_sub_right]
  rw [frob_mix_symm S hS b a]; ring

lemma cc_sum (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ) (Lf : ℝ)
    (hA2 : ConvexLipschitzGrad f Lf) (a b : Stack n p) :
    frob (gradF f a - gradF f b) (gradF f a - gradF f b) ≤
      Lf * frob (a - b) (gradF f a - gradF f b) := by
  simp only [frob, gradF, Pi.sub_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    cc_cocoercive hA2.Lf_nonneg (hA2.convex i) (hA2.differentiable i) (hA2.lipschitz i) _ _

end Frob


theorem solution {n p : ℕ} (hn : 0 < n) (Gr : SimpleGraph (Fin n))
    (W Wt U : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (Lf α lmin : ℝ)
    (hA1 : MixingAssumption Gr W Wt) (hA2 : ConvexLipschitzGrad f Lf) (hA3 : SolutionExists f)
    (hUs : Uᵀ = U) (hUpsd : U.PosSemidef) (hU2 : U * U = Wt - W)
    (hα0 : 0 < α) (x0 : Stack n p) (qs xs : Stack n p) (hopt : IsOptimalPair U α f qs xs) :
    let x := extraIter α W Wt f x0
    let q := qSeq U x
    ∀ k : ℕ,
      0 ≤ zNormSq Wt (q k - qs) (x k - xs) - zNormSq Wt (q (k + 1) - qs) (x (k + 1) - xs)
        - zNormSq Wt (q k - q (k + 1)) (x k - x (k + 1))
        - 2 * mnormSq (1 + W - (2 : ℝ) • Wt) (x (k + 1) - xs)
        + α * Lf / 2 * frob (x k - x (k + 1)) (x k - x (k + 1)) := by
  intro x q k
  have h32 : mix (1 + W - (2 : ℝ) • Wt) (x (k + 1) - xs) + mix Wt (x (k + 1) - x k) =
      -(mix U (q (k + 1) - qs)) - α • (gradF f (x k) - gradF f xs) :=
    lemma_3_2 Gr W Wt U f α hA1 hUs hUpsd hU2 x0 qs xs hopt k
  set M : Matrix (Fin n) (Fin n) ℝ := 1 + W - (2 : ℝ) • Wt
  set d := x (k + 1) - xs
  set Dg := gradF f (x k) - gradF f xs
  have hq : q (k + 1) - q k = mix U (x (k + 1)) := by
    simp only [q, qSeq, Finset.sum_range_succ]; abel
  have hUd : mix U d = q (k + 1) - q k := by
    rw [hq, mix_sub, hopt.2.2, sub_zero]
  have key := congrArg (fun v => 2 * frob d v) h32
  simp only [frob_add_right, frob_sub_right, frob_neg_right, frob_smul_right] at key
  rw [frob_mix_symm U hUs d, hUd] at key
  have p1 := polar_frob (q (k + 1)) (q k) qs
  have p2 := polar_mix Wt hA1.symm_Wt (x (k + 1)) (x k) xs
  have e1 : frob (q k - q (k + 1)) (q k - q (k + 1)) = frob (q (k + 1) - q k) (q (k + 1) - q k) :=
    frob_swap _ _
  have e2 : mnormSq Wt (x k - x (k + 1)) = mnormSq Wt (x (k + 1) - x k) :=
    mnormSq_swap Wt hA1.symm_Wt _ _
  have e3 : frob (q (k + 1) - q k) (q (k + 1) - qs) = frob (q (k + 1) - qs) (q (k + 1) - q k) :=
    frob_comm _ _
  have e4 : frob (x (k + 1) - x k) (mix Wt (x (k + 1) - xs)) = frob d (mix Wt (x (k + 1) - x k)) :=
    frob_mix_symm Wt hA1.symm_Wt _ _
  have h310 := cc_sum f Lf hA2 (x k) xs
  have hsplit : d = (x (k + 1) - x k) + (x k - xs) := by simp [d]
  have hdg : frob d Dg = frob (x (k + 1) - x k) Dg + frob (x k - xs) Dg := by
    rw [hsplit, frob_add_left]
  have he : frob (x k - x (k + 1)) (x k - x (k + 1)) = frob (x (k + 1) - x k) (x (k + 1) - x k) :=
    frob_swap _ _
  have hgrad : 0 ≤ 2 * α * frob d Dg + α * Lf / 2 * frob (x k - x (k + 1)) (x k - x (k + 1)) := by
    rw [hdg, he]
    set E := x (k + 1) - x k
    have hE := frob_self_nonneg E
    rcases hA2.Lf_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0] at h310
      have hG : frob Dg Dg = 0 := le_antisymm (by simpa using h310) (frob_self_nonneg Dg)
      have := eq_zero_of_frob_self Dg hG
      rw [this]; simp [frob]; rw [← h0]; simp
    · have hy := frob_self_nonneg ((Lf / 2) • E + Dg)
      simp only [frob_add_left, frob_add_right, frob_smul_left, frob_smul_right] at hy
      rw [frob_comm Dg E] at hy
      have hm : 0 ≤ Lf * (frob E Dg + frob (x k - xs) Dg + Lf / 4 * frob E E) := by nlinarith
      have h4 := (mul_nonneg_iff_of_pos_left hpos).1 hm
      nlinarith [mul_nonneg hα0.le h4]
  have e5 : mnormSq M d = frob d (mix M d) := rfl
  have e6 : mnormSq Wt (x (k + 1) - xs) = mnormSq Wt d := rfl
  simp only [zNormSq]
  linarith

