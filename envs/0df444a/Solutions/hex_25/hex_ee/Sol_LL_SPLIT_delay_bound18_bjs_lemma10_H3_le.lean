-- Prove2me | solution 1 for LL_SPLIT_delay_bound18.bjs_lemma10_H3_le
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:13:44.298308+00:00
-- url     : https://prove2.me/submissions/36e059f6-475f-415c-9638-af4e2b404795

import Mathlib
import Definitions.hex_0a.hex_6f.Def_LL_SPLIT_delay_bound18_hS

open Real Finset Classical MeasureTheory Set

namespace Sol_LL_SPLIT_delay_bound18

open LL_SPLIT_delay_bound18

open Filter Topology

noncomputable def bjsP (x : ℝ) : ℝ := 24 + 154 * x + 102 * x ^ 2 + 19 * x ^ 3 + x ^ 4

noncomputable def bjsQ (x : ℝ) : ℝ := 120 * x + 240 * x ^ 2 + 120 * x ^ 3 + 20 * x ^ 4 + x ^ 5

lemma bjsQ_pos {x : ℝ} (hx : 0 < x) : 0 < bjsQ x := by unfold bjsQ; positivity

lemma bjsP_pos {x : ℝ} (hx : 0 < x) : 0 < bjsP x := by unfold bjsP; positivity

/-- `P/Q ≤ 1/x`, i.e. `x P ≤ Q`. -/
lemma bjs_xP_le_Q {x : ℝ} (hx : 0 < x) : x * bjsP x ≤ bjsQ x := by
  unfold bjsP bjsQ
  have : 0 ≤ x ^ 4 + 18 * x ^ 3 + 86 * x ^ 2 + 96 * x := by positivity
  nlinarith

lemma bjsP_hasDerivAt (x : ℝ) :
    HasDerivAt bjsP (154 + 204 * x + 57 * x ^ 2 + 4 * x ^ 3) x := by
  have h := (((((hasDerivAt_id' x).const_mul (154 : ℝ)).const_add (24 : ℝ)).fun_add
    ((hasDerivAt_pow 2 x).const_mul (102 : ℝ))).fun_add
    ((hasDerivAt_pow 3 x).const_mul (19 : ℝ))).fun_add (hasDerivAt_pow 4 x)
  show HasDerivAt (fun y => 24 + 154 * y + 102 * y ^ 2 + 19 * y ^ 3 + y ^ 4) _ x
  exact h.congr_deriv (by norm_num <;> ring)

lemma bjsQ_hasDerivAt (x : ℝ) :
    HasDerivAt bjsQ (120 + 480 * x + 360 * x ^ 2 + 80 * x ^ 3 + 5 * x ^ 4) x := by
  have h := (((((hasDerivAt_id' x).const_mul (120 : ℝ)).fun_add
    ((hasDerivAt_pow 2 x).const_mul (240 : ℝ))).fun_add
    ((hasDerivAt_pow 3 x).const_mul (120 : ℝ))).fun_add
    ((hasDerivAt_pow 4 x).const_mul (20 : ℝ))).fun_add (hasDerivAt_pow 5 x)
  show HasDerivAt (fun y => 120 * y + 240 * y ^ 2 + 120 * y ^ 3 + 20 * y ^ 4 + y ^ 5) _ x
  exact h.congr_deriv (by norm_num <;> ring)

lemma bjsH_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => -(3 * (bjsP y / bjsQ y * exp (-y))))
      (3 * exp (-x) * (1 / x + 2880 / (bjsQ x) ^ 2)) x := by
  have hQx := bjsQ_pos hx
  have hE : HasDerivAt (fun y => exp (-y)) (-exp (-x)) x :=
    ((hasDerivAt_id' x).fun_neg.exp).congr_deriv (by ring)
  have h := ((((bjsP_hasDerivAt x).fun_div (bjsQ_hasDerivAt x) hQx.ne').fun_mul hE).const_mul
    (3 : ℝ)).fun_neg
  refine h.congr_deriv ?_
  have hx0 : x ≠ 0 := hx.ne'
  have hq : (120 * x + 240 * x ^ 2 + 120 * x ^ 3 + 20 * x ^ 4 + x ^ 5) ≠ 0 := by
    have := hQx; unfold bjsQ at this; exact this.ne'
  unfold bjsP bjsQ
  field_simp
  ring

/-- The tail `∫_{a}^∞ h(t-1) dt` for `a ≥ 4`, bounded by the continued-fraction convergent. -/
lemma bjs_tail {a : ℝ} (ha : 4 ≤ a) :
    IntegrableOn (fun t => hS (t - 1)) (Ioi a) ∧
    ∫ t in Ioi a, hS (t - 1) ≤ 3 * (bjsP (a - 1) / bjsQ (a - 1)) * exp (-(a - 1)) := by
  set G : ℝ → ℝ := fun t => -(3 * (bjsP (t - 1) / bjsQ (t - 1) * exp (-(t - 1)))) with hG
  set g' : ℝ → ℝ := fun t => 3 * exp (-(t - 1)) * (1 / (t - 1) + 2880 / (bjsQ (t - 1)) ^ 2)
    with hg'
  have hderiv : ∀ t ∈ Ici a, HasDerivAt G (g' t) t := by
    intro t ht
    have hx : 0 < t - 1 := by simp only [Set.mem_Ici] at ht; linarith
    exact (bjsH_hasDerivAt hx).comp_sub_const t 1
  have hpos : ∀ t ∈ Ioi a, 0 ≤ g' t := by
    intro t ht
    have hx : 0 < t - 1 := by simp only [Set.mem_Ioi] at ht; linarith
    simp only [hg']; positivity
  have htend : Tendsto G atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ => t - 1) atTop atTop := by
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id
    have h1 : Tendsto (fun t : ℝ => 3 * exp (-(t - 1))) atTop (𝓝 0) := by
      have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsub).const_mul 3
      simpa using h2
    apply squeeze_zero_norm' _ h1
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have hx : 0 < t - 1 := by linarith
    have hQ := bjsQ_pos hx
    have hP := bjsP_pos hx
    have hPQ : bjsP (t - 1) / bjsQ (t - 1) ≤ 1 := by
      rw [div_le_one hQ]
      have := bjs_xP_le_Q hx
      nlinarith
    have hP0 : 0 ≤ bjsP (t - 1) / bjsQ (t - 1) := div_nonneg hP.le hQ.le
    have he := exp_pos (-(t - 1))
    show ‖-(3 * (bjsP (t - 1) / bjsQ (t - 1) * exp (-(t - 1))))‖ ≤ 3 * exp (-(t - 1))
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith
  have hg'int : IntegrableOn g' (Ioi a) := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend
  have hint_eq : ∫ t in Ioi a, g' t = 0 - G a :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend
  have heq : EqOn (fun t => hS (t - 1)) (fun t => 3 / (t - 1) * exp (-(t - 1))) (Ioi a) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    simp only [hS]
    rw [if_neg (by linarith), if_neg (by linarith)]
  have hle : ∀ t ∈ Ioi a, 3 / (t - 1) * exp (-(t - 1)) ≤ g' t := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    have hx : 0 < t - 1 := by linarith
    simp only [hg']
    have h0 : 0 ≤ 2880 / (bjsQ (t - 1)) ^ 2 := by positivity
    have he := exp_pos (-(t - 1))
    have : 3 / (t - 1) = 3 * (1 / (t - 1)) := by ring
    rw [this]
    nlinarith
  have hcont : ContinuousOn (fun t : ℝ => 3 / (t - 1) * exp (-(t - 1))) (Ioi a) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro t ht
      simp only [Set.mem_Ioi] at ht
      exact (sub_pos.2 (by linarith)).ne'
    · fun_prop
  have hexpl_int : IntegrableOn (fun t => 3 / (t - 1) * exp (-(t - 1))) (Ioi a) := by
    refine Integrable.mono' hg'int (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have hx : 0 < t - 1 := by simp only [Set.mem_Ioi] at ht; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hle t ht
  refine ⟨hexpl_int.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  calc ∫ t in Ioi a, 3 / (t - 1) * exp (-(t - 1)) ≤ ∫ t in Ioi a, g' t :=
        setIntegral_mono_on hexpl_int hg'int measurableSet_Ioi hle
    _ = 3 * (bjsP (a - 1) / bjsQ (a - 1)) * exp (-(a - 1)) := by
        rw [hint_eq]; simp only [hG]; ring

/-- On `(b, c] ⊆ (3, 4]` the integrand is `exp (-(t-1))`. -/
lemma bjs_mid {b c : ℝ} (hb : 3 ≤ b) (hbc : b ≤ c) (hc : c ≤ 4) :
    IntegrableOn (fun t => hS (t - 1)) (Ioc b c) ∧
    ∫ t in Ioc b c, hS (t - 1) = exp (-(b - 1)) - exp (-(c - 1)) := by
  have heq : EqOn (fun t => hS (t - 1)) (fun t => exp (-(t - 1))) (Ioc b c) := by
    intro t ht
    simp only [Set.mem_Ioc] at ht
    simp only [hS]
    rw [if_neg (by linarith), if_pos (by linarith)]
  have hint : IntegrableOn (fun t : ℝ => exp (-(t - 1))) (Ioc b c) :=
    (by fun_prop : Continuous (fun t : ℝ => exp (-(t - 1)))).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  refine ⟨hint.congr_fun heq.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hbc]
  have hd : ∀ x ∈ Set.uIcc b c, HasDerivAt (fun t : ℝ => -exp (-(t - 1))) (exp (-(x - 1))) x := by
    intro x _
    exact ((((hasDerivAt_id' x).sub_const (1 : ℝ)).fun_neg.exp).fun_neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous (fun t : ℝ => exp (-(t - 1)))).intervalIntegrable _ _)]
  ring

/-- On `(b, c]` with `c ≤ 3` the integrand is the constant `exp (-2)`. -/
lemma bjs_low {b c : ℝ} (hbc : b ≤ c) (hc : c ≤ 3) :
    IntegrableOn (fun t => hS (t - 1)) (Ioc b c) ∧
    ∫ t in Ioc b c, hS (t - 1) = (c - b) * exp (-2) := by
  have heq : EqOn (fun t => hS (t - 1)) (fun _ => exp (-2)) (Ioc b c) := by
    intro t ht
    simp only [Set.mem_Ioc] at ht
    simp only [hS]
    rw [if_pos (by linarith)]
  have hint : IntegrableOn (fun _ : ℝ => exp (-2 : ℝ)) (Ioc b c) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨hint.congr_fun heq.symm measurableSet_Ioc, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioc heq, ← intervalIntegral.integral_of_le hbc,
    intervalIntegral.integral_const, smul_eq_mul]

lemma bjs_split {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h1 : IntegrableOn f (Ioc a b))
    (h2 : IntegrableOn f (Ioi b)) :
    IntegrableOn f (Ioi a) ∧ ∫ t in Ioi a, f t = (∫ t in Ioc a b, f t) + ∫ t in Ioi b, f t := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi hab]
  exact ⟨h1.union h2, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h1 h2⟩

/-- Padé-type bound `2 - u ≤ (2 + u) e^{-u}` on `[0, 1]`. -/
lemma bjs_pade {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 2 - u ≤ (2 + u) * exp (-u) := by
  have hb : exp u ≤ 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 * 5 / 96 := by
    have := Real.exp_bound' h0 h1 (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  have h2 : (2 - u) * exp u ≤ 2 + u := by
    have hu2 : 0 ≤ 2 - u := by linarith
    calc (2 - u) * exp u ≤ (2 - u) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 * 5 / 96) :=
          mul_le_mul_of_nonneg_left hb hu2
      _ ≤ 2 + u := by nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5]
  have he : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hpos := exp_pos (-u)
  calc 2 - u = (2 - u) * exp u * exp (-u) := by rw [mul_assoc, he, mul_one]
    _ ≤ (2 + u) * exp (-u) := mul_le_mul_of_nonneg_right h2 hpos.le

/-- The shared tail `T = ∫_{4}^∞ h(t-1) dt ≤ (5994/7623) e^{-3}`. -/
lemma bjs_T :
    IntegrableOn (fun t => hS (t - 1)) (Ioi 4) ∧
    ∫ t in Ioi (4 : ℝ), hS (t - 1) ≤ 5994 / 7623 * exp (-3) := by
  obtain ⟨hi, hb⟩ := bjs_tail (le_refl (4 : ℝ))
  refine ⟨hi, ?_⟩
  have : 3 * (bjsP (4 - 1) / bjsQ (4 - 1)) * exp (-(4 - 1 : ℝ)) = 5994 / 7623 * exp (-3) := by
    norm_num [bjsP, bjsQ]
  linarith

lemma bjs_exp_facts :
    exp (-3 : ℝ) = exp (-2) * exp (-1) ∧ 0.0786 ≤ 1629 / 7623 * exp (-1 : ℝ) ∧
      exp (1 : ℝ) ≤ 2.8821 := by
  have h3 : exp (-3 : ℝ) = exp (-2) * exp (-1) := by rw [← exp_add]; norm_num
  have hW : exp (-1 : ℝ) * exp 1 = 1 := by rw [← exp_add]; simp
  have hlt := Real.exp_one_lt_d9
  have hWpos := exp_pos (-1 : ℝ)
  have h1 : 1 < exp (-1 : ℝ) * 2.7182818286 := by nlinarith
  refine ⟨h3, by linarith, by linarith⟩

theorem bjs_lemma10_H_le (s : ℝ) (hs : 2 ≤ s) :
    ∫ t in Ioi s, hS (t - 1) ≤ 0.9607 * s * hS s := by
  obtain ⟨h3e, hW, he⟩ := bjs_exp_facts
  have hE := exp_pos (-2 : ℝ)
  have hWp := exp_pos (-1 : ℝ)
  obtain ⟨hTi, hT⟩ := bjs_T
  rcases le_or_gt 4 s with h4 | h4
  · -- `s ≥ 4`
    obtain ⟨_, hb⟩ := bjs_tail h4
    have hx : 0 < s - 1 := by linarith
    have hQ := bjsQ_pos hx
    have hR : bjsP (s - 1) / bjsQ (s - 1) ≤ 1 / 3 := by
      rw [div_le_iff₀ hQ]
      have := bjs_xP_le_Q hx
      have hP := bjsP_pos hx
      nlinarith
    have hhS : hS s = 3 / s * exp (-s) := by
      simp only [hS]; rw [if_neg (by linarith), if_neg (by linarith)]
    have hes : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
    have hsp : 0 < s := by linarith
    have hrhs : 0.9607 * s * hS s = 2.8821 * exp (-s) := by
      rw [hhS]; field_simp; ring
    rw [hrhs]
    have hEs := exp_pos (-s)
    have hk : 3 * (bjsP (s - 1) / bjsQ (s - 1)) * exp (-(s - 1)) ≤ exp 1 * exp (-s) := by
      rw [hes]
      have h0 : 0 ≤ bjsP (s - 1) / bjsQ (s - 1) := div_nonneg (bjsP_pos hx).le hQ.le
      have := exp_pos (1 : ℝ)
      nlinarith [mul_pos this hEs]
    nlinarith
  rcases le_or_gt 3 s with h3 | h3
  · -- `3 ≤ s < 4`
    obtain ⟨hmi, hm⟩ := bjs_mid h3 h4.le le_rfl
    obtain ⟨_, hsplit⟩ := bjs_split h4.le hmi hTi
    rw [hsplit, hm]
    have hes : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
    have hrhs : 0.9607 * s * hS s = 2.8821 * exp (-s) := by
      rcases eq_or_lt_of_le h3 with h | h
      · subst h; simp only [hS]; norm_num
      · simp only [hS]; rw [if_neg (by linarith), if_neg (by linarith)]
        have hsp : 0 < s := by linarith
        field_simp; ring
    rw [hrhs, hes]
    have h43 : (4 : ℝ) - 1 = 3 := by norm_num
    rw [h43]
    have hEs := exp_pos (-s)
    have h3pos := exp_pos (-3 : ℝ)
    nlinarith [mul_le_mul_of_nonneg_right he hEs.le]
  · -- `2 ≤ s < 3`
    obtain ⟨hmi, hm⟩ := bjs_mid (le_refl (3 : ℝ)) (by norm_num : (3 : ℝ) ≤ 4) le_rfl
    obtain ⟨hli, hl⟩ := bjs_low h3.le le_rfl
    obtain ⟨hi3, hsplit3⟩ := bjs_split (by norm_num : (3 : ℝ) ≤ 4) hmi hTi
    obtain ⟨_, hsplit⟩ := bjs_split h3.le hli hi3
    rw [hsplit, hsplit3, hm, hl]
    have hrhs : hS s = exp (-2) * exp (-(s - 2)) := by
      rw [← exp_add]
      rcases eq_or_lt_of_le hs with h | h
      · subst h; simp only [hS]; norm_num
      · simp only [hS]; rw [if_neg (by linarith), if_pos (by linarith)]; ring_nf
    rw [hrhs]
    have hp := bjs_pade (u := s - 2) (by linarith) (by linarith)
    have e1 : (3 : ℝ) - 1 = 2 := by norm_num
    have e2 : (4 : ℝ) - 1 = 3 := by norm_num
    rw [e1, e2, h3e]
    have hV := exp_pos (-(s - 2))
    have k1 : 0.9607 * (2 - (s - 2)) * exp (-2) ≤ 0.9607 * s * (exp (-2) * exp (-(s - 2))) := by
      have := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 0.9607 * exp (-2) by positivity)
      nlinarith
    have k2 : 0.0393 * (4 - s) * exp (-2) ≤ 1629 / 7623 * exp (-1) * exp (-2) := by
      apply mul_le_mul_of_nonneg_right _ hE.le
      nlinarith
    nlinarith

theorem bjs_lemma10_H3_le (s : ℝ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    ∫ t in Ioi (3 : ℝ), hS (t - 1) ≤ 0.9214 * s * hS s := by
  obtain ⟨h3e, hW, _⟩ := bjs_exp_facts
  have hE := exp_pos (-2 : ℝ)
  have hWp := exp_pos (-1 : ℝ)
  obtain ⟨hTi, hT⟩ := bjs_T
  obtain ⟨hmi, hm⟩ := bjs_mid (le_refl (3 : ℝ)) (by norm_num : (3 : ℝ) ≤ 4) le_rfl
  obtain ⟨_, hsplit⟩ := bjs_split (by norm_num : (3 : ℝ) ≤ 4) hmi hTi
  rw [hsplit, hm]
  have e1 : (3 : ℝ) - 1 = 2 := by norm_num
  have e2 : (4 : ℝ) - 1 = 3 := by norm_num
  rw [e1, e2]
  rw [h3e] at hT ⊢
  have hlhs : exp (-2) - exp (-2) * exp (-1) + ∫ t in Ioi (4 : ℝ), hS (t - 1) ≤
      0.9214 * exp (-2) := by
    have : 0.0786 * exp (-2) ≤ 1629 / 7623 * exp (-1) * exp (-2) :=
      mul_le_mul_of_nonneg_right hW hE.le
    nlinarith
  have hrhs : 0.9214 * exp (-2) ≤ 0.9214 * s * hS s := by
    rcases le_or_gt s 2 with h2 | h2
    · simp only [hS]; rw [if_pos h2]; nlinarith
    · have hhs : hS s = exp (-2) * exp (-(s - 2)) := by
        rw [← exp_add]; simp only [hS]; rw [if_neg (by linarith), if_pos hs3]; ring_nf
      rw [hhs]
      have hp := bjs_pade (u := s - 2) (by linarith) (by linarith)
      have hV := exp_pos (-(s - 2))
      have h1 : 1 ≤ s * exp (-(s - 2)) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 0.9214 * exp (-2) by positivity)]
  linarith

end Sol_LL_SPLIT_delay_bound18

open LL_SPLIT_delay_bound18 in
theorem solution (s : ℝ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    ∫ t in Ioi (3 : ℝ), hS (t - 1) ≤ 0.9214 * s * hS s := Sol_LL_SPLIT_delay_bound18.bjs_lemma10_H3_le s hs1 hs3
