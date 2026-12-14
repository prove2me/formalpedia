-- Prove2me | solution 1 for MeanFieldOpt.ControlDuality.value_at_origin
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:48.105311+00:00
-- url     : https://prove2.me/submissions/2eaa0ec2-cc7a-48b0-b995-864ba8da7c86

import Mathlib
import Definitions.hex_62.hex_dd.Def_MeanFieldOpt_ControlDuality_Parisi

open MeanFieldOpt.ControlDuality MeasureTheory ProbabilityTheory Set Real

private noncomputable abbrev G : Measure ℝ := gaussianReal 0 1

-- The shift bound both controls the Gaussian moments and propagates to the next step.
private structure Profile (h : ℝ → ℝ) : Prop where
  even : ∀ x, h (-x) = h x
  mid : ∀ x z, 2 * h ((x + z) / 2) ≤ h x + h z
  shift : ∀ x z, h x ≤ h z + |x - z|

private lemma Profile.lip {h : ℝ → ℝ} (p : Profile h) (x z : ℝ) :
    |h x - h z| ≤ |x - z| := by
  have hz := p.shift z x
  rw [abs_sub_comm z x] at hz
  exact abs_le.mpr ⟨by linarith, by linarith [p.shift x z]⟩

private lemma Profile.cont {h : ℝ → ℝ} (p : Profile h) : Continuous h := by
  have hl : LipschitzWith 1 h := by
    simpa only [lipschitzWith_iff_norm_sub_le, NNReal.coe_one, one_mul, Real.norm_eq_abs]
      using p.lip
  exact hl.continuous

private lemma Profile.translated_mid {h : ℝ → ℝ} (p : Profile h) (x z u : ℝ) :
    2 * h ((x + z) / 2 + u) ≤ h (x + u) + h (z + u) := by
  rw [show (x + z) / 2 + u = ((x + u) + (z + u)) / 2 by ring]
  exact p.mid _ _

private lemma Profile.translated_shift {h : ℝ → ℝ} (p : Profile h) (x z u : ℝ) :
    h (x + u) ≤ h (z + u) + |x - z| := by
  simpa only [add_sub_add_right_eq_sub] using p.shift (x + u) (z + u)

private lemma gauss_even {f : ℝ → ℝ} (hc : Continuous f) (he : ∀ x, f (-x) = f x)
    (σ x : ℝ) :
    (∫ y, f (-x + σ * y) ∂G) = ∫ y, f (x + σ * y) ∂G := by
  have hm : G.map (fun y => -y) = G := by simp [G, gaussianReal_map_neg]
  calc
    _ = ∫ y, f (-x + σ * y) ∂(G.map (fun y => -y)) := by rw [hm]
    _ = ∫ y, f (-x + σ * (-y)) ∂G :=
      integral_map (by fun_prop) (by fun_prop)
    _ = _ := by simp_rw [mul_neg, ← neg_add, he]

private lemma heat_profile {h : ℝ → ℝ} (p : Profile h) (σ : ℝ) :
    Profile (fun x => ∫ y, h (x + σ * y) ∂G) := by
  have hc := p.cont
  have hi (x : ℝ) : Integrable (fun y => h (x + σ * y)) G := by
    have hy : Integrable (fun y : ℝ => y) G := IsGaussian.integrable_fun_id
    refine ((hy.const_mul σ).abs.add (integrable_const |h x|)).mono' (by fun_prop) ?_
    filter_upwards with y
    simp only [Pi.add_apply, Real.norm_eq_abs]
    have hb := p.lip (x + σ * y) x
    rw [add_sub_cancel_left] at hb
    exact (le_trans (abs_sub_abs_le_abs_sub _ _) hb) |> sub_le_iff_le_add.mp
  refine ⟨gauss_even hc p.even σ, ?_, ?_⟩
  · intro x z
    rw [← integral_const_mul, ← integral_add (hi x) (hi z)]
    exact integral_mono ((hi _).const_mul _) ((hi x).add (hi z))
      (fun y => p.translated_mid x z (σ * y))
  · intro x z
    have hbound := integral_mono (hi x) ((hi z).add (integrable_const |x - z|))
      (fun y => p.translated_shift x z (σ * y))
    simpa only [Pi.add_apply, integral_add (hi z) (integrable_const _), integral_const,
      probReal_univ, one_smul] using hbound

private lemma exp_mid_bound {m a b : ℝ} (hm : 2 * m ≤ a + b) :
    2 * exp m ≤ exp a + exp b := by
  have ha := add_one_le_exp (a - m)
  have hb := add_one_le_exp (b - m)
  rw [exp_sub] at ha hb
  rw [mul_comm, ← le_div_iff₀' (exp_pos m), add_div]
  linarith

private lemma Profile.exp_integrable {h : ℝ → ℝ} (p : Profile h) (σ g x : ℝ) (hg : 0 < g) :
    Integrable (fun y => exp (g * h (x + σ * y))) G := by
  have hmgf : Integrable (fun y : ℝ => exp (g * |σ| * |y|)) G :=
    integrable_exp_mul_abs (X := fun y : ℝ => y)
      (integrable_exp_mul_gaussianReal _) (integrable_exp_mul_gaussianReal _)
  have hc := p.cont
  refine (hmgf.const_mul (exp (g * h x))).mono' (by fun_prop) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp, mul_assoc,
    ← mul_add, ← abs_mul]
  apply mul_le_mul_of_nonneg_left _ hg.le
  simpa only [add_sub_cancel_left] using p.shift (x + σ * y) x

-- Normalizing by a constant c gives an exponential whose integral is
-- exp (g * (u x - c)), where u is the new profile.
private lemma log_profile {h : ℝ → ℝ} (p : Profile h) (σ g : ℝ) (hg : 0 < g) :
    Profile (fun x => (1 / g) * log (∫ y, exp (g * h (x + σ * y)) ∂G)) := by
  let Z (x : ℝ) := ∫ y, exp (g * h (x + σ * y)) ∂G
  let u (x : ℝ) := (1 / g) * log (Z x)
  let e (x c y : ℝ) := exp (g * (h (x + σ * y) - c))
  have hi (x : ℝ) := p.exp_integrable σ g x hg
  have hZ (x : ℝ) : 0 < Z x := by
    unfold Z
    rw [integral_pos_iff_support_of_nonneg (fun _ => (exp_pos _).le) (hi x)]
    simp [Function.support, Real.exp_ne_zero]
  have he (x c : ℝ) :
      e x c = fun y => exp (g * h (x + σ * y)) / exp (g * c) := by
    funext y
    simp only [e, mul_sub, exp_sub]
  have hei (x c : ℝ) : Integrable (e x c) G := by
    rw [he]
    exact (hi x).div_const _
  have heq (x c : ℝ) : (∫ y, e x c y ∂G) = exp (g * (u x - c)) := by
    rw [he, integral_div, mul_sub, exp_sub]
    have hu : g * u x = log (Z x) := by unfold u; field_simp
    rw [hu, exp_log (hZ x)]
  have hnorm (x : ℝ) : (∫ y, e x (u x) y ∂G) = 1 := by simp [heq]
  have hle (x c : ℝ) (h1 : (∫ y, e x c y ∂G) ≤ 1) : u x ≤ c := by
    rw [heq, exp_le_one_iff] at h1
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h1 hg)
  change Profile u
  constructor
  · intro x
    have hc := p.cont
    have hz : Z (-x) = Z x :=
      gauss_even (f := fun t => exp (g * h t)) (by fun_prop)
        (fun t => by rw [p.even]) σ x
    simp only [u, hz]
  · intro x z
    let m := (x + z) / 2
    let c := (u x + u z) / 2
    have hpoint (y : ℝ) : 2 * e m c y ≤ e x (u x) y + e z (u z) y := by
      apply exp_mid_bound
      rw [← mul_add, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ hg.le
      unfold m c
      linarith [p.translated_mid x z (σ * y)]
    have hsum : (∫ y, 2 * e m c y ∂G) ≤ ∫ y, e x (u x) y + e z (u z) y ∂G :=
      integral_mono ((hei m c).const_mul _) ((hei x _).add (hei z _)) hpoint
    rw [integral_const_mul, integral_add (hei _ _) (hei _ _), hnorm, hnorm] at hsum
    have hmc := hle m c (by linarith)
    unfold m c at hmc
    linarith
  · intro x z
    apply hle
    rw [← hnorm z]
    apply integral_mono (hei _ _) (hei _ _)
    intro y
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hg.le
    linarith [p.translated_shift x z (σ * y)]

private lemma step_profile {h : ℝ → ℝ} (p : Profile h) {g : ℝ} (hg : 0 ≤ g) (Δ : ℝ) :
    Profile (coleHopfStep g Δ h) := by
  unfold coleHopfStep
  rcases hg.eq_or_lt with h0 | hpos
  · simpa only [if_pos h0.symm] using heat_profile p (√Δ)
  · simpa only [if_neg hpos.ne'] using log_profile p (√Δ) g hpos

private lemma node_profile (ξ : Mixture) (d : SFData) (n : ℕ) : Profile (PhiNode ξ d n) := by
  induction n with
  | zero =>
    rw [PhiNode]
    refine ⟨abs_neg, ?_, ?_⟩
    · intro x z
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_cancel₀ _ (by norm_num)]
      exact abs_add_le _ _
    · intro x z
      linarith [abs_sub_abs_le_abs_sub x z]
  | succ n ih =>
    rw [PhiNode]
    apply step_profile ih
    unfold SFData.aa
    split
    · exact d.a_nonneg _
    · exact le_rfl

private lemma origin_min (ξ : Mixture) (d : SFData) (x : ℝ) :
    PhiSF ξ d 0 0 ≤ PhiSF ξ d 0 x := by
  simp only [PhiSF, if_neg (not_le.mpr zero_lt_one)]
  apply Finset.sum_le_sum
  intro i _
  split
  · have p := step_profile (node_profile ξ d (d.m - (i.val + 1))) (d.a_nonneg i)
      (ξ.xi' (d.t i.succ) - ξ.xi' 0)
    have hm := p.mid x (-x)
    rw [p.even, add_neg_cancel, zero_div] at hm
    linarith
  · exact le_rfl

-- The extra radius of convergence absorbs the polynomial factor in the second derivative.
private lemma second_cont (ξ : Mixture) : ContinuousOn ξ.xi'' (uIcc 0 1) := by
  obtain ⟨ε, hε, hs⟩ := ξ.summable
  have hr : ‖(1 + ε)⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hg := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hd := (hs.mul_of_nonneg hg (fun n => by dsimp; positivity)
    (fun n => by dsimp; positivity)).comp_injective
      (i := fun n : ℕ => (n, n)) (fun _ _ h => congrArg Prod.fst h)
  have hu : Summable (fun n : ℕ => (n : ℝ)^2 * ξ.c n ^ 2) := by
    refine hd.congr ?_
    intro n
    simp only [Function.comp_apply, inv_pow]
    have hne : (1 + ε)^n ≠ 0 := by positivity
    field_simp
  rw [uIcc_of_le zero_le_one]
  unfold Mixture.xi''
  apply continuousOn_tsum (fun _ => by fun_prop) hu
  intro n x hx
  have hk : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    cases n with
    | zero => simp
    | succ n => simp only [Nat.cast_succ, add_sub_cancel_right]; positivity
  have hx0 := hx.1
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (n : ℝ) * (n - 1 : ℝ) * ξ.c n ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ hx.1 hx.2) (by positivity)
    _ ≤ _ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)]) (sq_nonneg _)

private lemma product_integrable (ξ : Mixture) (d : SFData) :
    IntervalIntegrable (fun s => ξ.xi'' s * d.toFun s) volume 0 1 := by
  apply IntervalIntegrable.continuousOn_mul _ (second_cont ξ)
  rw [intervalIntegrable_iff]
  unfold SFData.toFun IntegrableOn
  apply integrable_finsetSum
  intro i _
  have hc : IntegrableOn (fun _ => d.a i) (uIoc (0 : ℝ) 1) volume :=
    intervalIntegrable_iff.mp intervalIntegrable_const
  apply Integrable.congr (hc.indicator (measurableSet_Ico (a := d.t i.castSucc) (b := d.t i.succ)))
  filter_upwards with s
  simp [Set.indicator]

private lemma correction (ξ : Mixture) (d : SFData) :
    (∫ s in (0 : ℝ)..1, nu ξ d s) = ∫ s in (0 : ℝ)..1, s * ξ.xi'' s * d.toFun s := by
  let F (x : ℝ) := ∫ s in (1 : ℝ)..x, ξ.xi'' s * d.toFun s
  have hi := product_integrable ξ d
  have hF : AbsolutelyContinuousOnInterval F 0 1 :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hid : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hb := hid.integral_mul_deriv_eq_deriv_mul hF
  have h1 : F 1 = 0 := by simp [F]
  simp only [h1, deriv_id'', one_mul, zero_mul, sub_zero, zero_sub] at hb
  calc
    _ = -(∫ s in (0 : ℝ)..1, F s) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s _
      exact intervalIntegral.integral_symm 1 s
    _ = ∫ s in (0 : ℝ)..1, s * deriv F s := hb.symm
    _ = _ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hi.ae_hasDerivAt_integral] with s hs hmem
      have hder : deriv F s = ξ.xi'' s * d.toFun s :=
        (hs (uIoc_subset_uIcc hmem) 1 (by simp)).deriv
      rw [hder, mul_assoc]

theorem solution (ξ : Mixture) (d : SFData) : V ξ d 0 0 = Parisi ξ d := by
  have hstar : PhiStar ξ d 0 0 = PhiSF ξ d 0 0 := by
    simp only [PhiStar, mul_zero, sub_zero]
    exact ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (origin_min ξ d) (fun _ hw => ⟨0, hw⟩)
  rw [V, hstar, correction, Parisi]
  ring
