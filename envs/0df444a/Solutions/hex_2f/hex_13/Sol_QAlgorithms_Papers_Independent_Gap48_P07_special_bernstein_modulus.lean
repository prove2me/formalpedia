-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Gap48.P07.special_bernstein_modulus
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-16T23:16:19.219344+00:00
-- url     : https://prove2.me/submissions/1be18c0c-6416-45d4-807f-310b97c92c1c

import Definitions.hex_a4.hex_d2.Def_QAlgorithms_Papers_Independent_Gap48_P07
import Theorems.hex_4c.hex_ed.Thm_QAlgorithms_Papers_Independent_Gap48_P07_bernstein_rate_bounds

noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ContDiff
open QAlgorithms.Papers.Independent.Gap48.P07
open QAlgorithms.Papers.Independent.Renew46.P11
set_option maxHeartbeats 1000000

private lemma powDiff (u : ℂ) (b d : ℝ) (hb : 0 ≤ b) (hd : ‖u‖ ≤ d)
    (h : ‖u - (b : ℂ)‖ ≤ 4 * (d - b)) (n : ℕ) :
    ‖u ^ n - (b : ℂ) ^ n‖ ≤ 4 * (d ^ n - b ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hdn := (norm_nonneg _).trans hd
    calc
      _ = ‖u * (u^n - (b : ℂ)^n) + (u - (b : ℂ)) * (b : ℂ)^n‖ := by
        congr 1
        ring
      _ ≤ ‖u * (u^n - (b : ℂ)^n)‖ + ‖(u - (b : ℂ)) * (b : ℂ)^n‖ := norm_add_le ..
      _ ≤ d * (4 * (d^n - b^n)) + (4 * (d - b)) * b^n := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hb]
        exact add_le_add (mul_le_mul hd ih (norm_nonneg _) hdn)
          (mul_le_mul_of_nonneg_right h (pow_nonneg hb _))
      _ = _ := by ring

private lemma restrictDerivs (f : ℂ → ℂ) (hf : HolomorphicBernstein f) (n : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv n f) {z | 0 < z.re} ∧
    ∀ x : ℝ, 0 < x → iteratedDeriv n f ↑x =
      ↑(iteratedDeriv n (fun y : ℝ => (f ↑y).re) x) := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  induction n with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact ⟨hf.1, fun x hx => Complex.ext rfl (hf.2.2 x hx)⟩
  | succ n ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    refine ⟨ih.1.deriv ho, ?_⟩
    intro x hx
    let F := iteratedDeriv n f
    let G := iteratedDeriv n (fun y : ℝ => (f ↑y).re)
    have hF : HasDerivAt F (deriv F ↑x) ↑x :=
      (ih.1.differentiableAt (ho.mem_nhds (show (x : ℂ) ∈ _ from hx))).hasDerivAt
    have hG : HasDerivAt G (deriv F ↑x).re x := by
      apply hF.real_of_complex.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy
      change G y = (iteratedDeriv n f ↑y).re
      rw [ih.2 y hy, Complex.ofReal_re]
    change deriv F ↑x = ↑(deriv G x)
    rw [hG.deriv]
    apply hF.comp_ofReal.unique
    apply hG.ofReal_comp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ih.2 y hy

private def tCoeff (f : ℂ → ℂ) (R : ℝ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * (-1 : ℂ)^n * iteratedDeriv n f ↑R

private lemma inwardTaylor (f : ℂ → ℂ) (hf : HolomorphicBernstein f) (R : ℝ)
    (w : ℂ) (hw : ‖w‖ < R) :
    HasSum (fun n => tCoeff f R n * w^n) (f (↑R - w)) := by
  have hball : DifferentiableOn ℂ f (Metric.ball (R : ℂ) R) := by
    apply hf.1.mono
    intro z hz
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hz
    have h := (Complex.re_le_norm _).trans_lt hz
    rw [Complex.sub_re, Complex.ofReal_re] at h
    change 0 < z.re
    linarith
  have hm : (R : ℂ) - w ∈ Metric.ball (R : ℂ) R := by
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  apply (Complex.hasSum_taylorSeries_on_ball hball hm).congr_fun
  intro n
  simp only [smul_eq_mul, sub_right_comm (R : ℂ) w (R : ℂ), sub_self, zero_sub,
    neg_eq_neg_one_mul w, mul_pow, tCoeff]
  ring

private lemma inwardSign (f : ℂ → ℂ) (hf : HolomorphicBernstein f)
    (R : ℝ) (hR : 0 < R) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ tCoeff f R (n+1) = -(c : ℂ) := by
  let G := fun y : ℝ => (f ↑y).re
  refine ⟨((n+1).factorial : ℝ)⁻¹ * ((-1)^n * iteratedDeriv n (deriv G) R),
    mul_nonneg (by positivity) (hf.2.1.2.2.2 n R hR), ?_⟩
  unfold tCoeff
  rw [(restrictDerivs f hf (n+1)).2 R hR, iteratedDeriv_succ']
  dsimp [G]
  push_cast
  rw [pow_succ]
  ring

private lemma compareTaylor (f : ℂ → ℂ) (hf : HolomorphicBernstein f)
    (R : ℝ) (u : ℂ) (b d : ℝ) (hb : 0 ≤ b) (hbd : b ≤ d) (hdr : d < R)
    (hd : ‖u‖ ≤ d) (h : ‖u - (b : ℂ)‖ ≤ 4 * (d - b)) :
    ‖f (↑R - u) - f (↑R - ↑b)‖ ≤ 4 * (f (↑R - ↑b) - f (↑R - ↑d)).re := by
  have hr := inwardTaylor f hf R
  have hu := hr u (hd.trans_lt hdr)
  have hv := hr ↑b (by rw [Complex.norm_of_nonneg hb]; exact hbd.trans_lt hdr)
  have hw := hr ↑d (by rw [Complex.norm_of_nonneg (hb.trans hbd)]; exact hdr)
  apply (hu.sub hv).norm_le_of_bounded ((Complex.hasSum_re (hv.sub hw)).mul_left 4)
  intro n
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨c,hc,he⟩ := inwardSign f hf R ((hb.trans hbd).trans_lt hdr) n
    rw [he, ← mul_sub, norm_mul, norm_neg, Complex.norm_of_nonneg hc]
    apply (mul_le_mul_of_nonneg_left (powDiff u b d hb hd h (n+1)) hc).trans
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    exact le_of_eq (by ring)

private lemma analyticBound (f : ℂ → ℂ) (hf : HolomorphicBernstein f)
    (z : ℂ) (hz : 0 < z.re) : ‖f z‖ ≤ 3 * Real.exp 1 * (f (‖z‖ : ℂ)).re := by
  have hx : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  obtain ⟨R,hR⟩ := exists_gt (max ‖z‖ (‖z‖^2 / (2*z.re)))
  have ⟨hRx,hRy⟩ := max_lt_iff.mp hR
  have hu : ‖(R : ℂ) - z‖ < R := by
    have he := (div_lt_iff₀ (by positivity : 0 < 2*z.re)).mp hRy
    rw [Complex.sq_norm] at he
    have hs : ‖(R : ℂ) - z‖ ^ 2 < R ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_sub]
      simp only [Complex.normSq_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, zero_mul, sub_zero]
      nlinarith
    nlinarith [norm_nonneg ((R : ℂ) - z)]
  let b := R - ‖z‖
  let d := max ‖(R : ℂ) - z‖ (R - ‖z‖ / 2)
  have hd : d < R := max_lt hu (by linarith)
  have hd' : R - ‖z‖ / 2 ≤ d := le_max_right _ _
  have hb : 0 ≤ b := sub_nonneg.mpr hRx.le
  have hbd : b ≤ d := by dsimp [b]; linarith
  have e : (R : ℂ) - ↑b = ↑‖z‖ := by simp [b]
  have hdist : ‖(R : ℂ) - z - ↑b‖ ≤ 4 * (d - b) := by
    rw [sub_right_comm, e]
    refine (norm_sub_le ..).trans ?_
    rw [Complex.norm_of_nonneg hx.le]
    dsimp [b]
    linarith
  have h := compareTaylor f hf R _ b d hb hbd hd (le_max_left _ _) hdist
  rw [sub_sub_cancel, e, Complex.sub_re, ← Complex.ofReal_sub] at h
  have hn := hf.2.1.2.1 (R-d) (sub_pos.mpr hd)
  have hx' := hf.2.1.2.1 ‖z‖ hx
  have he : ‖f (‖z‖ : ℂ)‖ = (f (‖z‖ : ℂ)).re := by
    have eq : f (‖z‖ : ℂ) = ↑(f (‖z‖ : ℂ)).re := Complex.ext rfl (hf.2.2 _ hx)
    exact (congrArg norm eq).trans (Complex.norm_of_nonneg hx')
  calc
    _ ≤ ‖f z - f (‖z‖ : ℂ)‖ + ‖f (‖z‖ : ℂ)‖ := norm_le_norm_sub_add _ _
    _ ≤ 5 * (f (‖z‖ : ℂ)).re := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) hx'

private lemma interiorModulus (g : BernsteinData) (hg : SpecialBernstein (bernsteinValue g))
    (z : ℂ) (hz : 0 < z.re) :
    ‖bernsteinValue g z‖ / (3 * Real.exp 1) ≤ (bernsteinValue g (‖z‖ : ℂ)).re ∧
    (bernsteinValue g (‖z‖ : ℂ)).re ≤ 3 * Real.exp 1 * ‖bernsteinValue g z‖ := by
  have hc : 0 < 3 * Real.exp 1 := by positivity
  have hx : 0 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  constructor
  · rw [div_le_iff₀ hc, mul_comm]
    exact analyticBound _ hg.1 z hz
  · obtain ⟨r,hr,hrg⟩ := hg.2.1
    have ht := (bernstein_rate_bounds g 1 one_pos r (by simpa using hr)).2.2
    have hrpos : 0 < bernsteinRate g 1 :=
      pos_of_mul_pos_right ((norm_pos_iff.mpr hrg).trans_le ht) (by positivity)
    have hzp : 0 < ‖bernsteinValue g z‖ := by
      have h := bernstein_rate_bounds g 1 one_pos z hz
      exact lt_of_lt_of_le (by positivity) (h.1.trans h.2.1)
    have hxp : 0 < ‖bernsteinValue g (‖z‖ : ℂ)‖ := by
      have h := bernstein_rate_bounds g 1 one_pos (‖z‖ : ℂ) (by simpa using hx)
      have hrz : 0 < (‖z‖ : ℂ).re := hx
      exact lt_of_lt_of_le (by positivity) (h.1.trans h.2.1)
    have h := (analyticBound _ hg.2.2 z hz).trans
      (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hc.le)
    simp only [norm_div, Complex.norm_of_nonneg hx.le] at h
    apply (Complex.re_le_norm _).trans
    apply le_of_mul_le_mul_left _ hx
    rw [div_le_iff₀ hzp, mul_right_comm, ← mul_div_assoc,
      le_div_iff₀ hxp] at h
    linarith

private lemma levyMajorant (s : ℝ) (hs : 0 < s) (w : ℂ) (hw : 0 ≤ w.re)
    (M : ℝ) (hM : ‖w‖ ≤ M) :
    ‖1 - Complex.exp (-(s : ℂ) * w)‖ ≤ (2 * M + 2) * (s / (1+s)) := by
  let v := -(s : ℂ) * w
  have hv : v.re ≤ 0 := by simp [v]; exact mul_nonneg hs.le hw
  have h2 : ‖1 - Complex.exp v‖ ≤ 2 := by
    have he : ‖Complex.exp v‖ ≤ 1 := by rwa [Complex.norm_exp, Real.exp_le_one_iff]
    exact (norm_sub_le ..).trans (by rw [norm_one]; linarith)
  have hl : ‖1 - Complex.exp v‖ ≤ 2 * ‖v‖ := by
    rcases le_total ‖v‖ 1 with h|h
    · rw [norm_sub_rev]
      exact Complex.norm_exp_sub_one_le h
    · linarith
  have he : ‖v‖ = s * ‖w‖ := by unfold v; rw [ norm_mul, norm_neg, Complex.norm_of_nonneg hs.le]
  rw [he] at hl
  rw [← mul_div_assoc, le_div_iff₀ (by linarith)]
  change ‖1 - Complex.exp v‖ * (1+s) ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h2 hs.le,
    mul_le_mul_of_nonneg_left hM hs.le]


private lemma limitValue (g : BernsteinData) (w : ℝ → ℂ) (z : ℂ)
    (hw : Tendsto w (𝓝[>] 0) (𝓝 z)) (hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ (w t).re) :
    Tendsto (fun t => bernsteinValue g (w t)) (𝓝[>] 0) (𝓝 (bernsteinValue g z)) := by
  unfold bernsteinValue
  refine (tendsto_const_nhds.add (tendsto_const_nhds.mul hw)).add ?_
  let M := ‖z‖ + 1
  have hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖w t‖ < M :=
    hw.norm.eventually (gt_mem_nhds (by dsimp [M]; linarith))
  have hs : ∀ᵐ s ∂g.mu, 0 < s := by
    rw [ae_iff, show {s : ℝ | ¬ 0 < s} = Iic 0 by ext; simp]
    exact g.support_positive
  refine tendsto_integral_filter_of_dominated_convergence
    (fun s : ℝ => (2*M+2) * (s / (1+s))) ?_ ?_
    (g.levy_integrable.const_mul (2*M+2)) ?_
  · exact Eventually.of_forall fun t =>
      (by fun_prop : Continuous fun s : ℝ => 1 - Complex.exp (-(s : ℂ) * w t)).aestronglyMeasurable
  · filter_upwards [hm, hp] with t ht hpt
    filter_upwards [hs] with s h
    exact levyMajorant s h (w t) hpt M ht.le
  · exact Eventually.of_forall fun s =>
      (show Continuous fun a : ℂ => 1 - Complex.exp (-(s : ℂ) * a) by fun_prop).continuousAt.tendsto.comp hw

theorem solution (g : BernsteinData)
    (hg : SpecialBernstein (bernsteinValue g)) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖bernsteinValue g z‖ / (3 * Real.exp 1) ≤ (bernsteinValue g (‖z‖ : ℂ)).re ∧
    (bernsteinValue g (‖z‖ : ℂ)).re ≤ 3 * Real.exp 1 * ‖bernsteinValue g z‖ := by
  let w := fun t : ℝ => (t : ℂ) + z
  have hw : Tendsto w (𝓝[>] 0) (𝓝 z) := by
    have h : Continuous w := by unfold w; fun_prop
    simpa [w] using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (w t).re := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_pos_of_pos_of_nonneg (show 0 < t from ht) hz
  have hu := (limitValue g w z hw (hp.mono fun _ h => h.le)).norm
  have hv := Complex.continuous_re.continuousAt.tendsto.comp
    (limitValue g (fun t => ↑‖w t‖) (‖z‖ : ℂ)
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hw.norm)
      (Eventually.of_forall fun t => norm_nonneg (w t)))
  constructor
  · apply le_of_tendsto_of_tendsto (hu.div_const _) hv
    filter_upwards [hp] with t ht
    exact (interiorModulus g hg (w t) ht).1
  · apply le_of_tendsto_of_tendsto hv (tendsto_const_nhds.mul hu)
    filter_upwards [hp] with t ht
    exact (interiorModulus g hg (w t) ht).2

end
