-- Prove2me | solution 1 for PlaceboDiscontinuity.lemma_F_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:53:02.978117+00:00
-- url     : https://prove2.me/submissions/9ca20471-907c-4746-94bf-bc6831375e29

import Mathlib
import Definitions.hex_56.hex_c4.Def_PlaceboDiscontinuity_Model
import Definitions.hex_34.hex_ce.Def_PlaceboDiscontinuity_Estimators
import Definitions.hex_8a.hex_08.Def_PlaceboDiscontinuity_Asymptotics

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology Set Matrix PlaceboDiscontinuity

noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {O : Design q} {P : Measure Ω}
    {X : ℕ → Ω → Obs q} {K : ℝ → ℝ} {ε c : ℝ}

private theorem lawD_prob (O : Design q) : IsProbabilityMeasure O.lawD := by
  constructor
  rw [Design.lawD, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact O.fD_total

private theorem probLaw (O : Design q) : IsProbabilityMeasure O.law := by
  let := lawD_prob O
  unfold Design.law
  infer_instance

private theorem bandwidth (hc : 0 < c) :
    Tendsto (bwSeq c) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa only [mul_zero, Function.comp_def] using!
      ((tendsto_rpow_neg_atTop (show 0 < (1 / 5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul c
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    change 0 < c * (n : ℝ) ^ (-(1/5 : ℝ))
    positivity

private def weight (K : ℝ → ℝ) (d₀ h : ℝ) (k : ℕ) (d : ℝ) : ℝ :=
  h⁻¹ * (if d₀ ≤ d then 1 else 0) * K (|d - d₀| / h) * ((d - d₀) / h) ^ k

private theorem wt_meas (hk : Assumption8 K) (d₀ h : ℝ) (k : ℕ) :
    Measurable (weight K d₀ h k) := by
  have hK := hk.2.2.2.2.2
  unfold weight
  have hs : Measurable (fun d : ℝ => if d₀ ≤ d then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  exact ((measurable_const.mul hs).mul (hK.comp (by fun_prop))).mul (by fun_prop)

private theorem wt_bound (hk : Assumption8 K) (k : ℕ) :
    ∃ B : ℝ, ∀ d₀ h d : ℝ, 0 < h → |weight K d₀ h k d| ≤ B / h := by
  obtain ⟨C,hC⟩ := hk.2.2.1
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hC0 := (hk.1 0).trans (hC 0)
  refine ⟨C * |R| ^ k, fun d₀ h d hh => ?_⟩
  by_cases hd : d₀ ≤ d
  · rw [weight, if_pos hd, mul_one, abs_mul, abs_mul, abs_of_nonneg (hk.1 _),
        abs_inv, abs_of_pos hh, abs_pow, abs_div, abs_of_pos hh, div_eq_inv_mul (C * _),
        mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases hr : R < |d - d₀| / h
    · rw [hR (|d - d₀| / h) (hr.trans_le (le_abs_self _)), zero_mul]; positivity
    · exact mul_le_mul (hC _) (pow_le_pow_left₀ (by positivity)
        ((le_of_not_gt hr).trans (le_abs_self _)) _) (by positivity) hC0
  · simp only [weight, if_neg hd, mul_zero, zero_mul, abs_zero]; positivity

private theorem rescale (O : Design q) {h : ℝ} (hh : 0 < h) (k : ℕ) (A : ℝ → ℝ) :
    (∫ d, weight K O.dstar h k d * A d ∂O.lawD) =
      ∫ u in Ioi (0 : ℝ), u^k * K u * (O.fD (O.dstar + h*u) * A (O.dstar + h*u)) := by
  rw [Design.lawD, integral_withDensity_eq_integral_toReal_smul O.fD_measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (O.fD_nonneg _), smul_eq_mul]
  rw [← integral_add_left_eq_self _ O.dstar]
  let F := fun t : ℝ => O.fD (O.dstar+t) * (weight K O.dstar h k (O.dstar+t) * A (O.dstar+t))
  have scale : (∫ t, F t) = ∫ u, h * F (h*u) := by
    rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
        abs_of_pos (inv_pos.mpr hh), ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  rw [scale, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with u hu
  rcases lt_or_gt_of_ne hu with hu | hu
  · have hneg := mul_neg_of_pos_of_neg hh hu
    rw [Set.indicator_of_notMem (show u ∉ Ioi 0 from hu.not_gt)]
    simp [F, weight, hneg.not_ge]
  · have hp := mul_pos hh hu
    rw [Set.indicator_of_mem (mem_Ioi.mpr hu)]
    simp only [F, weight, if_pos (show O.dstar ≤ O.dstar + h*u by linarith),
      add_sub_cancel_left, abs_of_pos hp, mul_div_cancel_left₀ _ hh.ne']
    field_simp

private theorem moment (hk : Assumption8 K) (hc : 0 < c) (he : 0 < ε)
    (hf : O.Assumption7c ε) (hl : HasSideLim Side.plus (fun t => O.fD (O.dstar + t)))
    (k : ℕ) (A : ℕ → ℝ → ℝ) (hA : ∀ n, Measurable (A n))
    (hb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, |A n d| ≤ N)
    (L : ℝ) (ht : ∀ u > 0, Tendsto (fun n => A n (O.dstar + bwSeq c n * u)) atTop (𝓝 L)) :
    Tendsto (fun n => ∫ d, weight K O.dstar (bwSeq c n) k d * A n d ∂O.lawD)
      atTop (𝓝 (O.fSide Side.plus * kgam K Side.plus k 1 * L)) := by
  obtain ⟨C,hC⟩ := hk.2.2.1
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  obtain ⟨D,hD⟩ := hf.1
  obtain ⟨N,hN⟩ := hb
  have hK := hk.2.2.2.2.2
  have hd := O.fD_measurable
  have hh := bandwidth hc
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := hh.eventually self_mem_nhdsWithin
  let F := fun n (u : ℝ) => u ^ k * K u *
    (O.fD (O.dstar + bwSeq c n * u) * A n (O.dstar + bwSeq c n * u))
  let B := (Icc 0 |R|).indicator (fun _ : ℝ => |R| ^ k * |C| * (|D| * |N|))
  have hi : Integrable B volume := by
    unfold B
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (measure_Icc_lt_top.ne)
  have hres : (fun n => ∫ u in Ioi (0:ℝ), F n u) =ᶠ[atTop]
      (fun n => ∫ d, weight K O.dstar (bwSeq c n) k d * A n d ∂O.lawD) := by
    filter_upwards [hp] with n hn using (rescale O hn k (A n)).symm
  apply Tendsto.congr' hres
  have heq : O.fSide Side.plus * kgam K Side.plus k 1 * L =
      ∫ u in Ioi (0:ℝ), u^k * K u * (O.fSide Side.plus * L) := by
    rw [integral_mul_const, kgam, halfLine]; simp only [pow_one]; ring
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi.integrableOn ?_
  · exact Eventually.of_forall fun n => (show Measurable (F n) by unfold F; fun_prop).aestronglyMeasurable
  · have hsmall := (show Tendsto (fun n => bwSeq c n * |R|) atTop (𝓝 0) by
      simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const |R|).eventually (gt_mem_nhds he)
    filter_upwards [hsmall,hp,hN] with n hn hpos hN'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change 0 < u at hu
    by_cases hur : u ≤ |R|
    · have hmem : O.dstar + bwSeq c n * u ∈ Dplus O.dstar ε :=
        ⟨lt_add_of_pos_right _ (mul_pos hpos hu), add_lt_add_right
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hur hpos.le) hn) _⟩
      rw [show B u = _ from Set.indicator_of_mem (s := Icc 0 |R|) ⟨hu.le, hur⟩ _]
      simp only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hu]
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hu.le hur k)
        ((abs_of_nonneg (hk.1 u)).le.trans ((hC _).trans (le_abs_self _)))
        (by positivity) (by positivity)) (mul_le_mul
        ((hD _ (Or.inr hmem)).trans (le_abs_self _)) ((hN' _ hmem).trans (le_abs_self _))
        (by positivity) (by positivity)) (by positivity) (by positivity)
    · simp [F, B, hR u (by rw [abs_of_pos hu]; exact (le_abs_self _).trans_lt (lt_of_not_ge hur)), hur]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have htu : Tendsto (fun n => bwSeq c n * u) atTop (𝓝[>] (0:ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const u, ?_⟩
      filter_upwards [hp] with n hn using mul_pos hn hu
    have hfd : Tendsto (fun t => O.fD (O.dstar + t)) (𝓝[>] 0) (𝓝 (O.fSide Side.plus)) := by
      obtain ⟨l,htl⟩ := hl
      change Tendsto _ (𝓝[>] 0) _ at htl
      simpa only [Design.fSide, sideLim, sideFilter, htl.limUnder_eq] using htl
    exact ((hfd.comp htu).mul (ht u hu)).const_mul _

private theorem iid_concentrate (hX : IsIIDSample P X O) (f : ℕ → Obs q → ℝ)
    (hf : ∀ n, Measurable (f n)) (B : ℕ → ℝ)
    (hb : ∀ᶠ n in atTop, ∀ o, |f n o| ≤ B n)
    (hB : Tendsto (fun n => (B n)^2 / n) atTop (𝓝 0))
    (L : ℝ) (ht : Tendsto (fun n => ∫ o, f n o ∂O.law) atTop (𝓝 L)) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f n (X i ω)) L := by
  let := hX.1
  intro δ hδ
  have hd : 0 < δ / 2 := by positivity
  have hlim : Tendsto (fun n => ENNReal.ofReal (B n ^ 2 / n / (δ/2)^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (hB.div_const ((δ/2)^2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hb, eventually_gt_atTop 0, (Metric.tendsto_nhds.mp ht) _ hd] with n hbn hn hmean
  rw [Real.dist_eq] at hmean
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let Y := fun i => f n ∘ X i
  have hY : ∀ i, MemLp (Y i) 2 P := fun i => MemLp.of_bound
      ((hf n).comp (hX.2.1 i)).aestronglyMeasurable (B n)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbn _)
  have hsum := memLp_finsetSum' (Finset.range n) (f := Y) (fun i _ => hY i)
  let S := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Y i
  have hm : (∫ ω, S ω ∂P) = ∫ o, f n o ∂O.law := by
    have hy : ∀ i, (∫ ω, Y i ω ∂P) = ∫ o, f n o ∂O.law := by
      intro i
      rw [← hX.2.2.1 i, integral_map (hX.2.1 i).aemeasurable (hf n).aestronglyMeasurable]; rfl
    simp only [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => (hY i).integrable (by norm_num))]
    simp [hy, hn'.ne']
  have hv : variance S P ≤ B n ^ 2 / n := by
    have hv' : ∀ i, variance (Y i) P ≤ B n ^ 2 := by
      intro i
      apply (variance_le_expectation_sq (hY i).1).trans
      simpa using (integral_mono (hY i).integrable_sq (integrable_const (B n ^ 2))
        (fun ω => by simpa [Y] using pow_le_pow_left₀ (abs_nonneg _) (hbn (X i ω)) 2))
    have hi : Set.Pairwise (↑(Finset.range n) : Set ℕ) (fun i j => IndepFun (Y i) (Y j) P) := by
      intro i _ j _ hij
      exact (hX.2.2.2.indepFun hij).comp (hf n) (hf n)
    rw [show S = _ from rfl, variance_smul, IndepFun.variance_sum (fun i _ => hY i) hi]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.range n)
      (fun i _ => hv' i)) (sq_nonneg _)).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply le_of_eq; field_simp
  refine (measure_mono ?_).trans ((meas_ge_le_variance_div_sq (X := S)
    (hsum.const_smul (n:ℝ)⁻¹) hd).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right hv (sq_nonneg _))))
  intro ω hω
  change δ ≤ |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - L| at hω
  change δ/2 ≤ |S ω - ∫ a, S a ∂P|
  rw [hm]
  have ht' := abs_sub_le (S ω) (∫ o, f n o ∂O.law) L
  simp only [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Y, Function.comp_apply] at ht' ⊢
  linarith

private theorem scalar (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      weight K O.dstar (bwSeq c n) k (X i ω).D) (O.fSide Side.plus * kgam K Side.plus k 1) := by
  let := lawD_prob O
  let := probLaw O
  obtain ⟨B,hB⟩ := wt_bound hk k
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := (bandwidth hc).eventually self_mem_nhdsWithin
  refine iid_concentrate hX (fun n o => weight K O.dstar (bwSeq c n) k o.D)
    (fun n => (wt_meas hk _ _ _).comp measurable_fst) (fun n => B / bwSeq c n) ?_ ?_ _ ?_
  · filter_upwards [hp] with n hn using fun o => hB _ _ _ hn
  · have lim := ((tendsto_rpow_neg_atTop (show 0 < (3/5 : ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((B/c)^2)
    rw [mul_zero] at lim
    refine lim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    simp only [Function.comp_apply, bwSeq, Real.rpow_neg hn'.le]
    rw [show (3/5 : ℝ) = 1 - (1/5 : ℝ)*(↑(2:ℕ):ℝ) by norm_num, Real.rpow_sub hn',
      Real.rpow_one, Real.rpow_mul_natCast hn'.le (1/5 : ℝ) 2]
    field_simp
  · have lim := moment hk hc he hf (hl _).1 k (fun _ _ => 1) (fun _ => measurable_const)
      ⟨1, Eventually.of_forall fun _ _ _ => by simp⟩ 1 (fun _ _ => tendsto_const_nhds)
    rw [mul_one] at lim
    refine lim.congr' ?_
    filter_upwards [hp] with n hn
    have hi : Integrable (fun o : Obs q => weight K O.dstar (bwSeq c n) k o.D) O.law := by
      exact (integrable_const (B / bwSeq c n)).mono'
        ((wt_meas hk _ _ _).comp measurable_fst).aestronglyMeasurable
        (Eventually.of_forall fun o => by rw [Real.norm_eq_abs]; exact hB _ _ _ hn)
    rw [Design.law, Measure.integral_compProd hi]
    simp [Obs.D]

private abbrev Mark (q : ℕ) := ℝ × Vec q × Vec q × ℝ

private theorem mean_weighted (hk : Assumption8 K) (hc : 0 < c) (he : 0 < ε)
    (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ) (f : ℕ → Mark q → ℝ)
    (hm : ∀ n, Measurable (f n)) (hi : ∀ n d, d ∈ Dplus O.dstar ε → Integrable (f n) (O.obs d))
    (hb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, O.condE (fun y => |f n y|) d ≤ N)
    (L : ℝ) (ht : ∀ u > 0, Tendsto (fun n => O.condE (f n) (O.dstar + bwSeq c n * u)) atTop (𝓝 L)) :
    (∀ᶠ n in atTop, Integrable (fun o : Obs q => weight K O.dstar (bwSeq c n) k o.D * f n o.2) O.law) ∧
    Tendsto (fun n => ∫ o : Obs q, weight K O.dstar (bwSeq c n) k o.D * f n o.2 ∂O.law)
      atTop (𝓝 (O.fSide Side.plus * kgam K Side.plus k 1 * L)) := by
  let := lawD_prob O
  obtain ⟨B,hB⟩ := wt_bound hk k
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  obtain ⟨N,hN⟩ := hb
  let w := fun n => weight K O.dstar (bwSeq c n) k
  have hi' : ∀ᶠ n in atTop, Integrable (fun o : Obs q => w n o.D * f n o.2) O.law := by
    have hh := bandwidth hc
    have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := hh.eventually self_mem_nhdsWithin
    have hs := (show Tendsto (fun n => bwSeq c n * R) atTop (𝓝 0) by
      simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds he)
    filter_upwards [hp,hs,hN] with n hn hs' hN'
    have hmeas : Measurable (fun o : Obs q => w n o.D * f n o.2) :=
      ((wt_meas hk _ _ _).comp measurable_fst).mul ((hm n).comp measurable_snd)
    have hevent : ∀ᵐ d ∂O.lawD, w n d = 0 ∨ d ∈ Dplus O.dstar ε := by
      have hne : ∀ᵐ d ∂O.lawD, d ≠ O.dstar := by unfold Design.lawD; exact Measure.ae_ne _ _
      filter_upwards [hne] with d hd
      rcases lt_or_gt_of_ne hd with hlt | hgt
      · left; simp [w, weight, hlt.not_ge]
      by_cases h : d < O.dstar + ε
      · exact Or.inr ⟨hgt,h⟩
      have hr : R < |d - O.dstar| / bwSeq c n := by
        rw [lt_div_iff₀ hn, abs_of_pos (sub_pos.mpr hgt)]; change bwSeq c n * R < ε at hs'; nlinarith
      left; simp [w, weight, hR _ (hr.trans_le (le_abs_self _))]
    apply (Measure.integrable_compProd_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hevent] with d hd
      change Integrable (fun y => w n d * f n y) _
      rcases hd with hw | hmem
      · simp [hw]
      · exact (hi n d hmem).const_mul _
    · refine (integrable_const (B / bwSeq c n * |N|)).mono'
        (hmeas.stronglyMeasurable.norm.integral_kernel_prod_right').aestronglyMeasurable ?_
      filter_upwards [hevent] with d hd
      change ‖∫ y, ‖w n d * f n y‖ ∂O.obs d‖ ≤ _
      have hb' := hB O.dstar _ d hn
      change |w n d| ≤ _ at hb'
      simp only [Real.norm_eq_abs, abs_mul, integral_const_mul, abs_abs]
      rcases hd with hw | hmem
      · rw [hw, abs_zero, zero_mul]; exact mul_nonneg ((abs_nonneg _).trans hb') (abs_nonneg _)
      · rw [abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        exact mul_le_mul hb' ((hN' _ hmem).trans (le_abs_self _))
          (integral_nonneg fun _ => abs_nonneg _) ((abs_nonneg _).trans hb')
  refine ⟨hi', ?_⟩
  have hN'' : ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, |O.condE (f n) d| ≤ N := by
    filter_upwards [hN] with n hn d hd
    exact (abs_integral_le_integral_abs).trans (hn d hd)
  refine (moment hk hc he hf (hl _).1 k (fun n => O.condE (f n))
    (fun n => (hm n).stronglyMeasurable.integral_kernel.measurable) ⟨N,hN''⟩ L ht).congr' ?_
  filter_upwards [hi'] with n hn
  rw [Design.law, Measure.integral_compProd hn]
  simp only [Obs.D, integral_const_mul, Design.condE, w]

private theorem perturb (hX : IsIIDSample P X O) (f g : ℕ → Obs q → ℝ) (L : ℝ)
    (hc : ConvInProb P (fun n ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, g n (X i ω)) L)
    (hi : ∀ᶠ n in atTop, Integrable (fun o => |f n o - g n o|) O.law)
    (ht : Tendsto (fun n => ∫ o, |f n o - g n o| ∂O.law) atTop (𝓝 0)) :
    ConvInProb P (fun n ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, f n (X i ω)) L := by
  let := hX.1
  intro δ hδ
  have hd : 0 < δ/2 := by positivity
  let T := fun n o => |f n o - g n o|
  let U := fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, T n (X i ω)
  let V := fun (n : ℕ) ω => (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, g n (X i ω)
  have ht' : Tendsto (fun n => P {ω | δ/2 ≤ U n ω}) atTop (𝓝 0) := by
    have hlim := ENNReal.tendsto_ofReal (ht.div_const (δ/2))
    rw [zero_div, ENNReal.ofReal_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hi, eventually_gt_atTop 0] with n hn hn'
    have hne : (n:ℝ) ≠ 0 := by positivity
    have hm (i : ℕ) : Integrable (T n) (P.map (X i)) := by rw [hX.2.2.1 i]; exact hn
    have hi' (i : ℕ) : Integrable (fun ω => T n (X i ω)) P := (hm i).comp_measurable (hX.2.1 _)
    have hU : Integrable (U n) P := (integrable_finsetSum _ (fun i _ => hi' i)).const_mul _
    have heq : (∫ ω, U n ω ∂P) = ∫ o, T n o ∂O.law := by
      have hm' (i : ℕ) : (∫ ω, T n (X i ω) ∂P) = ∫ o, T n o ∂O.law := by
        rw [← hX.2.2.1 i, integral_map (hX.2.1 i).aemeasurable (hm i).aestronglyMeasurable]
      unfold U
      rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi' i)]; simp [hm',hne]
    have hnn : 0 ≤ᵐ[P] U n := Eventually.of_forall fun ω => by
      change 0 ≤ U n ω; unfold U T; positivity
    have hmark := mul_meas_ge_le_integral_of_nonneg hnn hU (δ/2)
    rw [heq, mul_comm] at hmark
    exact (ofReal_measureReal (μ := P) (s := {ω | δ/2 ≤ U n ω})).symm.le.trans
      (ENNReal.ofReal_le_ofReal ((le_div_iff₀ hd).mpr hmark))
  have hlim := ht'.add (hc _ hd)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  change δ/2 ≤ U n ω ∨ δ/2 ≤ |V n ω - L|
  have hle : |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - V n ω| ≤ U n ω := by
    unfold U V T
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  change δ ≤ |(n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω)) - L| at hω
  have := abs_sub_le ((n:ℝ)⁻¹ * (∑ i ∈ Finset.range n, f n (X i ω))) (V n ω) L
  by_contra! h; linarith

set_option maxHeartbeats 800000 in
private theorem weighted (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ)
    (f : Mark q → ℝ) (hm : Measurable f)
    (hi : ∀ d ∈ Dnbhd O.dstar ε, Integrable f (O.obs d))
    (hui : O.UIOn f (Dnbhd O.dstar ε))
    (hlim : HasSideLim Side.plus (fun t => O.condE f (O.dstar+t))) :
    ConvInProb P (fun n ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      weight K O.dstar (bwSeq c n) k (X i ω).D * f (X i ω).2)
      (O.fSide Side.plus * kgam K Side.plus k 1 * sideLim Side.plus (fun t => O.condE f (O.dstar+t))) := by
  let H := fun n => (bwSeq c n)⁻¹
  let E := fun n => {y | H n < |f y|}
  let g := fun n => (E n)ᶜ.indicator f
  let t := fun n => (E n).indicator (fun y => |f y|)
  have hE (n) : MeasurableSet (E n) := measurableSet_lt measurable_const hm.abs
  have hgm (n) : Measurable (g n) := hm.indicator (hE n).compl
  have htm (n) : Measurable (t n) := hm.abs.indicator (hE n)
  have hgi (n) (d) (hd : d ∈ Dplus O.dstar ε) : Integrable (g n) (O.obs d) :=
    (hi d (Or.inr hd)).indicator (hE n).compl
  have hti (n) (d) (hd : d ∈ Dplus O.dstar ε) : Integrable (t n) (O.obs d) :=
    (hi d (Or.inr hd)).abs.indicator (hE n)
  have htpos (n y) : 0 ≤ t n y := by unfold t; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  have herr (n y) : |f y - g n y| = t n y := by
    by_cases hy : y ∈ E n <;> simp [g,t,hy]
  have hH : Tendsto H atTop atTop := (bandwidth hc).inv_tendsto_nhdsGT_zero
  have ht0 : ∀ η > 0, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, O.condE (t n) d < η := by
    intro η hη
    obtain ⟨M,hM⟩ := hui η hη
    filter_upwards [hH.eventually (eventually_ge_atTop M)] with n hn d hd
    unfold Design.condE t
    rw [integral_indicator (hE n)]
    refine lt_of_le_of_lt ?_ (hM d (Or.inr hd))
    exact setIntegral_mono_set (hi d (Or.inr hd)).abs.integrableOn
      (Eventually.of_forall fun y => abs_nonneg _) (Eventually.of_forall fun y hy => hn.trans_lt hy)
  have htu (u : ℝ) (hu : 0 < u) : Tendsto (fun n => bwSeq c n * u) atTop (𝓝[>] (0:ℝ)) := by
    have hh := bandwidth hc
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const u, ?_⟩
    filter_upwards [hh.eventually self_mem_nhdsWithin] with n hn using mul_pos hn hu
  have hev (u : ℝ) (hu : 0 < u) : ∀ᶠ n in atTop, O.dstar + bwSeq c n * u ∈ Dplus O.dstar ε := by
    filter_upwards [(htu u hu).eventually (Ioo_mem_nhdsGT he)] with n hn
    exact ⟨lt_add_of_pos_right _ hn.1, add_lt_add_right hn.2 _⟩
  have htl (u : ℝ) (hu : 0 < u) : Tendsto (fun n => O.condE (t n) (O.dstar + bwSeq c n*u)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hev u hu,ht0 η hη] with n hd hn
    rw [Real.dist_eq, sub_zero, Design.condE, abs_of_nonneg (integral_nonneg (f := t n) (htpos n))]
    exact hn _ hd
  have htb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, O.condE (fun y => |t n y|) d ≤ N := by
    refine ⟨1, ?_⟩
    filter_upwards [ht0 1 one_pos] with n hn d hd
    simp only [abs_of_nonneg (htpos n _)]
    exact (hn d hd).le
  have hgb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, O.condE (fun y => |g n y|) d ≤ N := by
    obtain ⟨M,hM⟩ := hui 1 one_pos
    let S := {y | M < |f y|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hm.abs
    refine ⟨|M|+1, Eventually.of_forall fun n d hd => ?_⟩
    have hi' := (hi d (Or.inr hd)).abs.indicator hS
    refine (integral_mono (hgi n d hd).abs ((integrable_const |M|).add hi') ?_).trans ?_
    · intro y
      change |g n y| ≤ |M| + S.indicator (fun z => |f z|) y
      have hle : |g n y| ≤ |f y| := by by_cases hy : y ∈ E n <;> simp [g,hy]
      refine hle.trans ?_
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]; exact le_add_of_nonneg_left (abs_nonneg _)
      · rw [indicator_of_notMem hy, add_zero]; exact (le_of_not_gt hy).trans (le_abs_self _)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hi', integral_indicator hS]
      simpa using add_le_add_right (hM d (Or.inr hd)).le |M|
  let L := sideLim Side.plus (fun t => O.condE f (O.dstar + t))
  have hgl (u : ℝ) (hu : 0 < u) : Tendsto (fun n => O.condE (g n) (O.dstar + bwSeq c n*u)) atTop (𝓝 L) := by
    have hfl : Tendsto (fun t => O.condE f (O.dstar+t)) (𝓝[>] 0) (𝓝 L) := by
      obtain ⟨l,hll⟩ := hlim
      change Tendsto _ (𝓝[>] 0) _ at hll
      simpa only [L, sideLim, sideFilter, hll.limUnder_eq] using hll
    have hfl' := hfl.comp (htu u hu)
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hev u hu,ht0 (η/2) (half_pos hη), Metric.tendsto_nhds.mp hfl' _ (half_pos hη)] with n hd hn hl'
    let d := O.dstar + bwSeq c n * u
    have hdist : dist (O.condE f d) (O.condE (g n) d) < η/2 := by
      rw [Real.dist_eq, Design.condE, Design.condE, ← integral_sub (hi d (Or.inr hd)) (hgi n d hd)]
      apply lt_of_le_of_lt abs_integral_le_integral_abs
      simp only [herr]; exact hn _ hd
    rw [dist_comm] at hdist
    exact lt_of_le_of_lt (dist_triangle _ (O.condE f d) _) (by simpa using add_lt_add hdist hl')
  let w := fun n => weight K O.dstar (bwSeq c n) k
  have hp : ∀ᶠ n in atTop, 0 < bwSeq c n := (bandwidth hc).eventually self_mem_nhdsWithin
  have hwe : ∀ᶠ n in atTop, (fun o : Obs q => |w n o.D * f o.2 - w n o.D * g n o.2|) =
      (fun o : Obs q => w n o.D * t n o.2) := by
    filter_upwards [hp] with n hn
    funext o
    rw [← mul_sub, abs_mul, herr, abs_of_nonneg]
    by_cases hd : O.dstar ≤ o.D
    · have hnn := sub_nonneg.mpr hd
      unfold w weight; rw [if_pos hd]
      exact mul_nonneg (mul_nonneg (by positivity) (hk.1 _)) (by positivity)
    · simp [w,weight,hd]
  obtain ⟨hit,htt⟩ := mean_weighted hk hc he hf hl k t htm hti htb 0 htl
  rw [mul_zero] at htt
  refine perturb hX (fun n o => w n o.D * f o.2) (fun n o => w n o.D * g n o.2)
    (O.fSide Side.plus * kgam K Side.plus k 1 * L) ?_ ?_ ?_
  · obtain ⟨B,hB⟩ := wt_bound hk k
    refine iid_concentrate hX (fun n o => w n o.D * g n o.2) (fun n => ((wt_meas hk _ _ _).comp measurable_fst).mul
      ((hgm n).comp measurable_snd)) (fun n => B / bwSeq c n * H n) ?_ ?_ _
      (mean_weighted hk hc he hf hl k g hgm hgi hgb L hgl).2
    · filter_upwards [hp] with n hn o
      have hle : |g n o.2| ≤ H n := by
        by_cases hy : o.2 ∈ E n
        · simpa [g,hy,H] using (inv_nonneg.mpr hn.le)
        · simpa [g,hy] using (le_of_not_gt hy : |f o.2| ≤ H n)
      rw [abs_mul]
      exact mul_le_mul (hB _ _ _ hn) hle (abs_nonneg _) ((abs_nonneg _).trans (hB O.dstar _ o.D hn))
    · have lim := ((tendsto_rpow_neg_atTop (show 0 < (1/5 : ℝ) by norm_num)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul ((B/c^2)^2)
      rw [mul_zero] at lim
      refine lim.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
      have hpow : ((n:ℝ)^(1/5:ℝ))^5 = (n:ℝ) := by
        rw [← Real.rpow_mul_natCast hn'.le]; norm_num
      simp only [Function.comp_apply, H, bwSeq, Real.rpow_neg hn'.le]
      field_simp
      rw [hpow]
  · filter_upwards [hwe,hit] with n hn hi'
    rw [hn]; exact hi'
  · refine htt.congr' ?_
    filter_upwards [hwe] with n hn
    rw [hn]

private def probable (P : Measure Ω) : Filter (ℕ × Ω) where
  sets := {s | Tendsto (fun n => P {ω | (n,ω) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t h hs
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun _ => measure_mono fun _ he h' => he (hs h'))
  inter_sets := by
    intro s t h g
    change Tendsto (fun n => P {ω | (n,ω) ∉ s}) atTop (𝓝 0) at h
    change Tendsto (fun n => P {ω | (n,ω) ∉ t}) atTop (𝓝 0) at g
    have hu := h.add g
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => bot_le) (fun n => (measure_mono ?_).trans (measure_union_le _ _))
    intro ω hw
    change (n,ω) ∉ s ∨ (n,ω) ∉ t
    exact not_and_or.mp hw

private theorem highN : Tendsto Prod.fst (probable P) atTop := by
  refine tendsto_atTop.2 fun k => ?_
  change Tendsto (fun n => P {ω | ¬ k ≤ n}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn using by simp [hn]

private theorem cp {f : ℕ → Ω → ℝ} {a : ℝ} : ConvInProb P f a ↔
    Tendsto (fun z : ℕ × Ω => f z.1 z.2) (probable P) (𝓝 a) := by
  rw [ConvInProb, Metric.tendsto_nhds]
  refine forall_congr' fun δ => forall_congr' fun _ => ?_
  change _ ↔ Tendsto (fun n => P {ω | ¬ dist (f n ω) a < δ}) atTop (𝓝 0)
  simp only [not_lt, Real.dist_eq]

private theorem noCut (hX : IsIIDSample P X O) :
    ∀ᶠ z in probable P, ∀ i, (X i z.2).D ≠ O.dstar := by
  have ha : ∀ᵐ ω ∂P, ∀ i, (X i ω).D ≠ O.dstar := by
    refine ae_all_iff.mpr fun i => ?_
    have he : ∀ᵐ o ∂P.map (X i), o.1 ≠ O.dstar := by
      rw [hX.2.2.1, Design.law]
      apply Measure.ae_compProd_of_ae_fst _ (measurableSet_singleton _).compl
      unfold Design.lawD
      exact Measure.ae_ne _ _
    exact ae_of_ae_map (hX.2.1 i).aemeasurable he
  change Tendsto (fun _ : ℕ => P {ω | ¬ ∀ i, (X i ω).D ≠ O.dstar}) atTop (𝓝 0)
  rw [ae_iff] at ha
  simp only [ha]; exact tendsto_const_nhds

private theorem taylorRight {f : ℝ → ℝ} (he : 0 < ε) (hf : ContDiffOn ℝ 3 f (Ioo 0 ε))
    (hl : ∀ m ≤ 2, HasSideLim Side.plus (iteratedDeriv m f)) :
    Tendsto (fun t => (f t - gDer Side.plus f 0 - t * gDer Side.plus f 1) / t^2)
      (𝓝[>] 0) (𝓝 (gDer Side.plus f 2 / 2)) := by
  have hd (m : ℕ) (hm : m ≤ 2) : Tendsto (iteratedDeriv m f) (𝓝[>] 0) (𝓝 (gDer Side.plus f m)) := by
    obtain ⟨L,hL⟩ := hl m hm
    change Tendsto _ (𝓝[>] 0) _ at hL
    simpa only [gDer, sideLim, sideFilter, hL.limUnder_eq] using hL
  have h0 := hd 0 (by decide)
  have h1 := hd 1 (by decide)
  have h2 := hd 2 le_rfl
  rw [iteratedDeriv_zero] at h0
  rw [iteratedDeriv_one] at h1
  rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
  have hI : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds (f := id) tendsto_id
  have hc (x : ℝ) (hx : x ∈ Ioo 0 ε) := hf.contDiffAt (isOpen_Ioo.mem_nhds hx)
  refine HasDerivAt.lhopital_zero_right_on_Ioo (f' := fun t => deriv f t - gDer Side.plus f 1)
    (g' := fun t => 2*t) he ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simpa using! (((hc x hx).differentiableAt (by norm_num)).hasDerivAt.sub_const
      (gDer Side.plus f 0)).sub ((hasDerivAt_id' x).mul_const (gDer Side.plus f 1))
  · intro x hx; simpa using! (hasDerivAt_id' x).pow 2
  · exact fun x hx => mul_ne_zero (by norm_num) hx.1.ne'
  · simpa using (h0.sub_const (gDer Side.plus f 0)).sub (hI.mul_const (gDer Side.plus f 1))
  · simpa using hI.pow 2
  · refine HasDerivAt.lhopital_zero_right_on_Ioo (f' := deriv (deriv f)) (g' := fun _ => 2) he
      ?_ ?_ (fun _ _ => by norm_num) ?_ ?_ (h2.div_const 2)
    · intro x hx
      have hcd : ContDiffAt ℝ 1 (deriv f) x := (hc x hx).derivWithin (by norm_num)
      exact hcd.differentiableAt_one.hasDerivAt.sub_const _
    · intro x hx; simpa using (hasDerivAt_id' x).const_mul 2
    · simpa using h1.sub_const (gDer Side.plus f 1)
    · simpa using hI.const_mul 2

private theorem atWeight (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝[>] (0:ℝ), p t) (k : ℕ) :
    ∀ᶠ z in probable P, ∀ i, weight K O.dstar (bwSeq c z.1) k (X i z.2).D = 0 ∨
      p ((X i z.2).D - O.dstar) := by
  obtain ⟨r,hr,hpr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hp
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  have hh := (bandwidth hc).comp (highN (P := P))
  have hs := (show Tendsto (fun z : ℕ × Ω => bwSeq c z.1 * R) (probable P) (𝓝 0) by
    simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds hr)
  filter_upwards [hh.eventually self_mem_nhdsWithin, hs, noCut hX] with z hz hs' hne i
  change 0 < bwSeq c z.1 at hz
  change bwSeq c z.1 * R < r at hs'
  rcases lt_or_gt_of_ne (hne i) with h | h
  · left; simp [weight,h.not_ge]
  by_cases h' : (X i z.2).D - O.dstar < r
  · exact Or.inr (hpr ⟨sub_pos.mpr h,h'⟩)
  have hr' : R < |(X i z.2).D - O.dstar| / bwSeq c z.1 := by
    rw [lt_div_iff₀ hz, abs_of_pos (sub_pos.mpr h)]; nlinarith
  left; simp [weight,hR _ (hr'.trans_le (le_abs_self _))]

private theorem localMoment (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ)
    {f : ℝ → ℝ} {a : ℝ} (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun z : ℕ × Ω => (z.1:ℝ)⁻¹ * ∑ i ∈ Finset.range z.1,
      weight K O.dstar (bwSeq c z.1) k (X i z.2).D * f ((X i z.2).D - O.dstar))
      (probable P) (𝓝 (O.fSide Side.plus * kgam K Side.plus k 1 * a)) := by
  let w := fun (z : ℕ × Ω) i => weight K O.dstar (bwSeq c z.1) k (X i z.2).D
  let S := fun z : ℕ × Ω => (z.1:ℝ)⁻¹ * ∑ i ∈ Finset.range z.1, w z i
  let L := O.fSide Side.plus * kgam K Side.plus k 1
  have hS := cp.mp (scalar hX hk hc he hf hl k)
  change Tendsto S (probable P) (𝓝 L) at hS
  have hb := hS.eventually (gt_mem_nhds (show L < |L|+1 by linarith [le_abs_self L]))
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let η := (δ/2) / (|L| + 1)
  have hη : 0 < η := by unfold η; positivity
  have hnear := atWeight hX hk hc (Metric.tendsto_nhds.mp ha η hη) k
  filter_upwards [hb,hnear,Metric.tendsto_nhds.mp (hS.mul_const a) _ (half_pos hδ),
    highN.eventually ((bandwidth hc).eventually self_mem_nhdsWithin)] with z hz hn hs hp
  refine lt_of_le_of_lt (dist_triangle _ (S z * a) _) (lt_of_lt_of_eq
    (add_lt_add ?_ hs) (add_halves δ))
  rw [Real.dist_eq]
  have hbound : S z * η < δ/2 := by
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right hz hη) ?_
    unfold η; field_simp
  refine lt_of_le_of_lt ?_ hbound
  unfold S
  rw [mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (z.1:ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  change |w z i * f _ - w z i * a| ≤ w z i * η
  rw [← mul_sub, abs_mul]
  change 0 < bwSeq c z.1 at hp
  have hw : 0 ≤ w z i := by
    by_cases hd : O.dstar ≤ (X i z.2).D
    · have hnn := sub_nonneg.mpr hd
      unfold w weight; rw [if_pos hd]
      exact mul_nonneg (mul_nonneg (by positivity) (hk.1 _)) (by positivity)
    · simp [w,weight,hd]
  rw [abs_of_nonneg hw]
  rcases hn i with hi | hi
  · simp [w,hi]
  · rw [Real.dist_eq] at hi
    exact mul_le_mul_of_nonneg_left hi.le hw

private theorem matLim {ι : Type*} {A : Matrix ι ι ℝ} {G : ℕ → Ω → Matrix ι ι ℝ}
    (hG : ConvInProbMat P G A) : Tendsto (fun z => G z.1 z.2) (probable P) (𝓝 A) :=
  by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have h := cp.mp (hG i j)
    exact h

private theorem invLim {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {G : ℕ × Ω → Matrix ι ι ℝ} {v : ι → ℝ} {V : ℕ × Ω → ι → ℝ}
    (hG : Tendsto G (probable P) (𝓝 A)) (hA : IsUnit A.det) (hV : Tendsto V (probable P) (𝓝 v)) :
    Tendsto (fun z => (G z)⁻¹ *ᵥ V z) (probable P) (𝓝 (A⁻¹ *ᵥ v)) := by
  have hi := (continuousAt_matrix_inv A (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hA.ne_zero)).tendsto.comp hG
  exact (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (hi.prodMk_nhds hV)

private theorem fitId {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) (w y r : ℕ → ℝ) (u v : ℕ → ι → ℝ) (β : ι → ℝ) (h : ℝ)
    (A : Matrix ι ι ℝ) (heq : A = Tuning.avg n (fun i => w i • vecMulVec (u i) (v i)))
    (hi : IsUnit A.det) :
    (h^2)⁻¹ • (A⁻¹ *ᵥ Tuning.avg n (fun i => (w i * y i) • u i) - β -
      A⁻¹ *ᵥ Tuning.avg n (fun i => (w i * r i) • u i)) =
    A⁻¹ *ᵥ Tuning.avg n (fun i => (w i * ((y i - v i ⬝ᵥ β - r i) / h^2)) • u i) := by
  have hc : A⁻¹ *ᵥ (A *ᵥ β) = β := by rw [mulVec_mulVec, nonsing_inv_mul _ hi, one_mulVec]
  conv_lhs => enter [2,1,2]; rw [← hc]
  rw [← mulVec_sub, ← mulVec_sub, ← mulVec_smul]
  congr 1
  rw [heq, Tuning.avg, Tuning.avg, Tuning.avg, Tuning.avg, smul_mulVec, sum_mulVec,
    ← smul_sub, ← smul_sub, smul_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mulVec, vecMulVec_mulVec]
  ext j
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, op_smul_eq_mul]
  ring

private theorem scaleC (hc : 0 < c) (n : ℕ) (hn : 0 < n) :
    Real.sqrt (n * bwSeq c n) * bwSeq c n ^ 2 = constC c := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < bwSeq c n := by unfold bwSeq; positivity
  have hpow : bwSeq c n ^ 5 = c ^ 5 / n := by
    rw [bwSeq, mul_pow, ← Real.rpow_mul_natCast hn'.le]
    norm_num [div_eq_mul_inv, Real.rpow_neg hn'.le]
  have hC : 0 < constC c := by unfold constC; positivity
  apply (sq_eq_sq₀ (by positivity) hC.le).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), constC, ← Real.rpow_mul_natCast hc.le]
  norm_num
  rw [show (n:ℝ)*bwSeq c n * (bwSeq c n ^ 2)^2 = n * bwSeq c n ^ 5 by ring, hpow]
  field_simp

private theorem linBias (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (k : ℕ)
    {f : ℝ → ℝ} (hd : ContDiffOn ℝ 3 f (Ioo 0 ε))
    (hb : ∀ m ≤ 2, HasSideLim Side.plus (iteratedDeriv m f)) :
    Tendsto (fun z : ℕ × Ω => (z.1:ℝ)⁻¹ * ∑ i ∈ Finset.range z.1,
      weight K O.dstar (bwSeq c z.1) k (X i z.2).D *
        ((f ((X i z.2).D-O.dstar) - gDer Side.plus f 0 -
          ((X i z.2).D-O.dstar)*gDer Side.plus f 1) / (bwSeq c z.1)^2))
      (probable P) (𝓝 (O.fSide Side.plus * kgam K Side.plus (k+2) 1 * (gDer Side.plus f 2 / 2))) := by
  refine (localMoment hX hk hc he hf hl (k+2) (taylorRight he hd hb)).congr' ?_
  filter_upwards [noCut hX] with z hz
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ht := sub_ne_zero.mpr (hz i)
  rw [weight, weight, pow_add, div_pow _ _ 2]
  field_simp

private theorem remainderBound (hk : Assumption8 K) (hc : 0 < c) {f : ℝ → ℝ} {a : ℝ}
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) (k : ℕ) (d₀ : ℝ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      0 ≤ e n ∧ ∀ d ≠ d₀, weight K d₀ (bwSeq c n) k d = 0 ∨ |f (d-d₀)-a| ≤ e n := by
  obtain ⟨R,hR⟩ := hk.2.2.2.2.1
  let S := fun n => insert (0:ℝ) ((fun t => |f t - a|) '' Ioc 0 (bwSeq c n * R))
  have hS (n) : (0:ℝ) ∈ S n := mem_insert _ _
  have hh := bandwidth hc
  have hu (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, δ ∈ upperBounds (S n) := by
    obtain ⟨r,hr,hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (Metric.tendsto_nhds.mp ha δ hδ)
    have hs' := (show Tendsto (fun n => bwSeq c n * R) atTop (𝓝 0) by
      simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const R).eventually (gt_mem_nhds hr)
    filter_upwards [hs'] with n hn
    intro y hy
    rcases hy with rfl | ⟨t,ht,rfl⟩
    · exact hδ.le
    · have ht' : dist (f t) a < δ := hs ⟨ht.1,ht.2.trans_lt hn⟩
      rw [Real.dist_eq] at ht'; exact ht'.le
  refine ⟨fun n => sSup (S n), ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [hu _ (half_pos hδ)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_csSup ⟨_,hn⟩ (hS n))]
    exact (csSup_le ⟨_,hS n⟩ hn).trans_lt (half_lt_self hδ)
  · filter_upwards [hu 1 one_pos, hh.eventually self_mem_nhdsWithin] with n hn hp
    change 0 < bwSeq c n at hp
    refine ⟨le_csSup ⟨_,hn⟩ (hS n), fun d hd => ?_⟩
    rcases lt_or_gt_of_ne hd with h | h
    · left; simp [weight,h.not_ge]
    by_cases h' : d - d₀ ≤ bwSeq c n * R
    · right; exact le_csSup ⟨_,hn⟩ (Or.inr ⟨d-d₀, ⟨sub_pos.mpr h,h'⟩,rfl⟩)
    have hr' : R < |d - d₀| / bwSeq c n := by
      rw [lt_div_iff₀ hp, abs_of_pos (sub_pos.mpr h)]; nlinarith
    left; simp [weight,hR _ (hr'.trans_le (le_abs_self _))]

private theorem markBias (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (hi : O.MeansIntegrable ε)
    (hui : O.DesignUI ε) (k : ℕ) (j : Fin q) {f : ℝ → ℝ} {a : ℝ}
    (ha : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun z : ℕ × Ω => (z.1:ℝ)⁻¹ * ∑ i ∈ Finset.range z.1,
      weight K O.dstar (bwSeq c z.1) k (X i z.2).D * (X i z.2).Z j * f ((X i z.2).D - O.dstar))
      (probable P) (𝓝 (O.fSide Side.plus * kgam K Side.plus k 1 * O.muZ0 Side.plus j * a)) := by
  let Z := fun y : Mark q => y.2.2.1 j
  have hm : Measurable Z := by unfold Z; fun_prop
  have hiZ (d) (hd : d ∈ Dnbhd O.dstar ε) : Integrable Z (O.obs d) := (hi d hd).2.2.1 j
  have hz := weighted hX hk hc he hf hl k Z hm hiZ (hui.2.2.1 j) ((hl _).2.2.2.1 j)
  obtain ⟨e,he0,he'⟩ := remainderBound hk hc ha k O.dstar
  let t := fun n y => e n * |Z y|
  obtain ⟨M,hM⟩ := hui.2.2.1 j 1 one_pos
  have hb (d) (hd : d ∈ Dplus O.dstar ε) : O.condE (fun y => |Z y|) d ≤ |M|+1 := by
    let S := {y | M < |Z y|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const hm.abs
    have hi' := (hiZ d (Or.inr hd)).abs.indicator hS
    refine (integral_mono (hiZ d (Or.inr hd)).abs ((integrable_const |M|).add hi') ?_).trans ?_
    · intro y
      change |Z y| ≤ |M| + S.indicator (fun z => |Z z|) y
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy]; exact le_add_of_nonneg_left (abs_nonneg _)
      · rw [indicator_of_notMem hy, add_zero]; exact (le_of_not_gt hy).trans (le_abs_self _)
    · simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hi', integral_indicator hS]
      simpa [S,Z] using add_le_add_right (hM d (Or.inr hd)).le |M|
  have htb : ∃ N : ℝ, ∀ᶠ n in atTop, ∀ d ∈ Dplus O.dstar ε, O.condE (fun y => |t n y|) d ≤ N := by
    refine ⟨|M|+1, ?_⟩
    filter_upwards [he',he0.eventually (gt_mem_nhds one_pos)] with n hn hlt d hd
    simp only [Design.condE,t,abs_mul,abs_abs,abs_of_nonneg hn.1, integral_const_mul]
    simpa using! mul_le_mul (show e n ≤ 1 from le_of_lt hlt) (hb d hd)
      (integral_nonneg fun _ => abs_nonneg _) zero_le_one
  have htl (u : ℝ) (hu : 0 < u) : Tendsto (fun n => O.condE (t n) (O.dstar + bwSeq c n*u)) atTop (𝓝 0) := by
    have hh := bandwidth hc
    have hs := (show Tendsto (fun n => bwSeq c n*u) atTop (𝓝 0) by
      simpa using (tendsto_nhdsWithin_iff.mp hh).1.mul_const u).eventually (gt_mem_nhds he)
    have hlim := he0.mul_const (|M|+1)
    rw [zero_mul] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [he'] with n hn
      exact integral_nonneg fun y => mul_nonneg hn.1 (abs_nonneg _)
    · filter_upwards [he',hs,hh.eventually self_mem_nhdsWithin] with n hn hs' hp
      rw [Design.condE]; unfold t; rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hb _ ⟨lt_add_of_pos_right _ (mul_pos hp hu), add_lt_add_right hs' _⟩) hn.1
  obtain ⟨hit,htt⟩ := mean_weighted hk hc he hf hl k t (fun n => measurable_const.mul hm.abs)
    (fun n d hd => (hiZ d (Or.inr hd)).abs.const_mul _) htb 0 htl
  rw [mul_zero] at htt
  let w := fun n => weight K O.dstar (bwSeq c n) k
  let F := fun n (o : Obs q) => w n o.D * t n o.2
  have hwp n (hp : 0 < bwSeq c n) d : 0 ≤ w n d := by
    by_cases hd : O.dstar ≤ d
    · have hnn := sub_nonneg.mpr hd
      unfold w weight; rw [if_pos hd]
      exact mul_nonneg (mul_nonneg (by positivity) (hk.1 _)) (by positivity)
    · simp [w,weight,hd]
  have hp := (bandwidth hc).eventually self_mem_nhdsWithin
  have hFE : ∀ᶠ n in atTop, (fun o => |F n o - 0|) = F n := by
    filter_upwards [he',hp] with n hn hn'
    funext o
    rw [sub_zero, abs_of_nonneg (mul_nonneg (hwp n hn' _) (mul_nonneg hn.1 (abs_nonneg _)) : 0 ≤ F n o)]
  have hd := perturb hX F (fun _ _ => 0) 0 (by intro δ hδ; simp [hδ.not_ge])
    (by filter_upwards [hit,hFE] with n hn h; rw [h]; exact hn)
    (by refine htt.congr' ?_; filter_upwards [hFE] with n hn; rw [hn])
  have hZ := (cp.mp hz).mul_const a
  have hD := cp.mp hd
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [Metric.tendsto_nhds.mp hZ _ (half_pos hδ), Metric.tendsto_nhds.mp hD _ (half_pos hδ),
    highN.eventually he', highN.eventually hp, noCut hX] with z h1 h2 hn hn' hne
  refine lt_of_le_of_lt (dist_triangle _ _ _) (lt_of_lt_of_eq (add_lt_add (lt_of_le_of_lt ?_ h2) h1) (add_halves δ))
  simp only [Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (z.1:ℝ)⁻¹)]
  rw [mul_assoc, Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (z.1:ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum ?_) (le_abs_self _))
  intro i _
  change |w z.1 (X i z.2).D * (X i z.2).Z j * f _ - w z.1 (X i z.2).D * (X i z.2).Z j * a| ≤
    w z.1 (X i z.2).D * (e z.1 * |(X i z.2).Z j|)
  rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hwp _ hn' _), mul_comm (e z.1), ← mul_assoc]
  rcases hn.2 _ (hne i) with h | h
  · simp [w,h]
  · exact mul_le_mul_of_nonneg_left h (mul_nonneg (hwp _ hn' _) (abs_nonneg _))

private theorem linZ (hX : IsIIDSample P X O) (hk : Assumption8 K) (hc : 0 < c)
    (he : 0 < ε) (hf : O.Assumption7c ε) (hl : O.MeanLimits) (hi : O.MeansIntegrable ε) (hui : O.DesignUI ε) (j : Fin q)
    {f : ℝ → ℝ} (hd : ContDiffOn ℝ 3 f (Ioo 0 ε))
    (hb : ∀ m ≤ 2, HasSideLim Side.plus (iteratedDeriv m f)) :
    Tendsto (fun z : ℕ × Ω => (z.1:ℝ)⁻¹ * ∑ i ∈ Finset.range z.1,
      weight K O.dstar (bwSeq c z.1) 0 (X i z.2).D * (X i z.2).Z j *
        ((f ((X i z.2).D-O.dstar) - gDer Side.plus f 0 -
          ((X i z.2).D-O.dstar)*gDer Side.plus f 1) / (bwSeq c z.1)^2))
      (probable P) (𝓝 (O.fSide Side.plus * kgam K Side.plus 2 1 * O.muZ0 Side.plus j * (gDer Side.plus f 2 / 2))) := by
  refine (markBias hX hk hc he hf hl hi hui 2 j (taylorRight he hd hb)).congr' ?_
  filter_upwards [noCut hX] with z hz
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ht := sub_ne_zero.mpr (hz i)
  simp only [weight, pow_zero, mul_one, div_pow]
  field_simp

set_option maxHeartbeats 1000000 in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {q : ℕ} {𝒰 Hy Hw Ha : Type*}
    [MeasurableSpace 𝒰] [MeasurableSpace Hy] [MeasurableSpace Hw] [MeasurableSpace Ha]
    (M : Model (Vec q) 𝒰 (Vec q) Hy Hw Ha) (O : Design q) (P : Measure Ω) (X : ℕ → Ω → Obs q)
    (ε : ℝ) (Zε : Set (Vec q)) (K : ℝ → ℝ) (ch cb : ℝ) (g : Side → ℝ → ℝ) (γ : Side → Vec q)
    (hc : Thm2Conditions M O P X ε Zε K ch cb g γ)
    (hui : O.DesignUI ε)
    (hinv : IsUnit (O.Psi1 K Side.plus).det ∧ IsUnit (O.Psi2 K Side.plus).det) :
    ConvInProbVec P (fun n ω =>
        ((tuningAt K O.dstar ch cb n).PsiHat1 Side.plus (path X ω) n)⁻¹ *ᵥ
            (Real.sqrt (n * (bwSeq ch n)) • (tuningAt K O.dstar ch cb n).etaHatIV Side.plus (path X ω) n) -
          (Real.sqrt (n * (bwSeq ch n)) * (bwSeq ch n) ^ 2 *
              (((tuningAt K O.dstar ch cb n).PsiHat2 Side.plus (path X ω) n)⁻¹ *ᵥ
                (((n : ℝ) * (bwSeq cb n) ^ 2)⁻¹ • ∑ i ∈ Finset.range n,
                  ((tuningAt K O.dstar ch cb n).wt Side.plus (bwSeq cb n) (X i ω) *
                      O.residY (g Side.plus) (γ Side.plus) (X i ω)) •
                    Sum.elim ((tuningAt K O.dstar ch cb n).R2 (X i ω)) (X i ω).Z)) (Sum.inl 2)) •
            (((tuningAt K O.dstar ch cb n).PsiHat1 Side.plus (path X ω) n)⁻¹ *ᵥ (tuningAt K O.dstar ch cb n).OmegaHat Side.plus (path X ω) n) -
          (O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus (g Side.plus))
      (fun _ => 0) := by
  have hG1 : Tendsto (fun z : ℕ × Ω => (tuningAt K O.dstar ch cb z.1).PsiHat1 Side.plus (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi1 K Side.plus)) := by
    refine matLim (G := fun n ω => (tuningAt K O.dstar ch cb n).PsiHat1 Side.plus (path X ω) n) ?_
    intro i j
    have r (T : Tuning) (o : Obs q) (a : Fin 2) : T.R1 o a = ((o.D - T.dstar) / T.h) ^ a.val := by
      fin_cases a <;> simp [Tuning.R1]
    rcases i with i | i <;> rcases j with j | j
    · have ht := scalar hc.sample hc.a8 hc.ch_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits (i.val+j.val)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Sum.elim_inl, r, pow_add,
        Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
    · have ht := weighted hc.sample hc.a8 hc.ch_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits i.val
        (fun y => y.2.1 j) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.1 j)
        (hui.2.1 j) ((hc.meanLimits _).2.2.1 j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, r,
        Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
    · have ht := weighted hc.sample hc.a8 hc.ch_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits j.val
        (fun y => y.2.2.1 i) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.2.1 i)
        (hui.2.2.1 i) ((hc.meanLimits _).2.2.2.1 i)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, r, Obs.Z, Design.muZ0, Design.muZ, mul_comm, mul_left_comm,
        Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
    · have ht := weighted hc.sample hc.a8 hc.ch_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits 0
        (fun y => y.2.2.1 i * y.2.1 j) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.2.2.1 i j)
        (hui.2.2.2.1 i j) ((hc.meanLimits _).2.2.2.2.1 i j)
      simpa only [Tuning.PsiHat1, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi1, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, pow_zero, mul_one,
        Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
  have hG2 : Tendsto (fun z : ℕ × Ω => (tuningAt K O.dstar ch cb z.1).PsiHat2 Side.plus (path X z.2) z.1)
      (probable P) (𝓝 (O.Psi2 K Side.plus)) := by
    refine matLim (G := fun n ω => (tuningAt K O.dstar ch cb n).PsiHat2 Side.plus (path X ω) n) ?_
    intro i j
    have r (T : Tuning) (o : Obs q) (a : Fin 3) : T.R2 o a = ((o.D - T.dstar) / T.b) ^ a.val := by
      fin_cases a <;> simp [Tuning.R2]
    rcases i with i | i <;> rcases j with j | j
    · have ht := scalar hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits (i.val+j.val)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Sum.elim_inl, r, pow_add,
        Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
    · have ht := weighted hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits i.val
        (fun y => y.2.1 j) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.1 j)
        (hui.2.1 j) ((hc.meanLimits _).2.2.1 j)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr, r,
        Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
    · have ht := weighted hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits j.val
        (fun y => y.2.2.1 i) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.2.1 i)
        (hui.2.2.1 i) ((hc.meanLimits _).2.2.2.1 i)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₂₁, Sum.elim_inl, Sum.elim_inr, r, Obs.Z, Design.muZ0, Design.muZ, mul_comm, mul_left_comm,
        Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
    · have ht := weighted hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits 0
        (fun y => y.2.2.1 i * y.2.1 j) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.2.2.1 i j)
        (hui.2.2.2.1 i j) ((hc.meanLimits _).2.2.2.2.1 i j)
      simpa only [Tuning.PsiHat2, Tuning.avg, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, vecMulVec_apply, Design.Psi2, Matrix.fromBlocks_apply₂₂, Sum.elim_inr, pow_zero, mul_one,
        Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
  have hΛ : Tendsto (fun z : ℕ × Ω => (tuningAt K O.dstar ch cb z.1).OmegaHat Side.plus (path X z.2) z.1)
      (probable P) (𝓝 (O.Omega K Side.plus)) := by
    have hv : ConvInProbVec P (fun n ω => (tuningAt K O.dstar ch cb n).OmegaHat Side.plus (path X ω) n) (O.Omega K Side.plus) := by
      intro i
      cases i with
      | inl i =>
        have ht := scalar hc.sample hc.a8 hc.ch_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits (2+i.val)
        have r (T : Tuning) (o : Obs q) (a : Fin 2) : T.R1 o a = ((o.D - T.dstar) / T.h) ^ a.val := by
          fin_cases a <;> simp [Tuning.R1]
        have l : O.Omega K Side.plus (Sum.inl i) = O.fSide Side.plus * kgam K Side.plus (2+i.val) 1 := by
          fin_cases i <;> rfl
        simpa only [Tuning.OmegaHat, Tuning.avg, Pi.smul_apply, Finset.sum_apply, l,
          smul_eq_mul, Sum.elim_inl, r, Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc, pow_add] using! ht
      | inr j =>
        have ht := weighted hc.sample hc.a8 hc.ch_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits 2
          (fun y => y.2.2.1 j) (by fun_prop) (fun d hd => (hc.meansIntegrable d hd).2.2.1 j)
          (hui.2.2.1 j) ((hc.meanLimits _).2.2.2.1 j)
        simpa only [Tuning.OmegaHat, Tuning.avg, Pi.smul_apply, Finset.sum_apply, Design.Omega,
          smul_eq_mul, Sum.elim_inr, Tuning.wt, Tuning.sideInd, tuningAt, path, weight, mul_assoc] using! ht
    refine tendsto_pi_nhds.mpr fun a => ?_
    have h := cp.mp (hv a)
    exact h
  let T := tuningAt K O.dstar ch cb
  let A := fun z : ℕ × Ω => (T z.1).PsiHat2 Side.plus (path X z.2) z.1
  let u := fun (z : ℕ × Ω) i => Sum.elim ((T z.1).R2 (X i z.2)) (X i z.2).Z
  let v := fun (z : ℕ × Ω) i => Sum.elim ((T z.1).R2 (X i z.2)) (X i z.2).W
  let w := fun (z : ℕ × Ω) i => (T z.1).wt Side.plus (bwSeq cb z.1) (X i z.2)
  let f := g Side.plus
  let β := fun n => Sum.elim ![gDer Side.plus f 0, bwSeq cb n * gDer Side.plus f 1, 0] (γ Side.plus)
  let y := fun (z : ℕ × Ω) i => (X i z.2).Y
  let r := fun (z : ℕ × Ω) i => O.residY f (γ Side.plus) (X i z.2)
  let B := fun z : ℕ × Ω => Tuning.avg z.1 (fun i =>
    (w z i * ((y z i - v z i ⬝ᵥ β z.1 - r z i) / (bwSeq cb z.1)^2)) • u z i)
  have hd (z : ℕ × Ω) (hz : 0 < bwSeq cb z.1) (i : ℕ) :
      y z i - v z i ⬝ᵥ β z.1 - r z i = f ((X i z.2).D - O.dstar) - gDer Side.plus f 0 -
        ((X i z.2).D - O.dstar) * gDer Side.plus f 1 := by
    unfold v β
    rw [sumElim_dotProduct_sumElim]
    have hp : (T z.1).R2 (X i z.2) ⬝ᵥ ![gDer Side.plus f 0, bwSeq cb z.1 * gDer Side.plus f 1, 0] =
        gDer Side.plus f 0 + ((X i z.2).D - O.dstar) * gDer Side.plus f 1 := by
      simp [T, tuningAt, Tuning.R2, dotProduct, Fin.sum_univ_three]; field_simp
    rw [hp]
    unfold y r Design.residY
    ring
  let b : Fin 3 ⊕ Fin q → ℝ := Pi.single (Sum.inl 2) (gDer Side.plus f 2 / 2)
  have hb : Tendsto B (probable P) (𝓝 (O.Psi2 K Side.plus *ᵥ b)) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    rcases a with a | j
    · have h := linBias hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits a.val
        hc.a7.1.1.1 (hc.biasLimits.1 _).1
      have heq : (O.Psi2 K Side.plus *ᵥ b) (Sum.inl a) =
          O.fSide Side.plus * kgam K Side.plus (a.val+2) 1 * (gDer Side.plus f 2 / 2) := by
        unfold b
        rw [mulVec_single]; rfl
      rw [heq]
      refine h.congr' ?_
      filter_upwards [highN.eventually ((bandwidth hc.cb_pos).eventually self_mem_nhdsWithin)] with z hz
      change 0 < bwSeq cb z.1 at hz
      simp only [B, Tuning.avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have hu : u z i (Sum.inl a) = (((X i z.2).D - O.dstar) / bwSeq cb z.1)^a.val := by
        fin_cases a <;> simp [u, T, tuningAt, Tuning.R2]
      rw [hd z hz i,hu]
      rw [show weight K O.dstar (bwSeq cb z.1) a.val (X i z.2).D =
        w z i * (((X i z.2).D - O.dstar) / bwSeq cb z.1)^a.val from rfl]
      unfold f; ring
    · have h := linZ hc.sample hc.a8 hc.cb_pos hc.eps_pos hc.a7.2.2.1 hc.meanLimits hc.meansIntegrable hui j
        hc.a7.1.1.1 (hc.biasLimits.1 _).1
      have heq : (O.Psi2 K Side.plus *ᵥ b) (Sum.inr j) =
          O.fSide Side.plus * kgam K Side.plus 2 1 * O.muZ0 Side.plus j * (gDer Side.plus f 2 / 2) := by
        unfold b
        rw [mulVec_single]
        change O.fSide Side.plus * (O.muZ0 Side.plus j * kgam K Side.plus 2 1) *
          (gDer Side.plus f 2 / 2) = _
        ring
      rw [heq]
      refine h.congr' ?_
      filter_upwards [highN.eventually ((bandwidth hc.cb_pos).eventually self_mem_nhdsWithin)] with z hz
      change 0 < bwSeq cb z.1 at hz
      simp only [B, Tuning.avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [hd z hz i, show u z i (Sum.inr j) = (X i z.2).Z j from rfl]
      rw [show weight K O.dstar (bwSeq cb z.1) 0 (X i z.2).D = w z i by
        rw [weight, pow_zero, mul_one]; rfl]
      unfold f; ring
  have hV := invLim hG2 hinv.2 hb
  rw [mulVec_mulVec, nonsing_inv_mul _ hinv.2, one_mulVec] at hV
  have hV2 := tendsto_pi_nhds.mp hV (Sum.inl 2)
  have hb2 : b (Sum.inl 2) = gDer Side.plus f 2 / 2 := by simp [b]
  rw [hb2] at hV2
  have hU := invLim hG1 hinv.1 hΛ
  intro a
  have hs := (hV2.const_mul (constC ch)).mul (tendsto_pi_nhds.mp hU a)
  have he : constC ch * (gDer Side.plus f 2 / 2) *
      ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.Omega K Side.plus) a =
      ((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus f) a := by
    simp only [Design.etaIV, mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [he] at hs
  have hs' := hs.sub_const (((O.Psi1 K Side.plus)⁻¹ *ᵥ O.etaIV K ch Side.plus f) a)
  rw [sub_self] at hs'
  apply cp.mpr
  refine hs'.congr' ?_
  have hunit := (continuous_id.matrix_det.continuousAt.tendsto.comp hG2).eventually
    (isOpen_ne.mem_nhds hinv.2.ne_zero)
  filter_upwards [hunit, highN.eventually (eventually_gt_atTop 0)] with z hz hn
  change 0 < z.1 at hn
  have ha : IsUnit (A z).det := isUnit_iff_ne_zero.mpr hz
  have hid := fitId z.1 (w z) (y z) (r z) (u z) (v z) (β z.1) (bwSeq cb z.1) (A z) rfl ha
  have h0 : β z.1 (Sum.inl 2) = 0 := rfl
  let U := ((T z.1).PsiHat1 Side.plus (path X z.2) z.1)⁻¹ *ᵥ
    (T z.1).OmegaHat Side.plus (path X z.2) z.1
  change constC ch * ((A z)⁻¹ *ᵥ B z) (Sum.inl 2) * U a - _ = _
  unfold B
  rw [← hid, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.sub_apply, h0, ← scaleC hc.ch_pos z.1 hn]
  simp only [Tuning.etaHatIV, Tuning.g2Hat, Tuning.piHat, Tuning.piHatFull, f, Tuning.avg, mulVec_smul,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, U, A, T, w, y, u, r, path, tuningAt, _root_.mul_inv_rev]
  ring
