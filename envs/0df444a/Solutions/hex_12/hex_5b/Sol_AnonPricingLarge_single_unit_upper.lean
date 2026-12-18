-- Prove2me | solution 1 for AnonPricingLarge.single_unit_upper
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:47:55.962563+00:00
-- url     : https://prove2.me/submissions/b82c6b39-e1c8-463e-9d84-1306fbedff85

import Theorems.hex_72.hex_1c.Thm_AnonPricingLarge_single_unit_series
import Definitions.hex_ea.hex_47.Def_AnonPricingLarge_V1
import Theorems.hex_22.hex_61.Thm_AnonPricingLarge_weighted_payment
import Theorems.hex_92.hex_8d.Thm_AnonPricingLarge_top_weight
import Theorems.hex_49.hex_db.Thm_AnonPricingLarge_net_revenue_bound
import Theorems.hex_f3.hex_14.Thm_AnonPricingLarge_mean_demand
import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_4e.hex_fb.Def_AnonPricingLarge_earStar
import Definitions.hex_58.hex_a0.Def_AnonPricingLarge_betaStar

open AnonPricingLarge MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section

open scoped ENNReal
open QuerySampleRev QuerySampleRev.Supplement
private def mass (x : ℝ) (t : ℕ) := Real.exp (-x) * x ^ t / t.factorial

private lemma mass_step (x : ℝ) (t : ℕ) :
    (t + 1 : ℝ) * mass x (t+1) = x * mass x t := by
  simp [mass, Nat.factorial_succ, pow_succ]
  field_simp

private lemma mass_deriv_zero (x : ℝ) : HasDerivAt (fun z => mass z 0) (-mass x 0) x := by
  simpa [mass] using ((hasDerivAt_id x).neg.exp)

private lemma deriv_succ (x : ℝ) (t : ℕ) :
    HasDerivAt (fun z => mass z (t+1)) (mass x t - mass x (t+1)) x := by
  have hd := (((hasDerivAt_id x).neg.exp).mul (hasDerivAt_pow (t+1) x)).div_const ((t+1).factorial : ℝ)
  convert hd using 1 <;> first | rfl | (simp [mass, Nat.factorial_succ, pow_succ] <;> field_simp <;> ring)

private lemma dsum (x a : ℝ) (j : ℕ) :
    HasDerivAt (fun z => ∑ t ∈ Finset.range (j+1), (a-t) * mass z t)
      (-(∑ t ∈ Finset.range j, mass x t) - (a-j) * mass x j) x := by
  induction j with
  | zero => simpa using (mass_deriv_zero x).const_mul a
  | succ j ih =>
    simp only [Finset.sum_range_succ (n := j+1)]
    convert ih.add ((deriv_succ x j).const_mul (a-((j+1:ℕ):ℝ))) using 1 <;> first | rfl | (simp [Finset.sum_range_succ, Nat.cast_succ] <;> ring)

private lemma repr_mean (k : ℕ) (x : ℝ) : poissonMinMean k x =
    k - ∑ t ∈ Finset.range k, ((k:ℝ)-t) * mass x t := by
  simp [poissonMinMean, mass, mul_div_assoc, mul_assoc]

private lemma strict_mean (k : ℕ) (hk : 1 ≤ k) :
    StrictMonoOn (poissonMinMean k) (Set.Ioi 0) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd (x : ℝ) : HasDerivAt (poissonMinMean (j+1))
      ((∑ t ∈ Finset.range j, mass x t) + mass x j) x := by
    simp_rw [funext (repr_mean (j+1))]
    convert (dsum x ((j+1:ℕ):ℝ) j).const_sub ((j+1:ℕ):ℝ) using 1 <;> first | rfl | (simp [Nat.cast_succ] <;> ring)
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) (fun x _ => (hd x).continuousAt.continuousWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  rw [(hd x).deriv]
  unfold mass
  positivity


private lemma mean_deriv (k : ℕ) (hk : 1 ≤ k) (x : ℝ) : HasDerivAt (poissonMinMean k)
    (∑ t ∈ Finset.range k, mass x t) x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp_rw [funext (repr_mean (j+1))]
  convert (dsum x ((j+1:ℕ):ℝ) j).const_sub ((j+1:ℕ):ℝ) using 1 <;> first | rfl | (simp [Nat.cast_succ,Finset.sum_range_succ] <;> ring)

private lemma mean_zero (k : ℕ) (hk : 1 ≤ k) : poissonMinMean k 0 = 0 := by
  rw [repr_mean]
  have he : ∑ t ∈ Finset.range k, ((k:ℝ)-t)*mass 0 t = ((k:ℝ)-((0:ℕ):ℝ))*mass 0 0 := by
    apply Finset.sum_eq_single (f:=fun t : ℕ => ((k:ℝ)-t)*mass 0 t) 0
    · intro t ht h; simp [mass,zero_pow h]
    · simp [show 0 < k by omega]
  rw [he]; simp [mass]

private lemma mean_lim (k : ℕ) : Tendsto (poissonMinMean k) atTop (𝓝 (k:ℝ)) := by
  simp_rw [funext (repr_mean k)]
  have h (t : ℕ) : Tendsto (fun x : ℝ => ((k:ℝ)-t)*mass x t) atTop (𝓝 0) := by
    simpa [mass,mul_comm, mul_left_comm] using (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero t).div_const (t.factorial:ℝ)).const_mul ((k:ℝ)-t))
  simpa using (tendsto_const_nhds (x:=(k:ℝ))).sub (tendsto_finsetSum _ (fun t _ => h t))

private lemma mean_pos_lt (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    0 < poissonMinMean k s ∧ poissonMinMean k s < k := by
  have hc : StrictMonoOn (poissonMinMean k) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (fun x _ => (mean_deriv k hk x).continuousAt.continuousWithinAt)
    intro x hx
    rw [(mean_deriv k hk x).deriv]
    have hx' : 0 ≤ x := interior_subset hx
    apply Finset.sum_pos' (fun i _ => by unfold mass; positivity)
    exact ⟨0,Finset.mem_range.mpr (by omega),by simp [mass, Real.exp_pos]⟩
  refine ⟨by simpa [mean_zero k hk] using hc (show (0:ℝ) ∈ Ici 0 by simp) hs.le hs,?_⟩
  apply lt_of_lt_of_le (hc hs.le (show s+1 ∈ Ici 0 by simp; linarith) (lt_add_one s))
  apply ge_of_tendsto (mean_lim k)
  filter_upwards [eventually_ge_atTop (s+1)] with x hx
  exact hc.monotoneOn (by change 0 ≤ s+1; linarith) (by change 0 ≤ x; linarith) hx

private lemma lam_value (k : ℕ) (hk : 1 ≤ k) {x s : ℝ} (hs : 0 < s)
    (he : poissonMinMean k s = 1/x) : lamStar k x = s := by
  have hh : {z : ℝ | 0 < z ∧ poissonMinMean k z = 1/x} = {s} := by
    ext z
    exact ⟨fun hz => (strict_mean k hk).injOn hz.1 hs (hz.2.trans he.symm), fun hz => by
      obtain rfl : z = s := hz; exact ⟨hs,he⟩⟩
  rw [lamStar,hh,csInf_singleton]

private lemma lam_spec (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 1/(k:ℝ) < x) :
    0 < lamStar k x ∧ poissonMinMean k (lamStar k x) = 1/x := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hx' : 0 < x := lt_trans (by positivity) hx
  have hki : 1/x < k := by rwa [div_lt_iff₀ hx',mul_comm,← div_lt_iff₀ hk']
  obtain ⟨b,hb,hpos⟩ := ((mean_lim k).eventually_const_lt hki |>.and (eventually_gt_atTop 0)).exists
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo hpos.le (fun z _ => (mean_deriv k hk z).continuousAt.continuousWithinAt)
    (show 1/x ∈ Ioo (poissonMinMean k 0) (poissonMinMean k b) from ⟨by rw [mean_zero k hk]; positivity,hb⟩)
  rw [lam_value k hk hs.1 he]
  exact ⟨hs.1,he⟩

private lemma lam_anti (k : ℕ) (hk : 1 ≤ k) : AntitoneOn (lamStar k) (Ioi (1/(k:ℝ))) := by
  intro x hx y hy h
  obtain ⟨hx₀,hx₁⟩ := lam_spec k hk hx
  obtain ⟨hy₀,hy₁⟩ := lam_spec k hk hy
  apply (strict_mean k hk).le_iff_le hy₀ hx₀ |>.mp
  rw [hy₁,hx₁]
  exact one_div_le_one_div_of_le (lt_of_le_of_lt (by positivity) hx) h

private lemma lam_cont (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 1/(k:ℝ) < x) : ContinuousAt (lamStar k) x := by
  apply continuousAt_of_monotoneOn_of_image_mem_nhds (β:=ℝᵒᵈ) (lam_anti k hk) (Ioi_mem_nhds hx)
  have h := (lam_spec k hk hx).1
  apply Filter.mem_of_superset (Ioi_mem_nhds h)
  intro s hs
  obtain ⟨hpos,hlt⟩ := mean_pos_lt k hk hs
  exact ⟨1/poissonMinMean k s,one_div_lt_one_div_of_lt hpos hlt,lam_value k hk hs (by simp)⟩

private lemma partial_deriv (j : ℕ) (x : ℝ) : HasDerivAt
    (fun z => ∑ t ∈ Finset.range (j+1), mass z t) (-mass x j) x := by
  induction j with
  | zero => simpa using mass_deriv_zero x
  | succ j ih =>
    simp only [Finset.sum_range_succ (n:=j+1)]
    convert ih.add (deriv_succ x j) using 1 <;> first | rfl | ring

private lemma mean_concave (k : ℕ) (hk : 1 ≤ k) : ConcaveOn ℝ (Ici 0) (poissonMinMean k) := by
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
    (fun z _ => (mean_deriv k hk z).continuousAt.continuousWithinAt)
    (fun z _ => (mean_deriv k hk z).differentiableAt.differentiableWithinAt)
  simp_rw [funext (fun z => (mean_deriv k hk z).deriv)]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [interior_Ici]
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun z _ => (partial_deriv j z).continuousAt.continuousWithinAt)
    (fun z _ => (partial_deriv j z).differentiableAt.differentiableWithinAt)
  intro z hz
  rw [(partial_deriv j z).deriv]
  have hz' : 0 < z := interior_subset hz
  apply neg_nonpos.mpr; unfold mass; positivity

private lemma R_anti (k : ℕ) (hk : 1 ≤ k) : AntitoneOn (RStar k) (Ioi (1/(k:ℝ))) := by
  intro x hx y hy hxy
  obtain ⟨hx₀,hx₁⟩ := lam_spec k hk hx
  obtain ⟨hy₀,hy₁⟩ := lam_spec k hk hy
  have h := (mean_concave k hk).antitoneOn_slope_gt (show (0:ℝ) ∈ Ici 0 by simp)
    (show lamStar k y ∈ {s ∈ Ici 0 | 0 < s} from ⟨hy₀.le,hy₀⟩) ⟨hx₀.le,hx₀⟩ (lam_anti k hk hx hy hxy)
  simp only [slope_def_field,mean_zero k hk,sub_zero,hx₁,hy₁] at h
  have hp : 0 < x := lt_of_le_of_lt (by positivity) hx
  have hp' : 0 < y := hp.trans_le hxy
  rw [div_div,div_div,one_div_le_one_div (by positivity) (by positivity)] at h
  exact h

private lemma beta_props (k : ℕ) (hk : 1 ≤ k) :
    1/(k:ℝ) < betaStar k ∧ lamStar k (betaStar k) = k := by
  have hk₀ : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  obtain ⟨hpos,hlt⟩ := mean_pos_lt k hk hk₀
  have he := lam_value k hk hk₀ (x:=1/poissonMinMean k k) (by simp)
  have hh : {x : ℝ | 1 / (k:ℝ) < x ∧ DStar k x = Real.exp (-(k:ℝ))} = {1/poissonMinMean k k} := by
    ext x; constructor
    · rintro ⟨hx,hd⟩
      have h := (lam_spec k hk hx).2
      rw [show lamStar k x = k from neg_injective (Real.exp_injective hd)] at h
      simp [h]
    · rintro (rfl : x = _)
      exact ⟨one_div_lt_one_div_of_lt hpos hlt,by rw [DStar,he]⟩
  rw [betaStar,hh,csInf_singleton]
  exact ⟨one_div_lt_one_div_of_lt hpos hlt,he⟩

private lemma kernel_int {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IntegrableOn (fun z : ℝ => c/z^2) (Ioi a) ∧ (∫ z : ℝ in Ioi a, c/z^2) = c/a := by
  have h1 := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha
  have h2 := integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha
  have hfun : (fun z : ℝ => c / z^2) = (fun z : ℝ => c * z ^ (-2:ℝ)) := by
    funext z; rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num,Real.rpow_intCast]; simp [div_eq_mul_inv]
  rw [hfun,integral_const_mul,h2]
  refine ⟨h1.const_mul c,?_⟩
  norm_num [div_eq_mul_inv,Real.rpow_neg_one]

private lemma tail_bound {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha : 1/(k:ℝ) < a) :
    IntegrableOn (fun z : ℝ => lamStar k z / z) (Ioi a) ∧
    (∫ z in Ioi a, lamStar k z / z) ≤ RStar k a / a := by
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hbound (z : ℝ) (hz : a < z) : lamStar k z / z ≤ RStar k a / z^2 := by
    have hz₀ := ha₀.trans hz
    apply (div_le_div_iff₀ hz₀ (sq_pos_of_pos hz₀)).2
    have h := mul_le_mul_of_nonneg_right (R_anti k hk ha (ha.trans hz) hz.le) hz₀.le
    unfold RStar at h ⊢; linarith only [h]
  have hnorm : ∀ᵐ z ∂volume.restrict (Ioi a), ‖lamStar k z / z‖ ≤ RStar k a / z^2 := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (lam_spec k hk (ha.trans hz)).1.le (ha₀.trans hz).le)]
    exact hbound z hz
  have hfun : ContinuousOn (fun z : ℝ => lamStar k z / z) (Ioi a) := fun z hz =>
    ((lam_cont k hk (ha.trans hz)).div continuousAt_id (ha₀.trans hz).ne').continuousWithinAt
  have hi := (kernel_int ha₀ (RStar k a)).1.mono' (hfun.aestronglyMeasurable measurableSet_Ioi) hnorm
  refine ⟨hi,?_⟩
  rw [← (kernel_int ha₀ (RStar k a)).2]
  apply setIntegral_mono_on hi (kernel_int ha₀ _).1 measurableSet_Ioi hbound

private lemma budget (k : ℕ) (hk : 1 ≤ k) {a b : ℝ} (ha : 1/(k:ℝ) < a) (hab : a ≤ b) :
    RStar k a ≤ b * QStar k a + RStar k b := by
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hb₀ := ha₀.trans_le hab
  have hb := ha.trans_le hab
  have hi := (tail_bound hk ha).1
  have hc := (kernel_int ha₀ (RStar k a)).1
  have hle : (∫ z in a..b, lamStar k z/z) ≤ ∫ z in a..b, RStar k a/z^2 := by
    rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab]
    apply setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) (hc.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    intro z hz
    have hz₀ := ha₀.trans hz.1
    apply (div_le_div_iff₀ hz₀ (sq_pos_of_pos hz₀)).2
    have h := mul_le_mul_of_nonneg_right (R_anti k hk ha (ha.trans hz.1) hz.1.le) hz₀.le
    unfold RStar at h ⊢; linarith only [h]
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hab, ← intervalIntegral.integral_Ioi_sub_Ioi hc hab,
    (kernel_int ha₀ _).2,(kernel_int hb₀ _).2] at hle
  have ht := (tail_bound hk hb).2
  have he : RStar k a / a = lamStar k a := by rw [RStar]; field_simp
  rw [he] at hle
  unfold QStar
  have h : RStar k a / b ≤ lamStar k a - (∫ z in Ioi a, lamStar k z / z) + RStar k b / b := by linarith
  have hh := (div_le_iff₀ hb₀).mp h
  field_simp at hh ⊢
  linarith

private lemma resample {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (i : Fin n) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1)
      ((F i : Measure ℝ).prod (profileLaw F)) (profileLaw F) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  have hm : Measurable (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1) :=
    measurable_update'.comp measurable_swap
  refine ⟨hm,(Measure.pi_eq (fun S hS => ?_)).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.pi (Set.to_countable _) (fun j _ => hS j))]
  have he : (fun z : ℝ × (Fin n → ℝ) => Function.update z.2 i z.1) ⁻¹' pi univ S =
      (S i) ×ˢ (pi univ (Function.update S i univ)) := by
    ext z
    simp only [mem_preimage,mem_univ_pi,mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i,?_⟩
      intro j
      by_cases hj : j = i
      · subst j; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨ht,h⟩ j
      by_cases hj : j = i
      · subst j; simpa using ht
      · simpa [Function.update_of_ne hj] using h j
  rw [he,Measure.prod_prod,profileLaw,Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Function.update_self,measure_univ,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma resample_integral {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg : Integrable g (profileLaw F)) :
    Integrable (fun t => ∫ v, g (Function.update v i t) ∂profileLaw F) (F i : Measure ℝ) ∧
    (∫ t, ∫ v, g (Function.update v i t) ∂profileLaw F ∂(F i : Measure ℝ)) =
      ∫ v, g v ∂profileLaw F := by
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  have hm := resample F i
  have hi := hm.integrable_comp_of_integrable hg
  refine ⟨hi.integral_prod_left,?_⟩
  refine (integral_prod _ hi).symm.trans ?_
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable (hm.map_eq.symm ▸ hg.aestronglyMeasurable)).symm

private lemma interim_cost {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (M : Mechanism n)
    (hf : IsFeasibleBIC k F M) (i : Fin n) (a B : ℝ) (ha₀ : 0 ≤ a) (hB : 0 ≤ B)
    (hv : IsValueLaw (F i : Measure ℝ)) (hb : ∀ t, 0 ≤ t → (t-a)*(F i : Measure ℝ).real (Ici t) ≤ B) :
    (∫ v, M.pay v i ∂profileLaw F) ≤ a*(∫ v, M.alloc v i ∂profileLaw F)+B := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  obtain ⟨hmA,hmP,ha,hfeas,hip,hip',hic,hir⟩ := hf
  let X (t : ℝ) := ∫ v, M.alloc (Function.update v i t) i ∂profileLaw F
  let P (t : ℝ) := ∫ v, M.pay (Function.update v i t) i ∂profileLaw F
  have hMeas := (measurable_pi_apply i).comp hmA
  have hai : Integrable (fun v => M.alloc v i) (profileLaw F) := Integrable.of_bound hMeas.aestronglyMeasurable 1
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (ha _ _).1]; exact (ha _ _).2)
  have hxi (t : ℝ) : Integrable (fun v => M.alloc (Function.update v i t) i) (profileLaw F) :=
    Integrable.of_bound (hMeas.comp measurable_update_left).aestronglyMeasurable 1
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (ha _ _).1]; exact (ha _ _).2)
  have hX (t : ℝ) : 0 ≤ X t ∧ X t ≤ 1 := by
    refine ⟨integral_nonneg (fun _ => (ha _ _).1),?_⟩
    simpa using integral_mono (hxi t) (integrable_const (μ:=profileLaw F) (1:ℝ)) (fun v => (ha _ _).2)
  have hu (t v : ℝ) : interimUtility F M i t v = t*X v - P v := by
    rw [interimUtility,integral_sub ((hxi v).const_mul _) (hip i v),integral_const_mul]
  have hIC (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) : t*X v-P v ≤ t*X t-P t := by
    simpa only [hu] using hic i t v ht hv
  have hIR : P 0 ≤ 0 := by simpa [hu] using hir i 0 le_rfl
  obtain ⟨hipr,heqr⟩ := resample_integral F i _ (hip' i)
  obtain ⟨hixa,heqa⟩ := resample_integral F i _ hai
  have hp := net_revenue_bound (F i : Measure ℝ) hv X P a B ha₀ hB hixa hipr (fun t _ => hX t) hIC hIR hb
  have hpos : Integrable (fun t => max 0 (P t-a*X t)) (F i : Measure ℝ) :=
    (integrable_zero _ _ _).sup (hipr.sub (hixa.const_mul a))
  have h := integral_mono (hipr.sub (hixa.const_mul a)) hpos (fun _ => le_max_right _ _)
  change (∫ t, P t-a*X t ∂(F i : Measure ℝ)) ≤ _ at h
  rw [integral_sub hipr (hixa.const_mul a),integral_const_mul] at h
  rw [← heqr,← heqa]
  linarith only [h,hp]

private lemma market_dual {n : ℕ} (k : ℕ) (F : Fin n → ProbabilityMeasure ℝ) (hv : ∀ i, IsValueLaw (F i : Measure ℝ))
    (a : ℝ) (ha : 0 ≤ a) (B : Fin n → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hb : ∀ i t, 0 ≤ t → (t-a)*(F i : Measure ℝ).real (Ici t) ≤ B i) :
    OPT k F ≤ ENNReal.ofReal (a*k+∑ i, B i) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  apply iSup_le; intro M; apply iSup_le; intro hf
  apply ENNReal.ofReal_le_ofReal
  let A (i : Fin n) := ∫ v, M.alloc v i ∂profileLaw F
  let P (i : Fin n) := ∫ v, M.pay v i ∂profileLaw F
  have hint i : Integrable (fun v => M.alloc v i) (profileLaw F) :=
    Integrable.of_bound ((measurable_pi_apply i).comp hf.1).aestronglyMeasurable 1
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hf.2.2.1 _ _).1]; exact (hf.2.2.1 _ _).2)
  have hpos i : 0 ≤ A i := integral_nonneg (fun v => (hf.2.2.1 _ _).1)
  have hcap : ∑ i, A i ≤ k := by
    dsimp [A]
    rw [← integral_finsetSum _ (fun i _ => hint i)]
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_finsetSum _ (fun i _ => hint i)) (integrable_const (μ:=profileLaw F) (k:ℝ)) hf.2.2.2.1
  rw [integral_finsetSum _ (fun i _ => hf.2.2.2.2.2.1 i)]
  apply (Finset.sum_le_sum (fun i _ => interim_cost k F M hf i a (B i) ha (hB i) (hv i) (hb i))).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hcap ha) _
private lemma individual_bound {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (k : ℕ) (hk : 1 ≤ k) (i : Fin n) :
    rStar (F i : Measure ℝ) ≤ AP k F := by
  apply iSup_le; intro p; apply iSup_le; intro hp
  apply le_trans _ (le_iSup_of_le p (le_iSup_of_le hp le_rfl) : apRevenue k F p ≤ AP k F)
  unfold revenue saleProb apRevenue
  let B := (Function.eval i : (Fin n → ℝ) → ℝ) ⁻¹' Ici p
  have hm : MeasurableSet B := measurableSet_Ici.preimage (measurable_pi_apply i)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = (profileLaw F) B := (measurePreserving_eval (fun j => (F j : Measure ℝ)) i).measure_preimage measurableSet_Ici.nullMeasurableSet |>.symm
    _ = ∫⁻ v, B.indicator (fun _ => (1:ℝ≥0∞)) v ∂profileLaw F := by rw [lintegral_indicator hm]; simp
    _ ≤ _ := by
      apply lintegral_mono; intro v
      by_cases h : v ∈ B
      · rw [Set.indicator_of_mem h]
        change (1:ℝ≥0∞) ≤ ↑(min k (Finset.univ.filter (fun j => p ≤ v j)).card)
        exact_mod_cast (le_min hk (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩))
      · rw [Set.indicator_of_notMem h]; exact zero_le


private def qt (μ : Measure ℝ) (t : ℝ) := μ.real (Ici t)

private lemma qt_anti (μ : Measure ℝ) [IsProbabilityMeasure μ] : Antitone (qt μ) := by
  intro x y h; exact measureReal_mono (Ici_subset_Ici.mpr h)

private lemma qr_comparison (μ : Measure ℝ) [IsProbabilityMeasure μ] (hq : IsQuasiRegular μ)
    {p t δ : ℝ} (hp : 0 < p) (hpt : p ≤ t) (hd : qt μ p ≤ δ) :
    t*qt μ t*(1-δ) ≤ p*qt μ p := by
  have ht := hp.trans_le hpt
  have hq₀ (z : ℝ) : 0 ≤ qt μ z := measureReal_nonneg
  have hqp := qt_anti μ hpt
  by_cases hz : qt μ t = 0
  · rw [hz,mul_zero,zero_mul]; exact mul_nonneg hp.le (hq₀ p)
  have htq := lt_of_le_of_ne (hq₀ t) (Ne.symm hz)
  have hpq := htq.trans_le hqp
  have hE := hq (show p ∈ Ioi 0 from hp) (show t ∈ Ioi 0 from ht) hpt
  have hn (z : ℝ) (hx : 0 < qt μ z) : saleProb μ z ≠ 0 := fun e => by
    change 0 < (saleProb μ z).toReal at hx; simp [e] at hx
  simp only [qregRatio,if_neg (hn p hpq),if_neg (hn t htq),EReal.coe_le_coe_iff] at hE
  change ((qt μ p)⁻¹-1)/p ≤ ((qt μ t)⁻¹-1)/t at hE
  field_simp [hp,ht,hpq,htq] at hE
  nlinarith only [hE,mul_nonneg (mul_nonneg ht.le htq.le) (sub_nonneg.mpr hd),
    mul_nonneg (mul_nonneg hp.le hpq.le) htq.le]

private lemma normalized_demand {n k : ℕ} (hk : 1 ≤ k) (F : Fin n → ProbabilityMeasure ℝ)
    {A : ℝ} (hA : 0 < A) (he : AP k F = ENNReal.ofReal A) {x : ℝ} (hx : 1/(k:ℝ) < x) :
    ∑ i, qt (F i : Measure ℝ) (A*x) ≤ lamStar k x := by
  have hx₀ : 0 < x := lt_of_le_of_lt (by positivity) hx
  have h := mean_demand k (A*x) (mul_pos hA hx₀).le F
  rw [he,ENNReal.ofReal_le_ofReal_iff hA.le] at h
  obtain ⟨hl,heq⟩ := lam_spec k hk hx
  by_contra! hn
  have hh := strict_mean k hk hl (hl.trans hn) hn
  rw [heq] at hh
  have hprod := (div_lt_iff₀ hx₀).mp hh
  change A*x*poissonMinMean k (∑ i, qt (F i : Measure ℝ) (A*x)) ≤ A at h
  nlinarith only [h,mul_lt_mul_of_pos_left hprod hA]

private lemma revenue_real {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ} (hp : 0 ≤ p) :
    ENNReal.ofReal (p*qt μ p) ≤ rStar μ := by
  apply le_trans _ (le_iSup_of_le p (le_iSup_of_le hp le_rfl) : revenue μ p ≤ rStar μ)
  rw [ENNReal.ofReal_mul hp,revenue]
  exact mul_le_mul_of_nonneg_left (by simp [qt,Measure.real,saleProb]) (by positivity)

private def coarse (k : ℕ) := 2*(k:ℝ)+4*lamStar k 2

private lemma two_domain {k : ℕ} (hk : 1 ≤ k) : 1/(k:ℝ) < 2 := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [div_lt_iff₀ (by linarith)]; linarith

private lemma coarse_bound {n k : ℕ} (hk : 1 ≤ k) (F : Fin n → ProbabilityMeasure ℝ)
    (hv : ∀ i, IsValueLaw (F i : Measure ℝ)) (hq : ∀ i, IsQuasiRegular (F i : Measure ℝ))
    {A : ℝ} (hA : 0 < A) (he : AP k F = ENNReal.ofReal A) : OPT k F ≤ ENNReal.ofReal (A*coarse k) := by
  let B i := 4*A*qt (F i : Measure ℝ) (A*2)
  have hB i : 0 ≤ B i := mul_nonneg (by positivity) measureReal_nonneg
  have hcap := market_dual k F hv (A*2) (by positivity) B hB
  apply le_trans (hcap ?_) (ENNReal.ofReal_le_ofReal ?_)
  · intro i t ht
    by_cases hl : A*2 ≤ t
    · have hh := (revenue_real (μ:=(F i : Measure ℝ)) (show 0 ≤ A*2 by positivity)).trans (individual_bound F k hk i)
      rw [he,ENNReal.ofReal_le_ofReal_iff hA.le] at hh
      have hd : qt (F i : Measure ℝ) (A*2) ≤ 1/2 := by nlinarith only [hh,hA]
      have hc := qr_comparison _ (hq i) (show 0 < A*2 by positivity) hl hd
      change (t-A*2)*qt (F i : Measure ℝ) t ≤ 4*A*qt (F i : Measure ℝ) (A*2)
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_self t (by positivity : 0 ≤ A*2)) (show 0 ≤ qt (F i : Measure ℝ) t from measureReal_nonneg))
      linarith only [hc]
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg).trans (hB i)
  · dsimp [B,coarse]; rw [← Finset.mul_sum]
    nlinarith only [mul_le_mul_of_nonneg_left (normalized_demand hk F hA he (two_domain hk)) (show 0 ≤ 4*A by positivity)]

private abbrev R := RStar 1
private abbrev Q := QStar 1
private def H (x : ℝ) := 1-Real.exp (-x)
private def K (x : ℝ) := x * ∫ z in Ioi x, lamStar 1 z/z

private lemma R_range {x : ℝ} (hx : 1 < x) : 1 ≤ R x ∧ R x ≤ 1+1/(x-1) := by
  have hx₀ : 0 < x := by linarith
  have hp : 0 < 1-1/x := by rw [sub_pos,div_lt_one hx₀]; exact hx
  unfold R; rw [(single_unit_series x hx).2.1]
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.one_sub_inv_le_log_of_pos hp
  constructor
  · have h := mul_le_mul_of_nonneg_left h₁ hx₀.le
    have he : x*(1-1/x-1) = -1 := by field_simp; ring
    rw [he] at h; linarith
  · have h := mul_le_mul_of_nonneg_left h₂ hx₀.le
    have he : x*(1-(1-1/x)⁻¹) = -(1+1/(x-1)) := by field_simp [hx₀.ne',(sub_pos.mpr hx).ne']; ring
    rw [he] at h; linarith

private lemma R_strict {x y : ℝ} (hx : 1 < x) (hy : x < y) : R y < R x := by
  have hx₀ : 0 < x := by linarith
  have hy₀ := hx₀.trans hy
  have h₁ := (single_unit_series y (hx.trans hy)).2.2.1
  have h₂ := (single_unit_series x hx).2.2.1
  unfold R; rw [← h₁.tsum_eq,← h₂.tsum_eq]
  apply h₁.summable.tsum_lt_tsum (i:=1) _ _ h₂.summable
  · intro i; simp only [zpow_neg,zpow_natCast]; gcongr
  · norm_num; gcongr

private lemma density_eq (z : ℝ) (hz : 0 < z) : lamStar 1 z/z = R z/z^2 := by
  unfold R RStar; field_simp

private lemma K_range {x : ℝ} (hx : 1 < x) : 1 ≤ K x ∧ K x ≤ R x := by
  have hx₀ : 0 < x := by linarith
  have hh : 1/((1:ℕ):ℝ) < x := by simpa
  have hi := (tail_bound (k:=1) (by norm_num) hh).1
  constructor
  · have h := setIntegral_mono_on (kernel_int hx₀ 1).1 hi measurableSet_Ioi (fun z (hz : x < z) => by
      rw [density_eq z (hx₀.trans hz)]
      exact div_le_div_of_nonneg_right (R_range (hx.trans hz)).1 (sq_nonneg _))
    rw [(kernel_int hx₀ 1).2] at h
    calc
      1 = x*(1/x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h hx₀.le
  · have h := (tail_bound (k:=1) (by norm_num) hh).2
    simpa [K,mul_comm] using (le_div_iff₀ hx₀).mp h

private lemma Q_eq {x : ℝ} (hx : 1 < x) : Q x = (R x-K x)/x := by
  unfold Q QStar R RStar K; field_simp [show x ≠ 0 by linarith]

private lemma Q_range {x : ℝ} (hx : 1 < x) : 0 ≤ Q x ∧ Q x ≤ 1/((x-1)*x) := by
  obtain ⟨hK,hr⟩ := K_range hx
  rw [Q_eq hx]; have hx₀ : 0 < x := by linarith
  exact ⟨div_nonneg (sub_nonneg.mpr hr) hx₀.le,by rw [← div_div]; gcongr; linarith [(R_range hx).2]⟩

private lemma Q_step {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    Q x-Q y ≤ (R x-R y)/x ∧ (y-x)*Q y ≤ K x-K y ∧ K x-K y ≤ (y-x)*Q x := by
  have hx₀ : 0 < x := by linarith
  have hy₀ := hx₀.trans_le hxy
  have h' : 1/((1:ℕ):ℝ) < x := by simpa
  have hi := (tail_bound (k:=1) (by norm_num) h').1
  have hmono := R_anti 1 (by norm_num)
  have bound :
      (∫ z in x..y, R y/z^2) ≤ (∫ z in x..y, lamStar 1 z/z) ∧
      (∫ z in x..y, lamStar 1 z/z) ≤ (∫ z in x..y, R x/z^2) := by
    simp only [intervalIntegral.integral_of_le hxy]
    constructor
    · apply setIntegral_mono_on ((kernel_int hx₀ _).1.mono_set Ioc_subset_Ioi_self) (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      intro z hz; rw [density_eq _ (hx₀.trans hz.1)]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact hmono (h'.trans hz.1) (h'.trans_le hxy) hz.2
    · apply setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self) ((kernel_int hx₀ _).1.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      intro z hz; rw [density_eq _ (hx₀.trans hz.1)]; apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact hmono h' (h'.trans hz.1) hz.1.le
  obtain ⟨hl,hu⟩ := bound
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (kernel_int hx₀ _).1 hxy,(kernel_int hx₀ _).2,(kernel_int hy₀ _).2,
      ← intervalIntegral.integral_Ioi_sub_Ioi hi hxy] at hl
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (kernel_int hx₀ _).1 hxy,(kernel_int hx₀ _).2,(kernel_int hy₀ _).2,
      ← intervalIntegral.integral_Ioi_sub_Ioi hi hxy] at hu
  have hxq := Q_eq hx
  have hyq := Q_eq (hx.trans_le hxy)
  unfold K at *
  rw [eq_div_iff hx₀.ne'] at hxq; rw [eq_div_iff hy₀.ne'] at hyq
  field_simp [hx₀.ne',hy₀.ne'] at hl hu
  refine ⟨(le_div_iff₀ hx₀).mpr ?_,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ hy₀).mp
    nlinarith only [hl,congrArg (fun a : ℝ => a*y) hxq,congrArg (fun a : ℝ => a*x) hyq] 
  · apply (mul_le_mul_iff_left₀ hy₀).mp
    nlinarith only [hl,congrArg (fun a : ℝ => (y-x)*a) hyq]
  · apply (mul_le_mul_iff_left₀ hx₀).mp
    nlinarith only [hu,congrArg (fun a : ℝ => (y-x)*a) hxq]

private lemma Q_anti : AntitoneOn Q (Ioi 1) := by
  intro x hx y hy hxy
  obtain rfl | h := hxy.eq_or_lt
  · rfl
  have hh := (Q_step hx h.le).2
  exact (mul_le_mul_iff_right₀ (sub_pos.mpr h)).mp (hh.1.trans hh.2)

private lemma H_mono : Monotone H := fun _ _ h => sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) _
private lemma H_range {t : ℝ} (ht : 0 ≤ t) : 0 ≤ H t ∧ H t ≤ 1 := by
  refine ⟨sub_nonneg.mpr ?_,sub_le_self _ (Real.exp_pos _).le⟩
  simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
private lemma H_diff {u v : ℝ} (hv : 0 ≤ v) (huv : v ≤ u) : H u-H v ≤ u-v := by
  have h := Real.add_one_le_exp (v-u)
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)
  have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (-v)).le
  rw [← Real.exp_add] at h'; rw [show -v+(v-u) = -u by ring] at h'
  unfold H; nlinarith only [h',mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr huv)]

private lemma H_le {t : ℝ} (ht : 0 ≤ t) : H t ≤ t := by simpa [H] using H_diff (v:=0) le_rfl ht

private lemma Qint : IntegrableOn (fun z => H (Q z)) (Ioi 1) := by
  have hm : AntitoneOn (fun z => H (Q z)) (Ioi 1) := fun x hx y hy h => H_mono (Q_anti hx hy h)
  have meas : AEStronglyMeasurable (fun z => H (Q z)) (volume.restrict (Ioi 1)) := by
    apply AEMeasurable.aestronglyMeasurable
    apply (aemeasurable_restrict_iff_comap_subtype measurableSet_Ioi).mpr
    exact (show Antitone (fun z : Ioi (1:ℝ) => H (Q z)) from fun i j h => hm i.2 j.2 h).measurable.aemeasurable
  have hi : IntervalIntegrable (fun z => H (Q z)) volume 1 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    haveI : IsFiniteMeasure (volume.restrict (Ioc (1:ℝ) 2)) := by infer_instance
    apply Integrable.of_bound (meas.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) 1
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (H_range (Q_range hz.1).1).1]
    exact (H_range (Q_range hz.1).1).2
  have hb : IntegrableOn (fun z => H (Q z)) (Ioi 2) := by
    apply (kernel_int (by norm_num : (0:ℝ)<2) 2).1.mono' (meas.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi (by norm_num : (1:ℝ)≤2)) le_rfl)) 
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with z hz
    have hh := Q_range (lt_trans (by norm_num : (1:ℝ)<2) hz)
    rw [Real.norm_eq_abs,abs_of_nonneg (H_range hh.1).1]
    apply (H_le hh.1).trans (hh.2.trans ?_)
    rw [div_le_div_iff₀ (by nlinarith [show 2 < z from hz]) (sq_pos_of_pos (by linarith [show 2 < z from hz]))]
    nlinarith [mul_nonneg (show 0 ≤ z-2 by linarith [show 2 < z from hz]) (show 0 ≤ z by linarith [show 2 < z from hz])]
  rw [← Ioc_union_Ioi_eq_Ioi (show (1:ℝ)≤2 by norm_num)]
  exact hi.1.union hb

open scoped NNReal

private def call (μ : Measure ℝ) (A x : ℝ) := sSup (Set.range (fun t : ℝ≥0 => ((t:ℝ)-x)*qt μ (A*t)))

private lemma call_le {μ : Measure ℝ} {A x B : ℝ} (h : ∀ t : ℝ, 0 ≤ t → (t-x)*qt μ (A*t) ≤ B) :
    call μ A x ≤ B := csSup_le (range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact h t t.coe_nonneg)

private lemma call_dom {μ : Measure ℝ} {A x : ℝ} (hx : 0 ≤ x) (hm : ∀ t : ℝ, 0 ≤ t → t*qt μ (A*t) ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    (t-x)*qt μ (A*t) ≤ call μ A x := by
  apply le_csSup (s:=Set.range fun t : ℝ≥0 => ((t:ℝ)-x)*qt μ (A*t))
  · refine ⟨1,?_⟩; rintro _ ⟨u,rfl⟩; exact (mul_le_mul_of_nonneg_right (sub_le_self _ hx) measureReal_nonneg).trans (hm u u.coe_nonneg)
  · exact ⟨t.toNNReal,by simp [Real.coe_toNNReal _ ht]⟩

private lemma call_nonneg {μ : Measure ℝ} {A x : ℝ} (hx : 0 ≤ x) (hm : ∀ t : ℝ, 0 ≤ t → t*qt μ (A*t) ≤ 1) :
    0 ≤ call μ A x := by simpa using call_dom hx hm (t:=x) hx

private lemma solo_cap {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) {A : ℝ} (hA : 0 < A)
    (he : AP 1 F = ENNReal.ofReal A) (i : Fin n) (t : ℝ) (ht : 0 ≤ t) : t*qt (F i : Measure ℝ) (A*t) ≤ 1 := by
  have h := (revenue_real (μ:=(F i : Measure ℝ)) (mul_nonneg hA.le ht)).trans (individual_bound F 1 le_rfl i)
  rw [he,ENNReal.ofReal_le_ofReal_iff hA.le] at h
  exact (mul_le_mul_iff_right₀ hA).mp (by linarith only [h])

private lemma call_diffs {μ : Measure ℝ} {A a h δ : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hd : 0 ≤ δ)
    (hm : ∀ t : ℝ, 0 ≤ t → t*qt μ (A*t) ≤ 1) (hsmall : ∀ t, a ≤ t → qt μ (A*t) ≤ δ) :
    let c (j : ℕ) := call μ A (a+j*h)
    let p (j : ℕ) := (c j-c (j+1))/h
    Antitone p ∧ ∀ j, 0 ≤ p j ∧ p j ≤ δ := by
  let z (j : ℕ) := a+j*h
  have hz j : 0 ≤ z j := add_nonneg ha (mul_nonneg (Nat.cast_nonneg _) hh.le)
  have hstep j : z (j+1) = z j+h := by simp [z,add_mul]; ring
  let c (j : ℕ) := call μ A (z j)
  change Antitone (fun j => (c j-c (j+1))/h) ∧ _
  constructor
  · apply antitone_nat_of_succ_le; intro j
    apply div_le_div_of_nonneg_right _ hh.le
    have h : c (j+1) ≤ (c j+c (j+2))/2 := by
      apply call_le; intro t ht
      have h1 := call_dom (hz j) hm ht; have h2 := call_dom (hz (j+2)) hm ht
      change _ ≤ c j at h1; change _ ≤ c (j+2) at h2
      rw [hstep (j+1),hstep j] at h2; rw [hstep]; linarith only [h1,h2]
    linarith
  · intro j
    have h1 : c (j+1) ≤ c j := by
      apply call_le; intro t ht
      exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (by rw [hstep]; linarith : z j ≤ z (j+1)) t) measureReal_nonneg).trans (call_dom (hz j) hm ht)
    have h2 : c j ≤ c (j+1)+h*δ := by
      apply call_le; intro t ht
      by_cases h : z j ≤ t
      · have hs := hsmall t (show a ≤ t from (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)).trans h)
        have hh' := call_dom (hz (j+1)) hm ht; change _ ≤ c (j+1) at hh'
        rw [hstep] at hh'; linarith only [hh',mul_le_mul_of_nonneg_left hs hh.le]
      · apply (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) measureReal_nonneg).trans
        exact add_nonneg (call_nonneg (hz (j+1)) hm) (mul_nonneg hh.le hd)
    exact ⟨div_nonneg (sub_nonneg.mpr h1) hh.le,(div_le_iff₀ hh).mpr (by linarith only [h2])⟩

private lemma min_envelope {c : ℕ → ℝ} {a h t q : ℝ} (hh : 0 < h)
    (hm : Antitone (fun j => (c j-c (j+1))/h)) (ht : ∀ j : ℕ, (t-(a+j*h))*q ≤ c j) (N : ℕ) :
    t*q ≤ a*q + (∑ j ∈ Finset.range N, h*min q ((c j-c (j+1))/h)) + c N := by
  induction N with
  | zero => simpa using (show t*q ≤ a*q+c 0 by have hh := ht 0; simp at hh; linarith)
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hb : q ≤ (c N-c (N+1))/h
    · have hs (j : ℕ) (hj : j ∈ Finset.range N) : min q ((c j-c (j+1))/h) = q := min_eq_left (hb.trans (hm (Finset.mem_range.mp hj).le))
      simp [Finset.sum_congr rfl (fun j hj => congrArg (h*·) (hs j hj)),min_eq_left hb]
      have h := ht (N+1); push_cast at h; linarith
    · rw [min_eq_right (le_of_not_ge hb),mul_div_cancel₀ _ hh.ne'] <;> linarith


private lemma call_sum_bound {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ)
    (hq : ∀ i, IsQuasiRegular (F i : Measure ℝ)) {A a δ : ℝ} (hA : 0 < A)
    (he : AP 1 F = ENNReal.ofReal A) (ha' : 1 < a) (hd : δ < 1)
    (hsmall : ∀ i, qt (F i : Measure ℝ) (A*a) ≤ δ) :
    ∑ i, call (F i : Measure ℝ) A a ≤ K a/(1-δ) := by
  let k : ℕ := 1
  have hk : 1 ≤ k := le_rfl
  have ha : 1/(k:ℝ) < a := by simpa [k]
  have ha₀ : 0 < a := lt_of_le_of_lt (by positivity) ha
  have hd₀ := sub_pos.mpr hd
  let g (i : Fin n) (x : ℝ) := qt (F i : Measure ℝ) (A*x)/x
  have hg (i : Fin n) : IntegrableOn (g i) (Ioi a) := by
    have hm : Measurable (g i) := ((qt_anti (F i : Measure ℝ)).measurable.comp (measurable_const.mul measurable_id)).div measurable_id
    apply (tail_bound hk ha).1.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ g i x from div_nonneg measureReal_nonneg (ha₀.trans hx).le)]
    apply div_le_div_of_nonneg_right _ (ha₀.trans hx).le
    exact (Finset.single_le_sum (f:=fun j => qt (F j : Measure ℝ) (A*x)) (fun _ _ => measureReal_nonneg) (Finset.mem_univ i)).trans (normalized_demand hk F hA he (ha.trans hx))
  let c := A*a/(1-δ)
  have hc : 0 < c := div_pos (mul_pos hA ha₀) hd₀
  let B i := c * ∫ x in Ioi a, g i x
  have hB i : 0 ≤ B i := mul_nonneg hc.le (setIntegral_nonneg measurableSet_Ioi (fun x hx => div_nonneg measureReal_nonneg (ha₀.trans hx).le))
  have hbc (i : Fin n) (t : ℝ) (ht : 0 ≤ t) : (t-A*a)*qt (F i : Measure ℝ) t ≤ B i := by
    change (t-A*a)*qt (F i : Measure ℝ) t ≤ _
    by_cases htt : A*a < t
    · let u := t/A
      have hau : a < u := (lt_div_iff₀ hA).mpr (by linarith)
      have hu := ha₀.trans hau
      have htu : A*u = t := by dsimp [u]; field_simp
      let d := (t/A)*qt (F i : Measure ℝ) t*(1-δ)
      have hid := (kernel_int ha₀ d).1
      have hi : (∫ x in a..u, d/x^2) ≤ ∫ x in a..u, g i x := by
        rw [intervalIntegral.integral_of_le hau.le,intervalIntegral.integral_of_le hau.le]
        apply setIntegral_mono_on (hid.mono_set Ioc_subset_Ioi_self) ((hg i).mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        intro x hx
        have hx₀ := ha₀.trans hx.1
        have hax := mul_le_mul_of_nonneg_left hx.1.le hA.le
        have hxt : A*x ≤ t := htu ▸ (mul_le_mul_of_nonneg_left hx.2 hA.le)
        have h := qr_comparison _ (hq i) (mul_pos hA hx₀) hxt (((qt_anti _) hax).trans (hsmall i))
        change d/x^2 ≤ qt (F i : Measure ℝ) (A*x)/x
        apply (div_le_div_iff₀ (sq_pos_of_pos hx₀) hx₀).2
        dsimp [d]; field_simp [hA.ne']
        exact h
      rw [← intervalIntegral.integral_Ioi_sub_Ioi hid hau.le,(kernel_int ha₀ d).2,(kernel_int hu d).2,
        ← intervalIntegral.integral_Ioi_sub_Ioi (hg i) hau.le] at hi
      have hnon : 0 ≤ ∫ x in Ioi u, g i x := setIntegral_nonneg measurableSet_Ioi (fun x hx => div_nonneg measureReal_nonneg (hu.trans hx).le)
      have heq : c*(d/a-d/u) = (t-A*a)*qt (F i : Measure ℝ) t := by
        dsimp [c,d,u]; field_simp [hA.ne',ha₀.ne',(lt_trans (mul_pos hA ha₀) htt).ne',hd₀.ne'] <;> ring
      rw [← heq]
      exact mul_le_mul_of_nonneg_left (hi.trans (sub_le_self _ hnon)) hc.le
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg).trans (hB i)
  have hcall (i : Fin n) : call (F i : Measure ℝ) A a ≤ B i/A := by
    apply call_le; intro t ht; rw [le_div_iff₀ hA]
    linarith only [hbc i (A*t) (mul_nonneg hA.le ht)]
  apply (Finset.sum_le_sum (fun i _ => hcall i)).trans
  rw [← Finset.sum_div,div_le_iff₀ hA]
  change ∑ i, c*(∫ x in Ioi a, g i x) ≤ _
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hg i)]
  have hsum : (∫ x in Ioi a, ∑ i, g i x) ≤ ∫ x in Ioi a, lamStar k x/x := by
    apply setIntegral_mono_on (integrable_finsetSum _ (fun i _ => hg i)) (tail_bound hk ha).1 measurableSet_Ioi
    intro x hx; dsimp [g]; rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (normalized_demand hk F hA he (ha.trans hx)) (ha₀.trans hx).le
  apply (mul_le_mul_of_nonneg_left hsum hc.le).trans
  dsimp [c,K,k]; ring_nf; rfl


private lemma weighted_agent {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (M : Mechanism n)
    (hf : IsFeasibleBIC 1 F M) (i : Fin n) (Y : ℝ → ℝ) (D B : ℝ)
    (hmY : Measurable Y) (hY : ∀ t, 0 ≤ Y t ∧ Y t ≤ D) (hB : 0 ≤ B) (hv : IsValueLaw (F i : Measure ℝ))
    (hb : ∀ t, 0 ≤ t → (∫ v in Ici t, (t-Y v) ∂(F i : Measure ℝ)) ≤ B) :
    (∫ v, M.pay v i ∂profileLaw F) ≤ (∫ v, Y (v i)*M.alloc v i ∂profileLaw F)+B := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  obtain ⟨hmA,hmP,ha,hfeas,hip,hip',hic,hir⟩ := hf
  let X (t : ℝ) := ∫ v, M.alloc (Function.update v i t) i ∂profileLaw F
  let P (t : ℝ) := ∫ v, M.pay (Function.update v i t) i ∂profileLaw F
  have hMeas := (measurable_pi_apply i).comp hmA
  have hai : Integrable (fun v => M.alloc v i) (profileLaw F) := Integrable.of_bound hMeas.aestronglyMeasurable 1
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (ha _ _).1]; exact (ha _ _).2)
  have hxi (t : ℝ) : Integrable (fun v => M.alloc (Function.update v i t) i) (profileLaw F) :=
    Integrable.of_bound (hMeas.comp measurable_update_left).aestronglyMeasurable 1
      (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (ha _ _).1]; exact (ha _ _).2)
  have hX (t : ℝ) : 0 ≤ X t ∧ X t ≤ 1 := by
    refine ⟨integral_nonneg (fun _ => (ha _ _).1),?_⟩
    simpa using integral_mono (hxi t) (integrable_const (μ:=profileLaw F) (1:ℝ)) (fun v => (ha _ _).2)
  have hu (t v : ℝ) : interimUtility F M i t v = t*X v - P v := by
    rw [interimUtility,integral_sub ((hxi v).const_mul _) (hip i v),integral_const_mul]
  have hIC (t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v) : t*X v-P v ≤ t*X t-P t := by
    simpa only [hu] using hic i t v ht hv
  have hIR : P 0 ≤ 0 := by simpa [hu] using hir i 0 le_rfl
  obtain ⟨hipr,heqr⟩ := resample_integral F i _ (hip' i)
  obtain ⟨hixa,heqa⟩ := resample_integral F i _ hai
  have hyI : Integrable Y (F i : Measure ℝ) := Integrable.of_bound hmY.aestronglyMeasurable D
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (hY v).1]; exact (hY v).2)
  let g (v : Fin n → ℝ) := Y (v i)*M.alloc v i
  have hg : Integrable g (profileLaw F) := Integrable.of_bound ((hmY.comp (measurable_pi_apply i)).mul hMeas).aestronglyMeasurable D
    (.of_forall fun v => by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hY _).1 (ha _ _).1)]; exact (mul_le_of_le_one_right (hY _).1 (ha _ _).2).trans (hY _).2)
  obtain ⟨hig,heg⟩ := resample_integral F i g hg
  have he : (fun t => ∫ v, g (Function.update v i t) ∂profileLaw F) = (fun t => Y t*X t) := by
    ext t; dsimp [g,X]; simp only [Function.update_self,integral_const_mul]
  rw [he] at hig heg
  have h := weighted_payment (F i : Measure ℝ) hv X P Y B hB hyI (.of_forall fun t => (hY t).1)
    hipr (fun t _ => hX t) hIC hIR hb
  rw [integral_sub hipr hig] at h
  change (∫ v, M.pay v i ∂profileLaw F) ≤ (∫ v, g v ∂profileLaw F)+B
  rw [← heqr,← heg]; linarith only [h]

private lemma prod_hit_dominates {n : ℕ} (w x : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) :
    ∑ i, w i*x i ≤ 1-∏ i, (1-w i) := by
  have hp (s : Finset (Fin n)) : (∏ i ∈ s, (1-w i)) ≤ 1 :=
    Finset.prod_le_one (fun i _ => sub_nonneg.mpr (hw i).2) (fun i _ => sub_le_self _ (hw i).1)
  have hhi i : w i ≤ 1-∏ i, (1-w i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    linarith only [mul_le_of_le_one_right (sub_nonneg.mpr (hw i).2) (hp (Finset.univ.erase i))]
  apply (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hhi i) (hx i))).trans
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hp _)) hs

private lemma discrete_market {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (hv : ∀ i, IsValueLaw (F i : Measure ℝ))
    {A a h δ : ℝ} (hA : 0 < A) (he : AP 1 F = ENNReal.ofReal A) (ha : 0 < a) (hh : 0 < h) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hsmall : ∀ i t, a ≤ t → qt (F i : Measure ℝ) (A*t) ≤ δ) (N : ℕ) :
    let c i (j : ℕ) := call (F i : Measure ℝ) A (a+j*h)
    let p i (j : ℕ) := (c i j-c i (j+1))/h
    OPT 1 F ≤ ENNReal.ofReal (A*(a+(∑ i, c i N)+h*∑ j ∈ Finset.range N, (1-∏ i, (1-p i j)))) := by
  classical
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  let c i (j : ℕ) := call (F i : Measure ℝ) A (a+j*h)
  let p i (j : ℕ) := (c i j-c i (j+1))/h
  have hcap i := solo_cap F hA he i
  have hprops i := call_diffs ha.le hh hd (hcap i) (hsmall i)
  have hp i j : 0 ≤ p i j ∧ p i j ≤ 1 := ⟨((hprops i).2 j).1,((hprops i).2 j).2.trans hd'.le⟩
  choose w hw hb hwint hwt using fun (i : Fin n) (j : ℕ) => top_weight (F i : Measure ℝ) (hv i) (p i j) (hp i j).1 (hp i j).2
  let Y i t := A*(a+h*∑ j ∈ Finset.range N, w i j t)
  have hYmeas i : Measurable (Y i) := measurable_const.mul (measurable_const.add (measurable_const.mul (Finset.measurable_fun_sum _ (fun j _ => hw i j))))
  have hY i t : 0 ≤ Y i t ∧ Y i t ≤ A*(a+h*N) := by
    have hs : 0 ≤ ∑ j ∈ Finset.range N, w i j t := Finset.sum_nonneg (fun j _ => (hb i j t).1)
    have ht := Finset.sum_le_sum (s:=Finset.range N) (fun j _ => (hb i j t).2)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at ht
    exact ⟨by dsimp [Y]; positivity,by dsimp [Y]; gcongr⟩
  have hwI i j : Integrable (w i j) (F i : Measure ℝ) := Integrable.of_bound (hw i j).aestronglyMeasurable 1
    (.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hb i j t).1]; exact (hb i j t).2)
  have hc0 i j : 0 ≤ c i j := call_nonneg (add_nonneg ha.le (mul_nonneg (Nat.cast_nonneg _) hh.le)) (hcap i)
  have hprice i (t : ℝ) (ht : 0 ≤ t) : (∫ v in Ici t, (t-Y i v) ∂(F i : Measure ℝ)) ≤ A*c i N := by
    let μ : Measure ℝ := F i
    have hsum := integrable_finsetSum (Finset.range N) (fun j _ => (hwI i j).integrableOn (s:=Ici t))
    have ii := ((integrableOn_const (μ:=μ) (s:=Ici t) (C:=a) (by simp)).add (hsum.const_mul h)).const_mul A
    change Integrable (fun v => A*(a+h*∑ j ∈ Finset.range N,w i j v)) ((F i : Measure ℝ).restrict (Ici t)) at ii
    dsimp [Y]; rw [integral_sub (integrable_const _ ) ii,integral_const_mul,integral_add (integrable_const _) (hsum.const_mul h),
      integral_const_mul,integral_finsetSum _ (fun j _ => (hwI i j).integrableOn)]
    simp only [hwt,setIntegral_const,smul_eq_mul]
    have ht' := div_nonneg ht hA.le
    have heq : A*(t/A) = t := by field_simp
    have hh' (j : ℕ) : (t/A-(a+j*h))*qt μ t ≤ c i j := by
      have htemp := call_dom (add_nonneg ha.le (mul_nonneg (Nat.cast_nonneg j) hh.le)) (hcap i) ht'
      rw [heq] at htemp; exact htemp
    have hm := min_envelope hh (hprops i).1 hh' N
    simp only [← Finset.mul_sum] at hm
    change t/A*qt μ t ≤ a*qt μ t+h*(∑ j ∈ Finset.range N, min (qt μ t) (p i j))+c i N at hm
    simp_rw [min_comm (qt μ t)] at hm
    have hmul := mul_le_mul_of_nonneg_left hm hA.le
    rw [← mul_assoc,heq] at hmul
    change qt μ t*t-A*(qt μ t*a+h*(∑ j ∈ Finset.range N,min (p i j) (qt μ t))) ≤ A*c i N
    linarith only [hmul]
  let g j (v : Fin n → ℝ) := ∏ i, (1-w i j (v i))
  have ig j : Integrable (g j) (profileLaw F) := Integrable.fintype_prod (fun i => (integrable_const _).sub (hwI i j))
  have igv j : (∫ v, g j v ∂profileLaw F) = ∏ i, (1-p i j) := by
    unfold g profileLaw; rw [integral_fintype_prod_eq_prod (f:=fun i x => 1-w i j x)]; apply Finset.prod_congr rfl; intro i _
    rw [integral_sub (integrable_const _) (hwI i j),hwint]; simp
  apply iSup_le; intro M; apply iSup_le; intro hf; apply ENNReal.ofReal_le_ofReal
  have agent i := weighted_agent F M hf i (Y i) _ _ (hYmeas i) (hY i) (mul_nonneg hA.le (hc0 i N)) (hv i) (hprice i)
  let allocation (i : Fin n) (v : Fin n → ℝ) := Y i (v i)*M.alloc v i
  have hi i : Integrable (allocation i) (profileLaw F) := Integrable.of_bound
    (((hYmeas i).comp (measurable_pi_apply i)).mul ((measurable_pi_apply i).comp hf.1)).aestronglyMeasurable _
    (.of_forall fun v => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hY i _).1 (hf.2.2.1 v i).1)]
      exact (mul_le_of_le_one_right (hY i _).1 (hf.2.2.1 v i).2).trans (hY i _).2)
  have point (v : Fin n → ℝ) : ∑ i, allocation i v ≤ A*(a+h*∑ j ∈ Finset.range N, (1-g j v)) := by
    have hcap' : ∑ i, M.alloc v i ≤ 1 := by simpa using hf.2.2.2.1 v
    have h1 := mul_le_of_le_one_right ha.le hcap'
    have h2 := Finset.sum_le_sum (s:=Finset.range N) (fun j _ =>
      prod_hit_dominates (fun i => w i j (v i)) (fun i => M.alloc v i) (fun i => hb i j _) (fun i => (hf.2.2.1 v i).1) hcap')
    have e : (∑ i, allocation i v) = A*(a*(∑ i, M.alloc v i)+h*∑ j ∈ Finset.range N, ∑ i, w i j (v i)*M.alloc v i) := by
      rw [Finset.sum_comm (s:=Finset.range N) (t:=Finset.univ),Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      dsimp [allocation,Y]; rw [← Finset.sum_mul]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hh.le)) hA.le
  have hi' := integrable_finsetSum (Finset.range N) (fun j _ => (integrable_const (μ:=profileLaw F) (1:ℝ)).sub (ig j))
  change Integrable (fun v => ∑ j ∈ Finset.range N, (1-g j v)) (profileLaw F) at hi'
  have hTot := integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (((integrable_const _).add (hi'.const_mul h)).const_mul A) point
  change _ ≤ ∫ v, A*(a+h*∑ j ∈ Finset.range N, (1-g j v)) ∂profileLaw F at hTot
  rw [integral_const_mul,integral_add (integrable_const _) (hi'.const_mul h),integral_const_mul,
    integral_finsetSum _ (fun j _ => (show Integrable (fun v => 1-g j v) (profileLaw F) from (integrable_const _).sub (ig j)))] at hTot
  simp_rw [integral_sub (integrable_const _) (ig _),igv] at hTot
  simp only [integral_const,probReal_univ,one_smul] at hTot
  rw [integral_finsetSum _ (fun i _ => hf.2.2.2.2.2.1 i)]
  apply (Finset.sum_le_sum (fun i _ => agent i)).trans
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← integral_finsetSum _ (fun i _ => hi i)]
  dsimp only
  change (∫ v, ∑ i, allocation i v ∂profileLaw F)+A*∑ i, c i N ≤ A*(a+∑ i, c i N+h*∑ j ∈ Finset.range N, (1-∏ i, (1-p i j)))
  linarith only [hTot]

private lemma prod_poisson {n : ℕ} (p : Fin n → ℝ) {δ : ℝ} (hd : δ < 1)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ δ) :
    1-∏ i, (1-p i) ≤ H (∑ i, p i) + δ/(1-δ)*(∑ i, p i) := by
  have hδ := sub_pos.mpr hd
  have hq i := sub_pos.mpr ((hp i).2.trans_lt hd)
  have hprod : Real.exp (-(∑ i, p i)/(1-δ)) ≤ ∏ i, (1-p i) := by
    rw [neg_div,Finset.sum_div,← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le); intro i _
    rw [← Real.exp_log (hq i)]; apply Real.exp_le_exp.mpr
    have h := Real.one_sub_inv_le_log_of_pos (hq i)
    apply le_trans _ h
    have he : 1-(1-p i)⁻¹ = -(p i/(1-p i)) := by field_simp [(hq i).ne']; ring
    rw [he,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (hp i).1 hδ (sub_le_sub_left (hp i).2 _)
  let D := ∑ i, p i
  have hD : 0 ≤ D := Finset.sum_nonneg (fun i _ => (hp i).1)
  by_cases hδ₀ : 0 ≤ δ
  · have hl : D ≤ D/(1-δ) := (le_div_iff₀ hδ).mpr (by nlinarith [mul_nonneg hD hδ₀])
    have hh := H_diff hD hl
    have he : D/(1-δ)-D = δ/(1-δ)*D := by field_simp; ring
    rw [he] at hh; change 1-Real.exp (-(D/(1-δ))) - H D ≤ _ at hh
    change Real.exp (-D/(1-δ)) ≤ _ at hprod
    rw [neg_div] at hprod; change _ ≤ H D+δ/(1-δ)*D; linarith
  · haveI : IsEmpty (Fin n) := ⟨fun i => hδ₀ ((hp i).1.trans (hp i).2)⟩
    simp [H]

private lemma H_tangent (x s : ℝ) : H x ≤ H s+Real.exp (-s)*(x-s) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s-x)) (Real.exp_pos (-s)).le
  rw [← Real.exp_add,show -s+(s-x) = -x by ring] at h
  unfold H; linarith

private lemma telescope (f : ℕ → ℝ) (N : ℕ) : (∑ i ∈ Finset.range N, (f i-f (i+1))) = f 0-f N := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ,ih]; ring

private lemma abel (f w : ℕ → ℝ) (N : ℕ) :
    f (N+1)+(∑ j ∈ Finset.range (N+1), w j*(f j-f (j+1))) =
    w 0*f 0 + (∑ j ∈ Finset.range N, (w (j+1)-w j)*f (j+1)) + (1-w N)*f (N+1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ (n:=N+1),Finset.sum_range_succ (n:=N) (f:=fun j => (w (j+1)-w j)*f (j+1))]
    linarith only [ih]

private lemma abel_mono (f g w : ℕ → ℝ) (N : ℕ) (h : ∀ j, f j ≤ g j)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (hm : Monotone w) :
    f N+(∑ j ∈ Finset.range N, w j*(f j-f (j+1))) ≤ g N+∑ j ∈ Finset.range N, w j*(g j-g (j+1)) := by
  cases N with
  | zero => simpa using h 0
  | succ N =>
    rw [abel,abel]; gcongr with j hj
    · exact (hw _).1
    · exact h _
    · exact sub_nonneg.mpr (hm (Nat.le_succ _))
    · exact h _
    · exact sub_nonneg.mpr (hw _).2
    · exact h _

private lemma aggregate {n : ℕ} (p : Fin n → ℕ → ℝ) (m k : ℕ → ℝ) (h δ : ℝ)
    (hh : 0 < h) (hδ : 0 ≤ δ) (hd : δ < 1) (hp : ∀ i j, 0 ≤ p i j ∧ p i j ≤ δ)
    (hm : ∀ j, 0 ≤ m j ∧ m j ≤ k j/(1-δ))
    (hD : ∀ j, h*(∑ i, p i j) = m j-m (j+1))
    (hk : ∀ j, 0 ≤ k j-k (j+1)) (hK : Antitone (fun j => (k j-k (j+1))/h)) (N : ℕ) :
    m N+h*(∑ j ∈ Finset.range N, (1-∏ i, (1-p i j))) ≤
      k N+h*(∑ j ∈ Finset.range N, H ((k j-k (j+1))/h)) + δ/(1-δ)*(k 0+k 0/(1-δ)) := by
  let e := δ/(1-δ)
  let s j := (k j-k (j+1))/h
  let w j := Real.exp (-s j)
  have hd' := sub_pos.mpr hd
  have he : 0 ≤ e := div_nonneg hδ hd'.le
  have hw j : 0 ≤ w j ∧ w j ≤ 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (hk _) hh.le))⟩
  have hw' : Monotone w := fun i j hij => Real.exp_le_exp.mpr (neg_le_neg (hK hij))
  have hb := abel_mono m (fun j => k j/(1-δ)) w N (fun j => (hm j).2) hw hw'
  let U := ∑ j ∈ Finset.range N, w j*(m j-m (j+1))
  let V := ∑ j ∈ Finset.range N, w j*(k j-k (j+1))
  have heq : (∑ j ∈ Finset.range N, w j*(k j/(1-δ)-k (j+1)/(1-δ))) = V/(1-δ) := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro j _; ring
  rw [heq] at hb
  change m N + U ≤ _ at hb
  have hv : k N+V ≤ k 0 := by
    have h := Finset.sum_le_sum (s:=Finset.range N) (fun j _ => mul_le_of_le_one_left (hk j) (hw j).2)
    rw [telescope] at h; dsimp [V]; linarith
  have hj (j : ℕ) : h*(1-∏ i, (1-p i j)) ≤
      h*H (s j)+w j*(m j-m (j+1))-w j*(k j-k (j+1))+e*(m j-m (j+1)) := by
    have ht := mul_le_mul_of_nonneg_left (H_tangent (∑ i,p i j) (s j)) hh.le
    have h' := mul_le_mul_of_nonneg_left (prod_poisson (fun i => p i j) hd (fun i => hp i j)) hh.le
    have hx := hD j; have hy : h*s j = k j-k (j+1) := mul_div_cancel₀ _ hh.ne'
    change h*H _ ≤ h*(H (s j)+w j*(_-s j)) at ht
    change h*(1-_) ≤ h*(H _+e*_) at h'
    nlinarith only [ht,h',congrArg (fun x : ℝ => w j*x) hx,congrArg (fun x : ℝ => w j*x) hy,congrArg (fun x : ℝ => e*x) hx]
  have hsum := Finset.sum_le_sum (s:=Finset.range N) (fun j _ => hj j)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,telescope] at hsum
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib (f:=m) (g:=fun j => m (j+1)),telescope] at hsum
  change h*_ ≤ h*_+U-V+e*(m 0-m N) at hsum
  have hE : 1/(1-δ) = 1+e := by dsimp [e]; field_simp; ring
  have scale (t : ℝ) : t/(1-δ) = t*(1+e) := by rw [← hE]; ring
  rw [scale (k N),scale V] at hb
  change m N+h*_ ≤ k N+h*_+e*(k 0+k 0/(1-δ))
  nlinarith only [hsum,hb,mul_le_mul_of_nonneg_left hv he,mul_le_mul_of_nonneg_left (hm 0).2 he,mul_nonneg he (hm N).1]

private lemma finite_sharp {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (hv : ∀ i, IsValueLaw (F i : Measure ℝ))
    (hq : ∀ i, IsQuasiRegular (F i : Measure ℝ)) {A a h δ : ℝ}
    (hA : 0 < A) (he : AP 1 F = ENNReal.ofReal A) (ha : 1 < a) (hh : 0 < h) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hsmall : ∀ i t, a ≤ t → qt (F i : Measure ℝ) (A*t) ≤ δ) (N : ℕ) :
    OPT 1 F ≤ ENNReal.ofReal (A*(a+K (a+N*h)+(∫ x in a..(a+N*h), H (Q x))+h +
      δ/(1-δ)*(K a+K a/(1-δ)))) := by
  classical
  let z (j : ℕ) := a+j*h
  have hz j : a ≤ z j := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
  have hx j : 1 < z j := ha.trans_le (hz j)
  have hstep j : z (j+1) = z j+h := by simp [z,add_mul]; ring
  let k j := K (z j)
  let s j := (k j-k (j+1))/h
  have hs j : Q (z (j+1)) ≤ s j ∧ s j ≤ Q (z j) := by
    have h₁ := (Q_step (hx j) (show z j ≤ z (j+1) by rw [hstep]; linarith)).2
    change _ ≤ (K (z j)-K (z (j+1)))/h ∧ (K (z j)-K (z (j+1)))/h ≤ _
    rw [le_div_iff₀ hh,div_le_iff₀ hh]; rw [hstep j] at h₁ ⊢
    simpa [mul_comm] using h₁
  have hs' : Antitone s := antitone_nat_of_succ_le (fun j => (hs (j+1)).2.trans (hs j).1)
  let c i j := call (F i : Measure ℝ) A (z j)
  let m j := ∑ i, c i j
  let p i j := (c i j-c i (j+1))/h
  have hm j : 0 ≤ m j ∧ m j ≤ k j/(1-δ) :=
    ⟨Finset.sum_nonneg (fun i _ => call_nonneg ((zero_lt_one.trans (hx j)).le) (solo_cap F hA he i)),
      call_sum_bound F hq hA he (hx j) hd' (fun i => hsmall i (z j) (hz j))⟩
  have hD j : h*(∑ i, p i j) = m j-m (j+1) := by
    rw [Finset.mul_sum]; dsimp [p,m]; simp only [mul_div_cancel₀ _ hh.ne',Finset.sum_sub_distrib]
  have hagg := aggregate p m k h δ hh hd hd'
    (fun i j => (call_diffs (zero_lt_one.trans ha).le hh hd (solo_cap F hA he i) (hsmall i)).2 j) hm hD
    (fun j => by
      have h' := (Q_range (hx (j+1))).1.trans (hs j).1
      exact (mul_nonneg hh.le h').trans_eq (mul_div_cancel₀ (k j-k (j+1)) hh.ne')) hs' N
  have hcell j : h*H (s j) ≤ (∫ x in z j..z (j+1), H (Q x))+h*(H (Q (z j))-H (Q (z (j+1)))) := by
    have hz' : z j ≤ z (j+1) := by rw [hstep]; linarith
    have hi : IntervalIntegrable (fun x => H (Q x)) volume (z j) (z (j+1)) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz']; exact Qint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (hx j).le))
    have hl := intervalIntegral.integral_mono_on (μ:=volume) hz' intervalIntegrable_const hi (fun x (hx' : x ∈ Icc (z j) (z (j+1))) => H_mono (Q_anti ((hx j).trans_le hx'.1) (hx _) hx'.2))
    rw [intervalIntegral.integral_const,smul_eq_mul,hstep] at hl
    rw [hstep] at *
    linarith only [hl,mul_le_mul_of_nonneg_left (H_mono (hs j).2) hh.le]
  have hS := Finset.sum_le_sum (s:=Finset.range N) (fun j _ => hcell j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hS
  rw [telescope (fun j => H (Q (z j))),intervalIntegral.sum_integral_adjacent_intervals (fun j _ => by
    have hz' : z j ≤ z (j+1) := by rw [hstep]; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz']; exact Qint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (hx j).le)))] at hS
  have hz₀ : z 0 = a := by simp [z]
  rw [hz₀] at hS
  have hu := (H_range (Q_range ha).1).2
  have hl := (H_range (Q_range (hx N)).1).1
  apply (discrete_market F hv hA he (zero_lt_one.trans ha) hh hd hd' hsmall N).trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ hA.le
  change a+m N+h*(∑ j ∈ Finset.range N, (1-∏ i,(1-p i j))) ≤ _
  change m N+h*_ ≤ K (z N)+h*(∑ j ∈ Finset.range N, H (s j))+δ/(1-δ)*(K (z 0)+K (z 0)/(1-δ)) at hagg
  rw [hz₀] at hagg
  change _ ≤ a+K (z N)+(∫ x in a..z N, H (Q x))+h+_
  linarith only [hagg,hS,mul_le_mul_of_nonneg_left (show H (Q a)-H (Q (z N)) ≤ 1 by linarith) hh.le]

private lemma limiting_sharp {a h : ℝ} (ha : 1 < a) (hh : 0 < h) (N : ℕ) :
    rho 1 ≤ ENNReal.ofReal (a+K (a+N*h)+(∫ x in a..(a+N*h), H (Q x))+h) := by
  let B := a+K (a+N*h)+(∫ x in a..(a+N*h), H (Q x))+h
  have ha₀ := zero_lt_one.trans ha
  have hc : 0 < coarse 1 := by have := (lam_spec 1 le_rfl (two_domain le_rfl)).1; dsimp [coarse]; positivity
  have hδ (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) : rho 1 ≤ ENNReal.ofReal (B+δ/(1-δ)*(K a+K a/(1-δ))) := by
    let ε := min 1 (δ*a/coarse 1)
    have hε : 0 < ε := lt_min zero_lt_one (div_pos (mul_pos hd ha₀) hc)
    have hε' : ε*coarse 1 ≤ δ*a := (le_div_iff₀ hc).mp (min_le_right _ _)
    apply le_trans (iInf_le_of_le ε <| iInf_le_of_le (show 0 < ε ∧ ε ≤ 1 from ⟨hε,min_le_left _ _⟩) le_rfl : rho 1 ≤ worstRatio 1 ε)
    apply iSup_le; intro n; apply iSup_le; intro F; apply iSup_le; rintro ⟨hv,hq,hL,hP,hO⟩
    by_cases ht : AP 1 F = ⊤
    · simp [ht]
    let A := (AP 1 F).toReal
    have hA := ENNReal.toReal_pos hP.ne' ht
    have he : AP 1 F = ENNReal.ofReal A := (ENNReal.ofReal_toReal ht).symm
    apply (ENNReal.div_le_iff' hP.ne' ht).mpr
    rw [he,← ENNReal.ofReal_mul hA.le]
    apply finite_sharp F hv hq hA he ha hh hd.le hd' _ N
    intro i t hat
    apply ((qt_anti _) (mul_le_mul_of_nonneg_left hat hA.le)).trans
    have h := (revenue_real (μ:=(F i : Measure ℝ)) (mul_pos hA ha₀).le).trans
      ((hL i).trans (mul_le_mul_of_nonneg_left (coarse_bound le_rfl F hv hq hA he) zero_le))
    rw [← ENNReal.ofReal_mul hε.le,ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ε*(A*coarse 1))] at h
    have h' : a*qt (F i : Measure ℝ) (A*a) ≤ ε*coarse 1 := by
      apply (mul_le_mul_iff_right₀ hA).mp; linarith only [h]
    exact (mul_le_mul_iff_right₀ ha₀).mp (h'.trans (by linarith only [hε']))
  have hc : ContinuousAt (fun δ : ℝ => ENNReal.ofReal (B+δ/(1-δ)*(K a+K a/(1-δ)))) 0 := by
    apply ENNReal.continuous_ofReal.continuousAt.comp; fun_prop (disch := norm_num)
  apply ge_of_tendsto (by simpa [B] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with δ hd hd'
  exact hδ δ hd hd'

theorem solution : rho 1 ≤ ENNReal.ofReal V1 := by
  have allh (h : ℝ) (hh : 0 < h) : rho 1 ≤ ENNReal.ofReal (V1+3*h) := by
    let a := 1+h
    let N := ⌈1/h^2⌉₊
    let b := a+N*h
    have ha : 1 < a := by dsimp [a]; linarith
    have hab : a ≤ b := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hh.le)
    have hb := ha.trans_le hab
    have hN : 1/h^2 ≤ (N:ℝ) := Nat.le_ceil _
    have hb' : 1/h ≤ b-1 := by
      have h' := mul_le_mul_of_nonneg_right hN hh.le
      have he : 1/h^2*h=1/h := by field_simp
      rw [he] at h'; dsimp [b,a]; linarith
    have hk := (K_range hb).2.trans (R_range hb).2
    have hd : 1/(b-1) ≤ h := by rw [div_le_iff₀ (by linarith)]; linarith [(div_le_iff₀ hh).mp hb']
    have hj : (∫ x in a..b, H (Q x)) ≤ ∫ x in Ioi 1, H (Q x) := by
      rw [intervalIntegral.integral_of_le hab]
      apply setIntegral_mono_set Qint _ (Eventually.of_forall fun x hx => hx.1.trans' ha)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      exact (H_range (Q_range hx).1).1
    apply (limiting_sharp ha hh N).trans (ENNReal.ofReal_le_ofReal ?_)
    change a+K b+(∫ x in a..b, H (Q x))+h ≤ 2+(∫ x in Ioi 1, H (Q x))+3*h
    dsimp [a] at *; linarith only [hk,hd,hj]
  have hc : ContinuousAt (fun h : ℝ => ENNReal.ofReal (V1+3*h)) 0 := by
    apply ENNReal.continuous_ofReal.continuousAt.comp; fun_prop
  apply ge_of_tendsto (by simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))
  filter_upwards [self_mem_nhdsWithin] with h hh; exact allh h hh
