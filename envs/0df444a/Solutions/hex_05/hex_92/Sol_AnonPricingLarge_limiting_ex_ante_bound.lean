-- Prove2me | solution 1 for AnonPricingLarge.limiting_ex_ante_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:26:20.465752+00:00
-- url     : https://prove2.me/submissions/6ccd8915-5e69-4365-a035-d7d34c846801

import Theorems.hex_26.hex_4d.Thm_AnonPricingLarge_limiting_price_bound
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

theorem solution (k : ℕ) (hk : 1 ≤ k) : rho k ≤ ENNReal.ofReal (earStar k) := by
  let b := betaStar k
  obtain ⟨hb,hlb⟩ := beta_props k hk
  have hb₀ : 0 < b := lt_of_le_of_lt (by positivity) hb
  have hRb : RStar k b = b*k := by rw [RStar,show lamStar k b = k from hlb]
  let S := {x : ℝ | 1/(k:ℝ) < x ∧ QStar k x ≤ k}
  have hbS : b ∈ S := by
    refine ⟨hb,?_⟩
    rw [QStar,hlb,sub_le_self_iff]
    apply setIntegral_nonneg measurableSet_Ioi
    intro z hz; exact div_nonneg (lam_spec k hk (hb.trans hz)).1.le (hb₀.trans hz).le
  have hle (x : ℝ) (hx : x ∈ S) : RStar k x ≤ 2*(k:ℝ)*b := by
    by_cases h : x ≤ b
    · have hh := budget k hk hx.1 h
      rw [hRb] at hh
      linarith [mul_le_mul_of_nonneg_left hx.2 hb₀.le]
    · have hh := R_anti k hk hb hx.1 (le_of_not_ge h)
      rw [hRb] at hh
      nlinarith [mul_nonneg hb₀.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  let s := (k:ℝ)*(2*k*b+1)
  have hk₀ : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hs : 0 < s := by dsimp [s]; positivity
  let x := 1/poissonMinMean k s
  obtain ⟨hm₀,hm₁⟩ := mean_pos_lt k hk hs
  have hxx : 1/(k:ℝ) < x := one_div_lt_one_div_of_lt hm₀ hm₁
  have hlx : lamStar k x = s := lam_value k hk hs (by simp [x])
  have hrx : 2*(k:ℝ)*b < RStar k x := by
    rw [RStar,hlx]
    have h := mul_lt_mul_of_pos_right hxx hs
    have he : 1/(k:ℝ)*s = 2*k*b+1 := by dsimp [s]; field_simp
    linarith only [h,he]
  have ha : 1/(k:ℝ) < sInf S := hxx.trans_le (le_csInf ⟨b,hbS⟩ (fun y hy => by
    by_contra! hh
    exact (hle y hy).not_gt (hrx.trans_le (R_anti k hk hy.1 hxx hh.le))))
  let α := sInf S
  have hc : ContinuousAt (fun x => ENNReal.ofReal (RStar k x)) α :=
    ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_id.mul (lam_cont k hk ha))
  change rho k ≤ ENNReal.ofReal (RStar k α)
  apply ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio α)))
  filter_upwards [self_mem_nhdsWithin,(eventually_gt_nhds ha).filter_mono nhdsWithin_le_nhds] with z hz hz₀
  have hn : ¬ QStar k z ≤ k := fun hh => (not_le_of_gt hz) (csInf_le (show BddBelow S from ⟨1/(k:ℝ),fun _ h => h.1.le⟩) (show z ∈ S from ⟨hz₀,hh⟩))
  have hq := lt_of_not_ge hn
  rw [QStar] at hq
  apply (limiting_price_bound k hk hz₀).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [RStar]
  nlinarith only [mul_le_mul_of_nonneg_left hq.le (show 0 ≤ z from (show 0 ≤ 1/(k:ℝ) by positivity).trans hz₀.le)]
