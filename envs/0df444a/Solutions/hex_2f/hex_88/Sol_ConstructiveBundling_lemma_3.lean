-- Prove2me | solution 1 for ConstructiveBundling.lemma_3
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:24:08.706466+00:00
-- url     : https://prove2.me/submissions/958de2fb-dfcd-4cbb-a73d-0184b5fbb039

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma pm (b : Bundle n) : pointMass b ∈ stdSimplex ℝ (Bundle n) := by
  constructor
  · intro i
    simp only [pointMass]
    split <;> norm_num
  · simp [pointMass]

@[simp] private lemma pmV (b : Bundle n) (t : ℝ) :
    lotteryVirtualValue L H f v (pointMass b) t = virtualValue L H f v b t := by
  simp [lotteryVirtualValue, pointMass]

open Filter Topology Real

private noncomputable def z (x : ℝ) := x^3 + x^4 / 4 * sin (2 * π / x)
private noncomputable def dz (x : ℝ) :=
  3 * x^2 + x^3 * sin (2 * π / x) - π / 2 * (x^2 * cos (2 * π / x))

private lemma damp (g : ℝ → ℝ) (hg : ∀ t, |g t| ≤ 1) (n : ℕ) :
    ContinuousAt (fun t => t^(n + 1) * g t) 0 := by
  rw [ContinuousAt]
  simp only [zero_pow (Nat.succ_ne_zero n), zero_mul]
  have h : Tendsto (fun t : ℝ => |t^(n + 1)|) (𝓝 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0) from tendsto_id).pow (n + 1)).abs
  apply squeeze_zero_norm _ h
  intro t
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hg t)

private lemma zder (t : ℝ) : HasDerivAt z (dz t) t := by
  by_cases ht : t = 0
  · subst t
    have hc := damp (fun x => sin (2 * π / x)) (fun _ => abs_sin_le_one _) 2
    have ha : ContinuousAt (fun x : ℝ => x^2 + (x^3 * sin (2 * π / x)) / 4) 0 :=
      (continuousAt_id.pow 2).add (hc.div_const _)
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp only [dz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
      zero_mul, mul_zero, add_zero, sub_zero]
    have hlim : Tendsto (fun x : ℝ => x^2 + (x^3 * sin (2 * π / x)) / 4) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (ha.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ)))
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    simp only [smul_eq_mul, zero_add, z]
    field_simp; ring
  have h1 := (hasDerivAt_id' t).pow 3
  have h2 := ((hasDerivAt_id' t).pow 4).div_const (4 : ℝ)
  have h3 := ((hasDerivAt_const t (2 * π)).fun_div (hasDerivAt_id' t) ht).sin
  convert! h1.add (h2.mul h3) using 1
  unfold dz
  norm_num
  field_simp; ring

private lemma zsmooth : ContDiff ℝ 1 z := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (zder t).differentiableAt, ?_⟩
  rw [show deriv z = dz from funext fun t => (zder t).deriv]
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t = 0
  · subst t
    exact ((continuousAt_const.mul (continuousAt_id.pow 2)).add
      (damp (fun x => sin (2 * π / x)) (fun _ => abs_sin_le_one _) 2)).sub
      (continuousAt_const.mul (damp (fun x => cos (2 * π / x)) (fun _ => abs_cos_le_one _) 1))
  unfold dz
  fun_prop (disch := assumption)

private noncomputable def w (t : ℝ) := t^3 * (4 + 5/4 * t * sin (2 * π / t) - π/2 * cos (2 * π / t))
private noncomputable def val1 (b : Bundle 1) := if b = ∅ then fun _ => (0 : ℝ) else z
private noncomputable def den (_ : ℝ) := (1 : ℝ)
private abbrev T := typeSpace (-1) 0

private lemma wneg {t : ℝ} (ht : t ∈ T) (hn : t < 0) : w t < 0 := by
  apply mul_neg_of_neg_of_pos ((show Odd 3 from ⟨1, rfl⟩).pow_neg_iff.mpr hn)
  have hlo := mul_le_mul_of_nonpos_left (sin_le_one (2 * π / t)) hn.le
  have hhi := mul_le_mul_of_nonneg_left (cos_le_one (2 * π / t)) pi_pos.le
  linarith [ht.1, Real.pi_lt_four]

private lemma vv1 (b : Bundle 1) {t : ℝ} (ht : t ∈ T) :
    virtualValue (-1) 0 den val1 b t = if b = ∅ then 0 else w t := by
  have he : cdf (-1) den t = t + 1 := by simp [cdf, den]
  unfold virtualValue
  rw [he]
  by_cases hb : b = ∅
  · simp [val1, hb]
  simp only [val1, if_neg hb, den]
  rw [(zder t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<0) t ht)]
  unfold w z dz
  ring

private lemma lv1 (a : Bundle 1 → ℝ) {t : ℝ} (ht : t ∈ T) :
    lotteryVirtualValue (-1) 0 den val1 a t = (∑ b, if b = ∅ then 0 else a b) * w t := by
  rw [lotteryVirtualValue, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [vv1 b ht]
  split <;> simp

private lemma cross1 : Assumption2 (-1) 0 den val1 := by
  intro a _ d _
  let c := (∑ b, if b = ∅ then 0 else a b) - (∑ b, if b = ∅ then 0 else d b)
  let G := fun t => lotteryVirtualValue (-1) 0 den val1 a t - lotteryVirtualValue (-1) 0 den val1 d t
  have eq (t : ℝ) (ht : t ∈ T) : G t = c * w t := by
    unfold G c
    rw [lv1 _ ht, lv1 _ ht, sub_mul]
  have h0 : w 0 = 0 := by simp [w]
  change SingleCrossingOn G T
  rcases lt_trichotomy c 0 with h | h | h
  · right
    intro s hs t ht hst
    dsimp only
    rw [eq s hs, eq t ht]
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    rw [sign_of_pos (mul_pos_of_neg_of_neg h (wneg hs (hst.trans_le ht.2)))]
    rcases ht.2.eq_or_lt with he | he
    · norm_num [he, h0]
    rw [sign_of_pos (mul_pos_of_neg_of_neg h (wneg ht he))]
  · left
    intro s hs t ht _
    dsimp only
    rw [eq s hs, eq t ht, h, zero_mul, zero_mul]
  · left
    intro s hs t ht hst
    dsimp only
    rw [eq s hs, eq t ht]
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    rw [sign_of_neg (mul_neg_of_pos_of_neg h (wneg hs (hst.trans_le ht.2)))]
    rcases ht.2.eq_or_lt with he | he
    · norm_num [he, h0]
    rw [sign_of_neg (mul_neg_of_pos_of_neg h (wneg ht he))]

private lemma stand1 : Standing (-1) 0 den val1 := by
  have hu : ∀ b : Bundle 1, b ≠ ∅ → b = Finset.univ := by
    intro b hb
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hb
    exact Finset.eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi
  have ht : (-1 : ℝ) ∈ T := by norm_num [T, typeSpace]
  have hw := wneg ht (by norm_num)
  refine ⟨⟨by norm_num, continuousOn_const, fun _ _ => one_pos, by simp [den]⟩,
    ⟨fun _ _ => by simp [val1], fun b => ?_⟩, ?_, ?_⟩
  · unfold val1
    split
    · exact contDiffOn_const
    · exact zsmooth.contDiffOn
  · intro b d hne
    refine ⟨-1, ht, ?_⟩
    rw [vv1 _ ht, vv1 _ ht]
    split_ifs with hb hd hd
    · exact (hne (hb.trans hd.symm)).elim
    · exact hw.ne'
    · exact hw.ne
    · exact (hne ((hu b hb).trans (hu d hd).symm)).elim
  · intro b hb
    rwa [vv1 _ ht, if_neg hb]

private lemma impossible (g : ℝ → ℝ) (hp : 0 < g 0) (hc : ContinuousOn g T)
    (hm : MonotoneOn (fun t => g t * w t) T) : False := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hc 0 (by norm_num [T, typeSpace]))
    (g 0 / 10) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (10 : ℝ) (1 / δ))
  have hbig : (10 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn0 : 0 < (n : ℝ) := by linarith
  let x := -(1 / (n : ℝ))
  let y := -(1 / ((n : ℝ) + 1/2))
  have hxy : x < y := neg_lt_neg (one_div_lt_one_div_of_lt hn0 (by linarith))
  have hx0 : x < 0 := neg_neg_of_pos (by positivity)
  have hy0 : y < 0 := neg_neg_of_pos (by positivity)
  have hx : x ∈ T := ⟨neg_le_neg ((div_le_one hn0).mpr (by linarith)), hx0.le⟩
  have hy : y ∈ T := ⟨hx.1.trans hxy.le, hy0.le⟩
  have hdist : -δ < x := by
    have hd : 1 / δ < (n : ℝ) := (le_max_right _ _).trans_lt hn
    unfold x
    exact neg_lt_neg ((div_lt_iff₀ hn0).mpr (by linarith [(div_lt_iff₀ hδ).mp hd]))
  have he (t : ℝ) (ht : t ∈ T) (ht' : -δ < t) : |g t - g 0| < g 0 / 10 := by
    rw [← Real.dist_eq]
    apply hclose ht
    rw [Real.dist_eq, sub_zero, abs_of_nonpos ht.2]
    linarith
  have hgx : g x < 11/10 * g 0 := by linarith [(abs_lt.mp (he x hx hdist)).2]
  have hgy : 9/10 * g 0 < g y := by linarith [(abs_lt.mp (he y hy (hdist.trans hxy))).1]
  have hsx : sin (n * (2 * π)) = 0 := by simpa using sin_nat_mul_two_pi_sub 0 n
  have wx : w x = x^3 * (4 - π/2) := by
    have h : 2 * π / x = -(n * (2 * π)) := by unfold x; field_simp
    simp [w, h, sin_neg, cos_neg, hsx, cos_nat_mul_two_pi]
  have wy : w y = y^3 * (4 + π/2) := by
    have h : 2 * π / y = -(n * (2 * π) + π) := by unfold y; field_simp
    rw [w, h, sin_neg, cos_neg, sin_add_pi, hsx, cos_nat_mul_two_pi_add_pi]
    ring
  have hratio : x ≥ (11/10) * y := by
    unfold x y
    field_simp
    linarith
  have hcube : ((11/10) * y)^3 ≤ x^3 := (show Odd 3 from ⟨1, rfl⟩).pow_le_pow.mpr hratio
  have hy3 : y^3 < 0 := (show Odd 3 from ⟨1, rfl⟩).pow_neg_iff.mpr hy0
  have hx3 : x^3 < 0 := (show Odd 3 from ⟨1, rfl⟩).pow_neg_iff.mpr hx0
  have hwx : 11/10 * w x > 9/10 * w y := by
    rw [wx, wy]
    linarith only [hcube, mul_neg_of_neg_of_pos hx3 (sub_pos.mpr Real.pi_gt_three),
      mul_neg_of_neg_of_pos hy3 (sub_pos.mpr Real.pi_gt_three), hy3]
  have him := hm hx hy hxy.le
  dsimp only at him
  linarith only [him, mul_lt_mul_of_neg_right hgx (wneg hx hx0),
    mul_lt_mul_of_neg_right hgy (wneg hy hy0), mul_lt_mul_of_pos_right hwx hp]

theorem solution : ¬ (∀ {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v) ,
    ∃ f1 f2 lam : ℝ → ℝ, (∀ t ∈ (typeSpace tlo thi), 0 < f1 t) ∧ ContinuousOn f1 (typeSpace tlo thi) ∧
      MonotoneOn lam (typeSpace tlo thi) ∧ (∀ t ∈ (typeSpace tlo thi), lam t ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ a ∈ stdSimplex ℝ (Bundle n), ∀ t ∈ (typeSpace tlo thi),
        f1 t * lotteryVirtualValue tlo thi f v a t + f2 t =
          lam t * (f1 thi * lotteryVirtualValue tlo thi f v a thi + f2 thi) +
            (1 - lam t) * (f1 tlo * lotteryVirtualValue tlo thi f v a tlo + f2 tlo)) := by
  intro h
  obtain ⟨g, k, m, hg, hc, hm, _, he⟩ := h (-1) 0 den val1 stand1 cross1
  have ht : (-1 : ℝ) ∈ T := by norm_num [T, typeSpace]
  have hz : (0 : ℝ) ∈ T := by norm_num [T, typeSpace]
  have hw : w 0 = 0 := by simp [w]
  have hne : (Finset.univ : Bundle 1) ≠ ∅ := Finset.univ_nonempty.ne_empty
  have hid (x : ℝ) (hx : x ∈ T) : g x * w x = (1 - m x) * (g (-1) * w (-1)) := by
    have e1 := he _ (pm (Finset.univ : Bundle 1)) x hx
    have e0 := he _ (pm (∅ : Bundle 1)) x hx
    simp only [pmV, vv1 _ hx, vv1 _ ht, vv1 _ hz, if_neg hne, if_true, hw] at e1 e0
    linarith only [e1, e0]
  apply impossible g (hg 0 hz) hc
  intro x hx y hy hxy
  dsimp only
  rw [hid x hx, hid y hy]
  exact mul_le_mul_of_nonpos_right (sub_le_sub_left (hm hx hy hxy) _)
    (mul_neg_of_pos_of_neg (hg _ ht) (wneg ht (by norm_num))).le
