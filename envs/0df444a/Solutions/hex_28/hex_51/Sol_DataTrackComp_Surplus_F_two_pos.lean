-- Prove2me | solution 1 for DataTrackComp.Surplus.F_two_pos
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:46.124301+00:00
-- url     : https://prove2.me/submissions/fa192b27-4221-42e0-94b6-d7fca0d265c4

import Mathlib
import Definitions.hex_3c.hex_ce.Def_DataTrackComp_Surplus_ReducedGame
import Definitions.hex_3b.hex_29.Def_DataTrackComp_Surplus_AppendixC

open DataTrackComp.Surplus MeasureTheory Set
open scoped Interval Topology

noncomputable section

private lemma slice (v b : ℝ) (hb : 0 ≤ b) :
    (∫ s in Icc (0 : ℝ) 1, if b ≤ s then v else 0) = max (1 - b) 0 * v := by
  change (∫ s in Icc (0 : ℝ) 1, (Ici b).indicator (fun _ => v) s) = _
  rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have hi : Ici b ∩ Icc 0 1 = Icc b 1 := by
    ext s
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hb.trans h.1, h.2⟩⟩
  rw [hi, setIntegral_const, Real.volume_real_Icc, smul_eq_mul]

private lemma xi_slice {x m t : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (ht : thetaBar x m = t) :
    xi x m = ∫ v in (0 : ℝ)..1, max (1 - (x + m * max (v - t) 0)) 0 * v := by
  unfold xi μ0
  rw [ht, integral_prod_symm]
  · simp_rw [slice _ _ (show 0 ≤ x + m * max (_ - t) 0 from
      add_nonneg hx (mul_nonneg hm.le (le_max_right _ _)))]
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]
  · have hi : Integrable (fun v : ℝ => v) (volume.restrict (Icc (0 : ℝ) 1)) :=
      continuous_id.integrableOn_Icc
    apply (hi.comp_snd (volume.restrict (Icc (0 : ℝ) 1))).indicator
      (s := {p : ℝ × ℝ | x + m * max (p.2 - t) 0 ≤ p.1})
    exact measurableSet_le (by fun_prop) measurable_fst

private lemma moment (c m t a b : ℝ) :
    (∫ v in a..b, (c - m * (v - t)) * v) =
      ((c + m * t) * b ^ 2 / 2 - m * b ^ 3 / 3) -
      ((c + m * t) * a ^ 2 / 2 - m * a ^ 3 / 3) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => (c + m * t) * v ^ 2 / 2 - m * v ^ 3 / 3)
  · intro v _
    convert ((((hasDerivAt_id' v).pow 2).const_mul (c + m * t)).div_const 2).sub
      ((((hasDerivAt_id' v).pow 3).const_mul m).div_const 3) using 1
    · ext w
      simp
    · ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma xi_formula {x m t h : ℝ} (hm : 0 < m) (hx : 0 ≤ x) (ht : thetaBar x m = t)
    (ht0 : 0 ≤ t) (hth : t ≤ h) (hh : h ≤ 1) (hcap : m * (h - t) ≤ 1 - x)
    (hend : h = 1 ∨ m * (h - t) = 1 - x) :
    xi x m = (1 - x) * h ^ 2 / 2 - m * (h ^ 3 / 3 - t * h ^ 2 / 2 + t ^ 3 / 6) := by
  let f := fun v : ℝ => max (1 - (x + m * max (v - t) 0)) 0 * v
  have hi : ∀ a b, IntervalIntegrable f volume a b :=
    fun _ _ => Continuous.intervalIntegrable (by unfold f; fun_prop) _ _
  have h₁ : (∫ v in (0 : ℝ)..t, f v) = ∫ v in (0 : ℝ)..t, (1 - x - 0 * (v - t)) * v := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht0]
    intro v hv
    have h0 : 0 ≤ 1 - x := (mul_nonneg hm.le (sub_nonneg.mpr hth)).trans hcap
    simp [f, max_eq_right (sub_nonpos.mpr hv.2), max_eq_left h0]
  have h₂ : (∫ v in t..h, f v) = ∫ v in t..h, (1 - x - m * (v - t)) * v := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hth]
    intro v hv
    have h0 := (mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2 t) hm.le).trans hcap
    unfold f
    rw [max_eq_left (sub_nonneg.mpr hv.1), max_eq_left (by linarith : 0 ≤ 1 - (x + m * (v - t)))]
    ring
  have h₃ : (∫ v in h..1, f v) = 0 := by
    rcases hend with rfl | hend
    · simp
    trans (∫ _ : ℝ in h..1, (0 : ℝ))
    swap
    · simp
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hh]
    intro v hv
    have h0 := mul_le_mul_of_nonneg_left (sub_le_sub_right hv.1 t) hm.le
    unfold f
    rw [max_eq_left (sub_nonneg.mpr (hth.trans hv.1)),
      max_eq_right (by linarith : 1 - (x + m * (v - t)) ≤ 0), zero_mul]
  rw [xi_slice hm hx ht]
  change (∫ v in (0 : ℝ)..1, f v) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 h) (hi h 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t h), h₁, h₂, h₃,
    moment, moment]
  ring

-- A rational parameter for the square-root branch, also used beyond the join.
private def xx (m q : ℝ) := m * q^2 / (2 * (1 + 2*q))
private def tt (q : ℝ) := (1 + q) / (1 + 2*q)
private def pp (m q : ℝ) := 2 * xx m q * tt q
private def ff (m q : ℝ) := (1 - xx m q) / 2 -
    m * (1/3 - tt q / 2 + tt q ^ 3 / 6) + xx m q * tt q ^ 2
private def tc (m x : ℝ) := (1 / (1 + x)) * (1 - (1 / (2 * m)) * (1 - x) ^ 2)
private def fc (m x : ℝ) := (1+x) * tc m x ^ 2 / 2 +
    (1-x)^2 * tc m x / (2*m) + (1-x)^3 / (6*m^2)

private lemma param {x m : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    ∃ q : ℝ, 0 ≤ q ∧ x = xx m q := by
  let s := Real.sqrt (2*x*(2*x+m))
  have hs : s^2 = 2*x*(2*x+m) := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨(2*x+s)/m, by positivity, ?_⟩
  unfold xx
  rw [eq_div_iff (by positivity)]
  field_simp
  nlinarith only [hs]

private lemma xpos {m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q) : 0 ≤ xx m q := by
  unfold xx
  positivity

private lemma tt_bounds {q : ℝ} (hq : 0 ≤ q) : 0 ≤ tt q ∧ tt q ≤ 1 := by
  unfold tt
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

private lemma sqrt_param {m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q) :
    Real.sqrt (2 * xx m q * (2 * xx m q + m)) = 2 * xx m q + m * (1 - tt q) := by
  have hn := sub_nonneg.mpr (tt_bounds hq).2
  have hx := xpos hm hq
  refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
  unfold xx tt
  field_simp
  ring

private lemma xt_pos (m : ℝ) : 0 < xtilde m := by
  have h := Real.sq_sqrt (show 0 ≤ (m-1)^2 + 3 by positivity)
  have h' := Real.sqrt_nonneg ((m-1)^2 + 3)
  unfold xtilde
  nlinarith

private lemma xt_eq (m : ℝ) : 3 * xtilde m ^ 2 + 2*(m-1)*xtilde m = 1 := by
  unfold xtilde
  nlinarith only [Real.sq_sqrt (show 0 ≤ (m-1)^2 + 3 by positivity)]

private lemma xt_iff {m x : ℝ} (hx : 0 ≤ x) :
    x ≤ xtilde m ↔ 3*x^2 + 2*(m-1)*x ≤ 1 := by
  have ht := xt_pos m
  have hd : 0 < 3 * xtilde m + 2*(m-1) := by
    by_contra! h
    nlinarith [xt_eq m, mul_nonpos_of_nonneg_of_nonpos ht.le h]
  have hh : 0 < 3*x + (3*xtilde m + 2*(m-1)) := by positivity
  rw [← mul_le_mul_iff_left₀ hh]
  constructor <;> intro h <;> nlinarith only [h, xt_eq m]

private lemma join_iff {m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q) :
    xx m q ≤ xtilde m ↔ m * (1 - tt q) ≤ 1 - xx m q := by
  have hx := xpos hm hq
  rw [xt_iff hx]
  have hb := Real.sq_sqrt (show 0 ≤ 2 * xx m q * (2 * xx m q + m) by positivity)
  rw [sqrt_param hm hq] at hb
  have hp := mul_nonneg hm.le (sub_nonneg.mpr (tt_bounds hq).2)
  constructor
  · intro h
    by_contra! h'
    nlinarith only [hb, h, pow_lt_pow_left₀
      (by linarith : 1 + xx m q < 2*xx m q + m*(1-tt q)) (by positivity) (by decide : 2 ≠ 0)]
  · intro h
    nlinarith only [hb, pow_le_pow_left₀ (by positivity : 0 ≤ 2*xx m q + m*(1-tt q))
      (by linarith : 2*xx m q + m*(1-tt q) ≤ 1 + xx m q) 2]

private lemma theta_low {m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q) (hl : xx m q ≤ xtilde m) :
    thetaBar (xx m q) m = tt q := by
  rw [thetaBar, if_pos hl, sqrt_param hm hq]
  field_simp
  ring

private lemma phi_low {m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q) (hl : xx m q ≤ xtilde m) :
    phi (xx m q) m = ff m q := by
  have ht := theta_low hm hq hl
  obtain ⟨ht₀, ht₁⟩ := tt_bounds hq
  rw [phi, psi, ht, xi_formula hm (xpos hm hq) ht ht₀ ht₁ le_rfl
    ((join_iff hm hq).mp hl) (Or.inl rfl)]
  unfold ff
  ring

private lemma cap_gap {m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q) :
    2*m*(1+xx m q)*(tt q - tc m (xx m q)) =
      (m*(1-tt q) - (1-xx m q))^2 := by
  have hx := xpos hm hq
  unfold tc
  field_simp
  unfold xx tt
  field_simp
  ring

private lemma psi_le {m q : ℝ} (hm : 0 < m) (hq : 0 ≤ q) : psi (xx m q) m ≤ pp m q := by
  have hx := xpos hm hq
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 * xx m q)
  by_cases hl : xx m q ≤ xtilde m
  · exact (theta_low hm hq hl).le
  rw [thetaBar, if_neg hl]
  change tc m (xx m q) ≤ tt q
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*m*(1+xx m q))
  rw [cap_gap hm hq]
  exact sq_nonneg _

private lemma theta_high {m x : ℝ} (hm : 0 < m) (hh : xtilde m ≤ x) :
    thetaBar x m = tc m x := by
  rcases hh.eq_or_lt with he | hl
  · have hx := (xt_pos m).le.trans hh
    obtain ⟨q, hq, rfl⟩ := param hm hx
    have hc := Real.sq_sqrt (show 0 ≤ 2 * xx m q * (2 * xx m q + m) by positivity)
    rw [sqrt_param hm hq] at hc
    have hz := xt_eq m
    rw [he] at hz
    have hp := mul_nonneg hm.le (sub_nonneg.mpr (tt_bounds hq).2)
    have hsum : 2 * xx m q + m * (1 - tt q) = 1 + xx m q := by
      nlinarith only [hc, hz, hx, hp]
    rw [theta_low hm hq he.symm.le]
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show 2*m*(1+xx m q)*(tt q - tc m (xx m q)) = 0 by
      rw [cap_gap hm hq, show m*(1-tt q) - (1-xx m q) = 0 by linarith, zero_pow (by decide : 2 ≠ 0)])).resolve_left
    positivity
  · rw [thetaBar, if_neg hl.not_ge]
    rfl

private lemma high_cond {m x : ℝ} (hh : xtilde m ≤ x) :
    4*(1-x) - 3*(1-x)^2 ≤ 2*m*x := by
  rcases hh.eq_or_lt with rfl | hl
  · nlinarith only [xt_eq m]
  · have hx := (xt_pos m).le.trans hl.le
    have := mt (xt_iff hx).mpr hl.not_ge
    linarith

private lemma phi_high {m x : ℝ} (hm : 0 < m) (hh : xtilde m ≤ x) (hx : x ≤ 1) :
    phi x m = fc m x := by
  have hx0 := (xt_pos m).le.trans hh
  have hy := sub_nonneg.mpr hx
  have hc := high_cond hh
  have h₁ : (1-x)^2 ≤ 2*m := by nlinarith [mul_le_mul_of_nonneg_left hx hm.le]
  have ht : 0 ≤ tc m x := by
    unfold tc
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    field_simp
    exact h₁
  have hd : 0 ≤ (1-x)/m := by positivity
  have hh₁ : tc m x + (1-x)/m ≤ 1 := by
    unfold tc
    field_simp
    linarith only [hc]
  have he : m * (tc m x + (1-x)/m - tc m x) = 1-x := by field_simp; ring
  rw [phi, psi, theta_high hm hh, xi_formula hm hx0 (theta_high hm hh) ht
    (le_add_of_nonneg_right hd) hh₁ he.le (Or.inr he)]
  unfold fc
  field_simp
  ring

-- On the upper branch use y = 1 - x and scale B's payoff by 24m.
private def bc (m a y : ℝ) :=
  (12*m^2 + (24*a+12)*m*y + (24*a+12-24*m)*y^2 -
    (24*a+28)*y^3 + 17*y^4) / (2-y)

private def dc (m a y : ℝ) :=
  24*(a-1/4)*(2*m + y*(4-7*y+2*y^2)) +
  (m-(2*y+y^2/2))*(12*(m-(2*y+y^2/2))+36*(y-2/3)^2+20) +
  12*y*(12-29*y+19*y^2-3*y^3)

private lemma bc_deriv {m a y : ℝ} (hy : y ≤ 17/25) :
    HasDerivAt (bc m a) (dc m a y / (2-y)^2) y := by
  have H := hasDerivAt_id' y
  have hd : 2-y ≠ 0 := by linarith
  convert! (((((hasDerivAt_const y (12*m^2)).add (H.const_mul ((24*a+12)*m))).add
    ((H.pow 2).const_mul (24*a+12-24*m))).sub
    ((H.pow 3).const_mul (24*a+28))).add ((H.pow 4).const_mul 17)).div
    ((hasDerivAt_const y (2 : ℝ)).sub H) hd using 1
  all_goals first | rfl | (simp [dc]; ring)

private lemma dc_nonneg {m a y : ℝ} (hm : 0 < m) (ha : 1/4 ≤ a)
    (hy : 0 ≤ y) (hy' : y ≤ 17/25) (hd : 2*y+y^2/2 ≤ m) : 0 ≤ dc m a y := by
  have h := sub_nonneg.mpr hy'
  have ha' := sub_nonneg.mpr ha
  have hd' := sub_nonneg.mpr hd
  have h₁ : 0 ≤ 4-7*y+2*y^2 := by
    rw [show 4-7*y+2*y^2 = 0.1648 + 4.28*(17/25-y) + 2*(17/25-y)^2 by ring]
    positivity
  have h₂ : 0 ≤ 12-29*y+19*y^2-3*y^3 := by
    rw [show 12-29*y+19*y^2-3*y^3 =
      0.122304+7.3216*(17/25-y)+12.88*(17/25-y)^2+3*(17/25-y)^3 by ring]
    positivity
  unfold dc
  positivity

private lemma bc_mono {m a w : ℝ} (hm : 0 < m) (hm' : m ≤ 201/100) (ha : 1/4 ≤ a)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hc : 4*w-3*w^2 ≤ 2*m*(1-w)) :
    MonotoneOn (bc m a) (Icc 0 w) := by
  have hw₂ : w ≤ 17/25 := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right hm' (sub_nonneg.mpr hw'),
      mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hw')]
  have hd : 2*w + w^2/2 ≤ m := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 2*(1-w))
    nlinarith only [hc, pow_nonneg hw 3]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => dc m a y / (2-y)^2)
    (convex_Icc _ _) (fun y hy => (bc_deriv (m := m) (a := a) (hy.2.trans hw₂)).continuousAt.continuousWithinAt)
    (fun y hy => (bc_deriv ((interior_subset hy).2.trans hw₂)).hasDerivWithinAt) ?_
  intro y hy
  obtain ⟨hy₀, hy₁⟩ := (show y ∈ Icc 0 w from interior_subset hy)
  exact div_nonneg (dc_nonneg hm ha hy₀ (hy₁.trans hw₂)
    (by nlinarith only [hd, hy₁, pow_le_pow_left₀ hy₀ hy₁ 2])) (sq_nonneg _)

private def bp (m a x : ℝ) := (1 - psi x m) * (a - 1/2 + x) + m * phi x m

private lemma bc_eq {m a x : ℝ} (hm : 0 < m) (hh : xtilde m ≤ x) (hx : x ≤ 1) :
    24*m * bp m a x = bc m a (1-x) := by
  have h := (xt_pos m).trans_le hh
  rw [bp, phi_high hm hh hx, psi, theta_high hm hh]
  unfold fc tc bc
  rw [show 2-(1-x) = 1+x by ring]
  field_simp
  ring

private lemma bp_le {m a x : ℝ} (hm : 0 < m) (hm' : m ≤ 201/100) (ha : 1/4 ≤ a)
    (hh : xtilde m ≤ x) (hx : x ≤ 1) : bp m a x ≤ bp m a (xtilde m) := by
  have ht := xt_pos m
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 24*m)
  rw [bc_eq hm hh hx, bc_eq hm le_rfl (hh.trans hx)]
  apply bc_mono hm hm' ha (sub_nonneg.mpr (hh.trans hx)) (by linarith)
    (by simpa using high_cond (le_refl (xtilde m)))
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, le_rfl⟩
  · linarith

private def up (q : ℝ) := 4+9*q+6*q^2
private def vp (q : ℝ) := 1+4*q+10*q^2+13*q^3+6*q^4
private def ep (q : ℝ) := 2+3*q+2*q^2
private def mm (q : ℝ) := (1+2*q)*up q / vp q
private def aa (q : ℝ) := up q * q^2 * (1+q)^2 / (vp q * ep q)

private lemma choose_q {m : ℝ} (hm : 0 < m) (hm' : m ≤ 201/100) :
    ∃ q : ℝ, 3/4 ≤ q ∧ m = mm q := by
  let f := fun z : ℝ => m * vp z - (1+2*z)*up z
  let r := 4/m
  have hr : 0 < r := by unfold r; positivity
  have hr' : m*r = 4 := by unfold r; field_simp
  have hlo : f (3/4) ≤ 0 := by unfold f up vp; linarith
  have hhi : 0 ≤ f r := by
    apply nonneg_of_mul_nonneg_left _ hr
    rw [show f r * r = m*r*vp r - (1+2*r)*up r*r by unfold f; ring, hr']
    rw [show 4*vp r - (1+2*r)*up r*r = 4+12*r+23*r^2+28*r^3+12*r^4 by unfold vp up; ring]
    positivity
  have hle : 3/4 ≤ r := by unfold r; rw [le_div_iff₀ hm]; linarith
  obtain ⟨q, hq, hf⟩ := intermediate_value_Icc hle
    (show ContinuousOn f (Icc (3/4) r) by unfold f vp up; fun_prop) (show (0 : ℝ) ∈ Icc _ _ from ⟨hlo,hhi⟩)
  have hq0 : 0 < q := by linarith [hq.1]
  refine ⟨q, hq.1, (eq_div_iff (show vp q ≠ 0 by unfold vp; positivity)).mpr ?_⟩
  exact sub_eq_zero.mp hf

private lemma mm_pos {q : ℝ} (hq : 0 ≤ q) : 0 < mm q := by
  unfold mm up vp
  positivity

private lemma aa_lo {q : ℝ} (hq : 3/4 ≤ q) : 1/4 ≤ aa q := by
  have hq0 : 0 < q := by linarith
  have ht : 0 ≤ q - 3/4 := by linarith
  unfold aa
  rw [le_div_iff₀ (by unfold vp ep; positivity), ← sub_nonneg]
  rw [show up q * q^2 * (1+q)^2 - 1/4*(vp q*ep q) =
      (24220 + 484576*(q-3/4) + 1454400*(q-3/4)^2 + 1856512*(q-3/4)^3 +
       1197056*(q-3/4)^4 + 385024*(q-3/4)^5 + 49152*(q-3/4)^6) / 16384 by
      unfold up vp ep; ring]
  positivity

private lemma aa_hi {q : ℝ} (hq : 0 ≤ q) : aa q ≤ 1/2 := by
  unfold aa
  rw [div_le_iff₀ (by unfold vp ep; positivity), ← sub_nonneg]
  rw [show 1/2*(vp q*ep q) - up q * q^2 * (1+q)^2 =
      (2+11*q+26*q^2+30*q^3+15*q^4+2*q^5)/2 by unfold up vp ep; ring]
  positivity

private lemma xx_hi {q : ℝ} (hq : 0 ≤ q) : xx (mm q) q ≤ 1/2 := by
  have hv : 0 < vp q := by unfold vp; positivity
  unfold xx mm
  field_simp
  unfold up vp
  linarith only [show 0 ≤ 1+4*q+6*q^2+4*q^3 by positivity]

private lemma eq_low {q : ℝ} (hq : 3/4 ≤ q) : xx (mm q) q ≤ xtilde (mm q) := by
  have hq0 : 0 ≤ q := by linarith
  have hv : 0 < vp q := by unfold vp; positivity
  rw [join_iff (mm_pos hq0) hq0]
  unfold xx tt mm
  field_simp
  unfold vp up
  linarith only [show 0 ≤ 2 + q^2 * (5*q-2) + 6*q^4 from
    add_nonneg (add_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (by linarith))) (by positivity)]

-- Each firm's gain relative to a deviation has a double zero at u = q.
private def na (m a x u : ℝ) :=
  (2*a + 2*x - m*u^2/(1+2*u))*u^2*(1+u)/(1+2*u)^2

private def nb (m a u : ℝ) :=
  6*((1-2*a)*(1+u)+1+2*u)*u^2/(1+2*u)^2 - m*u^2*(3+10*u+12*u^2+6*u^3)/(1+2*u)^3

private lemma na_eq {m a x u : ℝ} (hu : 0 ≤ u) :
    (a+x-xx m u)*pp m u = m/2 * na m a x u := by
  unfold pp xx tt na
  field_simp

private lemma nb_eq {m a u : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hl : xx m u ≤ xtilde m) :
    bp m a (xx m u) = a - 1/2 + m/2 + m/12 * nb m a u := by
  rw [bp, phi_low hm hu hl, psi, theta_low hm hu hl]
  unfold ff xx tt nb
  field_simp
  ring

private def qa (q u : ℝ) :=
  q^2*(8+42*q+90*q^2+98*q^3+54*q^4+12*q^5) +
  u*q*(16+132*q+432*q^2+736*q^3+696*q^4+348*q^5+72*q^6) +
  u^2*(8+94*q+447*q^2+1132*q^3+1670*q^4+1452*q^5+696*q^6+144*q^7) +
  u^3*(8+78*q+323*q^2+742*q^3+1032*q^4+880*q^5+432*q^6+96*q^7)

private def qb (q u : ℝ) :=
  q*((21*q-2)+142*q^2+324*q^3+384*q^4+252*q^5+72*q^6) +
  u*((30*q-4)+410*q^2+1500*q^3+2712*q^4+2808*q^5+1656*q^6+432*q^7) +
  u^2*(24+348*q+1812*q^2+4788*q^3+7308*q^4+6744*q^5+3600*q^6+864*q^7) +
  u^3*(48+468*q+1938*q^2+4452*q^3+6192*q^4+5280*q^5+2592*q^6+576*q^7)

private lemma na_le {q u : ℝ} (hq : 0 ≤ q) (hu : 0 ≤ u) :
    na (mm q) (aa q) (xx (mm q) q) u ≤ na (mm q) (aa q) (xx (mm q) q) q := by
  have hv : 0 < vp q := by unfold vp; positivity
  have he : 0 < ep q := by unfold ep; positivity
  rw [← sub_nonneg]
  suffices na (mm q) (aa q) (xx (mm q) q) q - na (mm q) (aa q) (xx (mm q) q) u =
      (u-q)^2 * qa q u / (vp q * ep q * (1+2*q)^2 * (1+2*u)^3) by
    rw [this]
    unfold qa
    positivity
  unfold na xx mm aa
  field_simp
  unfold ep up qa
  ring

private lemma nb_le {q u : ℝ} (hq : 3/4 ≤ q) (hu : 0 ≤ u) :
    nb (mm q) (aa q) u ≤ nb (mm q) (aa q) q := by
  have hq₀ : 0 ≤ q := by linarith
  have hv : 0 < vp q := by unfold vp; positivity
  have he : 0 < ep q := by unfold ep; positivity
  rw [← sub_nonneg]
  suffices nb (mm q) (aa q) q - nb (mm q) (aa q) u =
      (u-q)^2 * qb q u / (vp q * ep q * (1+2*q)^2 * (1+2*u)^3) by
    rw [this]
    have h₁ : 0 ≤ 21*q-2 := by linarith
    have h₂ : 0 ≤ 30*q-4 := by linarith
    unfold qb
    positivity
  unfold nb mm aa
  field_simp
  unfold vp ep up qb
  ring

private lemma a_bound {q y : ℝ} (hq : 3/4 ≤ q) (hy : 0 ≤ y)
    (hprice : 0 ≤ aa q + xx (mm q) q - y) :
    (aa q + xx (mm q) q - y) * psi y (mm q) ≤ aa q * psi (xx (mm q) q) (mm q) := by
  have hq₀ : 0 ≤ q := by linarith
  have hm := mm_pos hq₀
  obtain ⟨u, hu, rfl⟩ := param hm hy
  refine (mul_le_mul_of_nonneg_left (psi_le hm hu) hprice).trans ?_
  rw [na_eq hu]
  refine (mul_le_mul_of_nonneg_left (na_le hq₀ hu) (by positivity : 0 ≤ mm q / 2)).trans ?_
  rw [← na_eq hq₀, add_sub_cancel_right, psi, theta_low hm hq₀ (eq_low hq)]
  exact le_rfl

private lemma b_bound {q y : ℝ} (hq : 3/4 ≤ q) (hm' : mm q ≤ 201/100)
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    bp (mm q) (aa q) y ≤ bp (mm q) (aa q) (xx (mm q) q) := by
  have hq₀ : 0 ≤ q := by linarith
  have hm := mm_pos hq₀
  have low : ∀ z : ℝ, 0 ≤ z → z ≤ xtilde (mm q) →
      bp (mm q) (aa q) z ≤ bp (mm q) (aa q) (xx (mm q) q) := by
    intro z hz hz'
    obtain ⟨u, hu, rfl⟩ := param hm hz
    rw [nb_eq hm hu hz', nb_eq hm hq₀ (eq_low hq)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (nb_le hq hu) (by positivity)) _
  rcases le_total y (xtilde (mm q)) with hl | hl
  · exact low y hy hl
  exact (bp_le hm hm' (aa_lo hq) hl hy').trans (low _ (xt_pos _).le le_rfl)

private lemma piB_bound {m a b : ℝ} (hm : 0 < m) :
    piB m a b ≤ bp m a (Xbar a b) := by
  unfold piB bp Xbar
  rcases le_total (b-a+1/2) 0 with hl | hl
  · rw [max_eq_left ((min_le_left _ _).trans hl), psi]
    simp
    linarith
  rcases le_total (b-a+1/2) 1 with ht | ht
  · rw [min_eq_left ht, max_eq_right hl, show a - 1/2 + (b-a+1/2) = b by ring]
  have hx : xtilde m ≤ 1 := by
    by_contra! h
    linarith [(xt_iff (m := m) zero_le_one).mp h.le]
  have hψ : psi 1 m = 1 := by
    rw [psi, theta_high hm hx]
    norm_num [tc]
  rw [min_eq_right ht, max_eq_right zero_le_one, hψ]
  simp

private lemma best_a {q p : ℝ} (hq : 3/4 ≤ q) (hp : p ∈ SA) :
    piA (mm q) p (aa q - 1/2 + xx (mm q) q) ≤ aa q * psi (xx (mm q) q) (mm q) := by
  have hq₀ : 0 ≤ q := by linarith
  have hp₀ := hp.1
  have hy : aa q + xx (mm q) q - p ≤ 1 := by linarith [aa_hi hq₀, xx_hi hq₀]
  rw [piA, Xbar, show aa q - 1/2 + xx (mm q) q - p + 1/2 = aa q + xx (mm q) q - p by ring,
    min_eq_left hy]
  rcases le_total 0 (aa q + xx (mm q) q - p) with hl | hl
  · rw [max_eq_right hl]
    have h := a_bound hq hl (by linarith)
    rw [sub_sub_cancel] at h
    exact h
  rw [max_eq_left hl, psi, mul_zero (2 : ℝ), zero_mul, mul_zero]
  simpa [psi] using a_bound hq (y := 0) le_rfl
    (by linarith [aa_lo hq, xpos (mm_pos hq₀) hq₀])

private lemma interior_game {m : ℝ} (hm : 0 < m) (hm' : m ≤ 201/100) : HasInteriorPSNE m := by
  obtain ⟨q, hq, rfl⟩ := choose_q hm hm'
  have hq₀ : 0 < q := by linarith
  have hx : 0 < xx (mm q) q := by unfold xx; positivity
  have hx' := xx_hi hq₀.le
  have ha := aa_lo hq
  have ha' := aa_hi hq₀.le
  let b := aa q - 1/2 + xx (mm q) q
  have hb : Xbar (aa q) b = xx (mm q) q := by
    rw [Xbar, show b - aa q + 1/2 = xx (mm q) q by unfold b; ring,
      min_eq_left (by linarith), max_eq_right hx.le]
  refine ⟨aa q, b, ?_, by linarith, by unfold b; linarith, by unfold b; linarith⟩
  constructor
  · intro i
    fin_cases i
    · change aa q ∈ SA
      exact ⟨by linarith, by linarith⟩
    · change b ∈ SB
      unfold b
      exact ⟨by linarith, by linarith⟩
  intro i p hp
  fin_cases i
  · simp at hp ⊢
    exact (best_a hq hp).trans (by rw [piA, hb])
  · simp at hp ⊢
    have hx₀ : 0 ≤ Xbar (aa q) p := le_max_left _ _
    have hx₁ : Xbar (aa q) p ≤ 1 := max_le zero_le_one (min_le_right _ _)
    refine (piB_bound hm).trans ((b_bound hq hm' hx₀ hx₁).trans ?_)
    rw [piB, hb]
    exact le_rfl

private lemma root_lt {x : ℝ} (hx : 0 < x) (hx' : x < 1/2) (hn : N x 2 = 0) : x < 1/4 := by
  have hs : Real.sqrt (2*x*(2*x+2)) < 2*x+1 :=
    (Real.sqrt_lt' (by positivity)).mpr (by nlinarith)
  have h := mul_lt_mul_of_pos_right hs (by linarith : 0 < 1-2*x)
  unfold N at hn
  by_contra! hg
  nlinarith only [hn, h, hg, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) hg 2]

private lemma xt_two : xtilde 2 = 1/3 := by
  have h : Real.sqrt (((2 : ℝ)-1)^2+3) = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [xtilde, h]
  norm_num

private lemma dx_two {x : ℝ} (hx : 0 < x) (hx' : x < 1/4) :
    psix x 2 = (2*x+2-Real.sqrt (2*x*(2*x+2))) +
      x*(2 - (4*x+2)/Real.sqrt (2*x*(2*x+2))) := by
  have H := hasDerivAt_id' x
  have hg : HasDerivAt (fun v : ℝ => 2*v*(2*v+2)) (8*x+4) x := by
    convert! (H.const_mul 2).mul ((H.const_mul 2).add_const 2) using 1
    ring
  have hs : HasDerivAt (fun v : ℝ => Real.sqrt (2*v*(2*v+2)))
      ((4*x+2)/Real.sqrt (2*x*(2*x+2))) x := by
    convert! hg.sqrt (by dsimp; positivity) using 1
    ring
  rw [psix, if_neg hx.ne']
  apply HasDerivAt.deriv
  have h : HasDerivAt (fun v : ℝ => v*(2*v+2-Real.sqrt (2*v*(2*v+2))))
      ((2*x+2-Real.sqrt (2*x*(2*x+2))) + x*(2 - (4*x+2)/Real.sqrt (2*x*(2*x+2)))) x := by
    convert! H.mul (((H.const_mul 2).add_const 2).sub hs) using 1
    simp
  apply h.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds (show x < xtilde 2 by rw [xt_two]; linarith)] with v hv
  rw [psi, thetaBar, if_pos (le_of_lt hv)]
  ring

private lemma z_bound {x : ℝ} (hx : 0 < x) (hx' : x < 1/4) : Z x 2 ≤ 7*x/6 := by
  let s := Real.sqrt (2*x*(2*x+2))
  have hs : 0 < s := by unfold s; positivity
  have hs₂ : s^2 = 2*x*(2*x+2) := Real.sq_sqrt (by positivity)
  have hl : 0 < 2*x+2-s := by nlinarith
  have hsq : (32*x^2+18*x)^2 < ((16*x+2)*s)^2 := by
    rw [mul_pow, hs₂]
    have hq : 0 < 32*x^2-13*x+4 := by nlinarith [sq_nonneg (64*x-13)]
    nlinarith only [mul_pos hx hq]
  have hk : 32*x^2+18*x < (16*x+2)*s :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hd : 6*(2*x+2-s) < 7*psix x 2 := by
    rw [dx_two hx hx']
    change 6*(2*x+2-s) < 7*((2*x+2-s)+x*(2-(4*x+2)/s))
    field_simp
    linarith only [hs₂, hk]
  have hp : 0 < psix x 2 := by linarith
  rw [Z, div_le_iff₀ hp, psi, thetaBar, if_pos (show x ≤ xtilde 2 by rw [xt_two]; linarith)]
  change 2*x*(1/2*(2*x+2-s)) ≤ 7*x/6 * psix x 2
  nlinarith only [mul_pos hx (sub_pos.mpr hd)]

theorem solution :
    InInteriorRegime 2 ∧ ∀ x : ℝ, 0 < x → x < 1 / 2 → N x 2 = 0 → 0 < Gam x 2 := by
  refine ⟨⟨201/100, by norm_num, fun _ h => interior_game h.1 h.2⟩, ?_⟩
  intro x hx hx' hn
  have hu := root_lt hx hx' hn
  have hz := z_bound hx hu
  unfold Gam
  nlinarith only [hz, hu, sq_nonneg (x - 1/4), mul_nonneg hx.le (sq_nonneg (1-thetaBar x 2))]
