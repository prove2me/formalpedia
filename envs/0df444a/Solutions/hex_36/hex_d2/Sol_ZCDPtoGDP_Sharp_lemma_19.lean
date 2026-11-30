-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:25:39.158016+00:00
-- url     : https://prove2.me/submissions/a6b5f936-c555-4ed0-87a8-ef2eda932895

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_5c.hex_b3.Thm_ZCDPtoGDP_Sharp_lemma_17
import Theorems.hex_bf.hex_c5.Thm_ZCDPtoGDP_Sharp_lemma_18
import Theorems.hex_d4.hex_b8.Thm_ZCDPtoGDP_Sharp_Aux_g_facts
import Theorems.hex_32.hex_bb.Thm_ZCDPtoGDP_Sharp_Aux_phi_facts

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_L19
open ZCDPtoGDP.Sharp

lemma tanh_eq_sig (s : ℝ) : Real.tanh s = 2 * Real.sigmoid (2 * s) - 1 := by
  rw [Real.tanh_eq, Real.sigmoid_def]
  have h1 : Real.exp (-(2 * s)) = Real.exp (-s) * Real.exp (-s) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp s := Real.exp_pos s
  have hq : 0 < Real.exp (-s) := Real.exp_pos _
  rw [h1]
  have hd1 : Real.exp s + Real.exp (-s) ≠ 0 := by positivity
  have hd2 : 1 + Real.exp (-s) * Real.exp (-s) ≠ 0 := by positivity
  rw [div_eq_iff hd1]
  field_simp
  linear_combination (2 * Real.exp (-s)) * h2

lemma tanh_strictMono : StrictMono Real.tanh := by
  intro x y h
  rw [tanh_eq_sig, tanh_eq_sig]
  have := Real.sigmoid_strictMono (show 2 * x < 2 * y by linarith)
  linarith

lemma tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  have := tanh_strictMono hx; rwa [Real.tanh_zero] at this

lemma tanh_neg' {x : ℝ} (hx : x < 0) : Real.tanh x < 0 := by
  have := tanh_strictMono hx; rwa [Real.tanh_zero] at this

lemma continuous_tanh : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
    funext x; exact Real.tanh_eq_sinh_div_cosh x
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

lemma hFun_hasDeriv (s : ℝ) : HasDerivAt hFun (Real.tanh (s / 2) / 2) s := by
  have hc : 0 < Real.cosh (s / 2) := Real.cosh_pos _
  have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) s := by
    simpa using (hasDerivAt_id s).div_const 2
  have h2 : HasDerivAt (fun s : ℝ => Real.cosh (s / 2)) (Real.sinh (s / 2) * (1 / 2)) s := by
    have := (Real.hasDerivAt_cosh (s / 2)).comp s h1
    exact this
  have h3 := h2.log hc.ne'
  have e : (fun s : ℝ => Real.log (Real.cosh (s / 2))) = hFun := rfl
  rw [e] at h3
  convert h3 using 1
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp

lemma hFun_neg (s : ℝ) : hFun (-s) = hFun s := by
  unfold hFun; rw [neg_div, Real.cosh_neg]

lemma hFun_abs (s : ℝ) : hFun |s| = hFun s := by
  rcases abs_choice s with h | h <;> rw [h]; exact hFun_neg s

lemma tanh_div_pos {u : ℝ} (hu : u ≠ 0) : 0 < Real.tanh (u / 2) / u := by
  rcases lt_or_gt_of_ne hu with h | h
  · exact div_pos_of_neg_of_neg (tanh_neg' (by linarith)) h
  · exact div_pos (tanh_pos (by linarith)) h

lemma wFun_pos (u : ℝ) : 0 < wFun u := by
  unfold wFun; split_ifs with h
  · positivity
  · exact Real.sqrt_pos.2 (tanh_div_pos h)

lemma hd_eq (u : ℝ) : Real.tanh (u / 2) / 2 = u * wFun u ^ 2 / 2 := by
  unfold wFun; split_ifs with h
  · subst h; simp
  · rw [Real.sq_sqrt (tanh_div_pos h).le]; field_simp

lemma uw_lt {x y : ℝ} (h : |x| < y) : x * wFun x < y * wFun y := by
  have hy : 0 < y := lt_of_le_of_lt (abs_nonneg x) h
  have hwx := wFun_pos x
  have hwy := wFun_pos y
  rcases le_or_gt x 0 with hx | hx
  · nlinarith [mul_pos hy hwy, mul_nonpos_of_nonpos_of_nonneg hx hwx.le]
  · have hxy : x < y := lt_of_le_of_lt (le_abs_self x) h
    have ex : Real.tanh (x / 2) = x * wFun x ^ 2 := by linarith [hd_eq x]
    have ey : Real.tanh (y / 2) = y * wFun y ^ 2 := by linarith [hd_eq y]
    have t1 : Real.tanh (x / 2) < Real.tanh (y / 2) := tanh_strictMono (by linarith)
    have t0 : 0 < Real.tanh (x / 2) := tanh_pos (by linarith)
    have sq : (x * wFun x) ^ 2 < (y * wFun y) ^ 2 := by
      have : (x * wFun x) ^ 2 = x * Real.tanh (x / 2) := by rw [ex]; ring
      have h2 : (y * wFun y) ^ 2 = y * Real.tanh (y / 2) := by rw [ey]; ring
      rw [this, h2]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) sq

lemma slope_strict {z y : ℝ} (hzy : z < y) :
    Real.tanh (z / 2) / 2 < (hFun y - hFun z) / (y - z) ∧
      (hFun y - hFun z) / (y - z) < Real.tanh (y / 2) / 2 := by
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope hFun (fun s => Real.tanh (s / 2) / 2) hzy
    (fun s _ => (hFun_hasDeriv s).continuousAt.continuousWithinAt)
    (fun s _ => hFun_hasDeriv s)
  rw [← heq]
  have a1 := tanh_strictMono (show z / 2 < ξ / 2 by linarith [hξ.1])
  have a2 := tanh_strictMono (show ξ / 2 < y / 2 by linarith [hξ.2])
  constructor <;> linarith

lemma D_pos {x y : ℝ} (hxy : |x| < y) :
    0 < 2 * y * (hFun y - hFun x) + (y ^ 2 - x ^ 2) * (Real.tanh (x / 2) / 2) := by
  have hy : 0 < y := lt_of_le_of_lt (abs_nonneg x) hxy
  have hB : 0 < y ^ 2 - x ^ 2 := by
    have : |x| ^ 2 < y ^ 2 := by nlinarith [abs_nonneg x]
    rw [sq_abs] at this; linarith
  obtain ⟨s1, -⟩ := slope_strict hxy
  rw [hFun_abs] at s1
  have hpos : 0 < y - |x| := by linarith
  rw [lt_div_iff₀ hpos] at s1
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at s1 hpos
    have t0 : 0 ≤ Real.tanh (x / 2) := by
      rcases hx.lt_or_eq with h | h
      · exact (tanh_pos (by linarith)).le
      · rw [← h]; simp
    have : 0 < hFun y - hFun x := by nlinarith
    nlinarith
  · rw [abs_of_neg hx] at s1 hpos
    have t0 : 0 < Real.tanh (-x / 2) := tanh_pos (by linarith)
    have e : Real.tanh (x / 2) = - Real.tanh (-x / 2) := by
      rw [← Real.tanh_neg]; ring_nf
    rw [e]
    nlinarith [mul_pos (mul_pos hpos hpos) t0]

lemma key {x y r : ℝ} (hxy : |x| < y) (hr : r ≤ wFun y / wFun x) :
    r * (2 * y * (hFun y - hFun x) + (y ^ 2 - x ^ 2) * (Real.tanh (x / 2) / 2)) ≤
      2 * x * (hFun y - hFun x) + (y ^ 2 - x ^ 2) * (Real.tanh (y / 2) / 2) := by
  have hD := D_pos hxy
  have h18 := ZCDPtoGDP.Sharp.lemma_18 x y hxy
  have hwx := wFun_pos x
  have hwy := wFun_pos y
  have huw := uw_lt hxy
  set D := 2 * y * (hFun y - hFun x) + (y ^ 2 - x ^ 2) * (Real.tanh (x / 2) / 2) with hDdef
  set N := 2 * x * (hFun y - hFun x) + (y ^ 2 - x ^ 2) * (Real.tanh (y / 2) / 2) with hNdef
  have expand : N * wFun x - D * wFun y =
      (y * wFun y - x * wFun x) *
        ((y ^ 2 - x ^ 2) * wFun x * wFun y - 4 * (hFun y - hFun x)) / 2 := by
    rw [hNdef, hDdef, hd_eq x, hd_eq y]; ring
  have hnn : 0 ≤ N * wFun x - D * wFun y := by
    rw [expand]
    apply div_nonneg _ (by norm_num)
    exact mul_nonneg (by linarith) (by linarith)
  calc r * D ≤ (wFun y / wFun x) * D := mul_le_mul_of_nonneg_right hr hD.le
    _ = D * wFun y / wFun x := by ring
    _ ≤ N := by rw [div_le_iff₀ hwx]; linarith

noncomputable def ginv (z : ℝ) : ℝ := Real.log (stdNormalCDF z / (1 - stdNormalCDF z))

lemma main (c d a : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (ha : 0 < a)
    (hsep : gFun (c + d) - gFun (c - d) = 2 * gFun a) : kBound 0 a ≤ kBound c d := by
  obtain ⟨g0, godd, gmono, gcont, -, gder, ginvR, -⟩ := ZCDPtoGDP.Sharp.Aux.g_facts
  obtain ⟨Phid, -, Phi01, -⟩ := ZCDPtoGDP.Sharp.Aux.phi_facts
  obtain ⟨-, -, l17⟩ := ZCDPtoGDP.Sharp.lemma_17
  set m := 2 * gFun a with hm
  set X : ℝ → ℝ := fun y => ginv (gFun y - m) with hXdef
  have gX : ∀ y, gFun (X y) = gFun y - m := fun y => ginvR _
  have hga : 0 < gFun a := by rw [← g0]; exact gmono ha
  have hXa : X a = -a := gmono.injective (by rw [gX, godd]; linarith)
  have Xmono : StrictMono X := by
    intro y1 y2 h
    by_contra hh
    push Not at hh
    have h1 := gmono.monotone hh
    rw [gX, gX] at h1
    have h2 := gmono h
    linarith
  have hXcd : X (c + d) = c - d := gmono.injective (by rw [gX]; linarith)
  have hPc : Continuous stdNormalCDF :=
    continuous_iff_continuousAt.2 fun x => (Phid x).continuousAt
  have ginv_cont : Continuous ginv := by
    have e : ginv = fun z => Real.log (stdNormalCDF z / (1 - stdNormalCDF z)) := rfl
    rw [e]
    exact Continuous.log (hPc.div (continuous_const.sub hPc)
      (fun x => by linarith [(Phi01 x).2]))
      (fun x => by
        have := Phi01 x
        exact (div_pos this.1 (by linarith)).ne')
  have Xcont : Continuous X := ginv_cont.comp (gcont.sub continuous_const)
  set G' : ℝ → ℝ := fun u => Real.sigmoid u * (1 - Real.sigmoid u) /
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(gFun u) ^ 2 / 2)) with hG'
  have G'pos : ∀ u, 0 < G' u := fun u => by
    have h1 := Real.sigmoid_pos u
    have h2 : 0 < 1 - Real.sigmoid u := by linarith [Real.sigmoid_lt_one u]
    have h3 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    simp only [hG']
    positivity
  have ginv_der : ∀ z, HasDerivAt ginv (G' (ginv z))⁻¹ z := fun z =>
    HasDerivAt.of_local_left_inverse ginv_cont.continuousAt (gder (ginv z)) (G'pos _).ne'
      (Eventually.of_forall fun w => ginvR w)
  have Xder : ∀ y, HasDerivAt X ((G' (X y))⁻¹ * G' y) y := fun y => by
    have := (ginv_der (gFun y - m)).comp y ((gder y).sub_const m)
    exact this
  have hdg : ∀ u, deriv gFun u = G' u := fun u => (gder u).deriv
  -- basic facts on the curve
  have hsum : ∀ y, a < y → 0 < y + X y := fun y hy => by
    have := Xmono hy; rw [hXa] at this; linarith
  have hdiff : ∀ y, X y < y := fun y => by
    have : gFun (X y) < gFun y := by rw [gX]; linarith
    exact gmono.lt_iff_lt.1 this
  have habs : ∀ y, a < y → |X y| < y := fun y hy => by
    rw [abs_lt]; constructor <;> linarith [hsum y hy, hdiff y]
  -- the function along the curve
  set Φf : ℝ → ℝ := fun y => kBound ((X y + y) / 2) ((y - X y) / 2) with hΦf
  set psi : ℝ → ℝ := fun y => (y - X y) / (y + X y) * (hFun y - hFun (X y)) with hpsi
  have Φpsi : ∀ y, a < y → Φf y = psi y := fun y hy => by
    have hs := hsum y hy
    simp only [hΦf, hpsi, kBound]
    rw [if_neg (by linarith)]
    have e1 : (X y + y) / 2 + (y - X y) / 2 = y := by ring
    have e2 : (X y + y) / 2 - (y - X y) / 2 = X y := by ring
    rw [e1, e2]
    congr 1
    have hne : y + X y ≠ 0 := hs.ne'
    have hne' : X y + y ≠ 0 := by linarith
    field_simp
    ring
  -- derivative of psi
  have psider : ∀ y, a < y → ∃ E, HasDerivAt psi E y ∧ 0 ≤ E := fun y hy => by
    have hs := hsum y hy
    set x := X y with hx
    set r := (G' x)⁻¹ * G' y with hr
    have hu : HasDerivAt (fun y => y - X y) (1 - r) y := (hasDerivAt_id y).sub (Xder y)
    have hv : HasDerivAt (fun y => y + X y) (1 + r) y := (hasDerivAt_id y).add (Xder y)
    have hL : HasDerivAt (fun y => hFun y - hFun (X y))
        (Real.tanh (y / 2) / 2 - Real.tanh (x / 2) / 2 * r) y :=
      (hFun_hasDeriv y).sub ((hFun_hasDeriv (X y)).comp y (Xder y))
    have hall := (hu.div hv hs.ne').mul hL
    refine ⟨_, hall, ?_⟩
    have hrle : r ≤ wFun y / wFun x := by
      have := l17 x y (habs y hy)
      rw [hdg, hdg] at this
      rw [hr]; rw [inv_mul_eq_div]; exact this
    have hk := key (habs y hy) hrle
    have hE : ((1 - r) * (y + x) - (y - x) * (1 + r)) / (y + x) ^ 2 * (hFun y - hFun x) +
        (y - x) / (y + x) * (Real.tanh (y / 2) / 2 - Real.tanh (x / 2) / 2 * r) =
        ((2 * x * (hFun y - hFun x) + (y ^ 2 - x ^ 2) * (Real.tanh (y / 2) / 2)) -
          r * (2 * y * (hFun y - hFun x) + (y ^ 2 - x ^ 2) * (Real.tanh (x / 2) / 2))) /
          (y + x) ^ 2 := by
      have hs' : y + x ≠ 0 := hs.ne'
      field_simp
      ring
    change 0 ≤ ((1 - r) * (y + x) - (y - x) * (1 + r)) / (y + x) ^ 2 * (hFun y - hFun x) +
        (y - x) / (y + x) * (Real.tanh (y / 2) / 2 - Real.tanh (x / 2) / 2 * r)
    rw [hE]
    exact div_nonneg (by linarith) (by positivity)
  have Φder : ∀ y, a < y → ∃ E, HasDerivAt Φf E y ∧ 0 ≤ E := fun y hy => by
    obtain ⟨E, hE, hE0⟩ := psider y hy
    refine ⟨E, hE.congr_of_eventuallyEq ?_, hE0⟩
    filter_upwards [lt_mem_nhds hy] with z hz
    exact Φpsi z hz
  -- value at a and right-continuity
  have Φa : Φf a = kBound 0 a := by
    simp only [hΦf]; rw [hXa]; congr 1 <;> ring
  have hdcont : Continuous (fun s : ℝ => Real.tanh (s / 2) / 2) :=
    (continuous_tanh.comp (continuous_id.div_const 2)).div_const 2
  have lim : Tendsto Φf (𝓝[>] a) (𝓝 (kBound 0 a)) := by
    have hk0 : kBound 0 a = (a - X a) * (Real.tanh (a / 2) / 2) := by
      rw [hXa]; unfold kBound; rw [if_pos rfl]; ring
    rw [hk0]
    set Q : ℝ → ℝ := fun y => (hFun y - hFun (-X y)) / (y - (-X y)) with hQ
    have hlow : Tendsto (fun y => Real.tanh (-X y / 2) / 2) (𝓝[>] a)
        (𝓝 (Real.tanh (a / 2) / 2)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun y => Real.tanh (-X y / 2) / 2) :=
        hdcont.comp Xcont.neg
      have h2 := this.tendsto a
      simp only [hXa, neg_neg] at h2
      exact h2
    have hup : Tendsto (fun y => Real.tanh (y / 2) / 2) (𝓝[>] a)
        (𝓝 (Real.tanh (a / 2) / 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (hdcont.tendsto a)
    have hQlim : Tendsto Q (𝓝[>] a) (𝓝 (Real.tanh (a / 2) / 2)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have h := slope_strict (show -X y < y by linarith [hsum y hy])
        exact h.1.le
      · filter_upwards [self_mem_nhdsWithin] with y hy
        have h := slope_strict (show -X y < y by linarith [hsum y hy])
        exact h.2.le
    have hlin : Tendsto (fun y => y - X y) (𝓝[>] a) (𝓝 (a - X a)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.sub Xcont).tendsto a)
    have hprod := hlin.mul hQlim
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : a < y := hy
    rw [Φpsi y hy']
    simp only [hpsi, hQ, hFun_neg]
    have hs := hsum y hy'
    rw [sub_neg_eq_add]
    field_simp
  have cwa : ContinuousWithinAt Φf (Set.Ici a) a := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    rw [ContinuousWithinAt, Φa]
    exact lim
  have contOn : ContinuousOn Φf (Set.Ici a) := by
    intro y hy
    rcases (show a ≤ y from hy).eq_or_lt with h | h
    · rw [← h]; exact cwa
    · obtain ⟨E, hE, -⟩ := Φder y h
      exact hE.continuousAt.continuousWithinAt
  have mono : MonotoneOn Φf (Set.Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici a) contOn
    · rw [interior_Ici]
      intro y hy
      obtain ⟨E, hE, -⟩ := Φder y hy
      exact hE.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro y hy
      obtain ⟨E, hE, hE0⟩ := Φder y hy
      rw [hE.deriv]; exact hE0
  have hacd : a ≤ c + d := by
    by_contra h
    push Not at h
    have := Xmono h
    rw [hXcd, hXa] at this
    linarith
  have hfin := mono ((le_refl a : a ∈ Set.Ici a)) (show c + d ∈ Set.Ici a from hacd) hacd
  rw [Φa] at hfin
  have Φcd : Φf (c + d) = kBound c d := by
    simp only [hΦf]; rw [hXcd]; congr 1 <;> ring
  rw [Φcd] at hfin
  exact hfin

end ZG_L19

theorem solution (c d a : ℝ) (hc : 0 ≤ c) (hd : 0 < d) (ha : 0 < a)
    (hsep : ZCDPtoGDP.Sharp.gFun (c + d) - ZCDPtoGDP.Sharp.gFun (c - d) =
      2 * ZCDPtoGDP.Sharp.gFun a) :
    ZCDPtoGDP.Sharp.kBound 0 a ≤ ZCDPtoGDP.Sharp.kBound c d ∧
      ZCDPtoGDP.Sharp.kBound 0 a = a * Real.tanh (a / 2) :=
  ⟨ZG_L19.main c d a hc hd ha hsep, by unfold ZCDPtoGDP.Sharp.kBound; rw [if_pos rfl]⟩
