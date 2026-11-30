-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_strip1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T03:17:46.245398+00:00
-- url     : https://prove2.me/submissions/5f4ca71e-ed00-4a92-90f0-7fb969e13953

import Theorems.hex_58.hex_6b.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p020
import Theorems.hex_b2.hex_19.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p012
import Theorems.hex_2e.hex_e2.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p071
import Theorems.hex_4e.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p025
import Theorems.hex_11.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p021
import Theorems.hex_61.hex_ce.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p051
import Theorems.hex_75.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p048
import Theorems.hex_18.hex_3c.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p062
import Theorems.hex_8b.hex_7d.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p082
import Theorems.hex_ab.hex_54.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p007
import Theorems.hex_68.hex_8b.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p035
import Theorems.hex_79.hex_6c.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p044
import Theorems.hex_1a.hex_e3.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p002
import Theorems.hex_c2.hex_60.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p073
import Theorems.hex_cd.hex_e3.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p024
import Theorems.hex_ad.hex_2c.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p052
import Theorems.hex_12.hex_be.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p013
import Theorems.hex_47.hex_bf.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p072
import Theorems.hex_18.hex_b5.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p033
import Theorems.hex_61.hex_80.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p084
import Theorems.hex_53.hex_99.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p034
import Theorems.hex_c2.hex_b6.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p085
import Theorems.hex_9f.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p063
import Theorems.hex_d7.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p003
import Theorems.hex_31.hex_bc.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p022
import Theorems.hex_6d.hex_a5.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p004
import Theorems.hex_da.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p011
import Theorems.hex_f7.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p023
import Theorems.hex_cd.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p014
import Theorems.hex_13.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p081
import Theorems.hex_fd.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p064
import Theorems.hex_91.hex_79.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p043
import Theorems.hex_c0.hex_59.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p047
import Theorems.hex_e4.hex_83.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p010
import Theorems.hex_27.hex_54.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p058
import Theorems.hex_55.hex_7f.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p042
import Theorems.hex_59.hex_82.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p018
import Theorems.hex_c3.hex_89.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p053
import Theorems.hex_5a.hex_8f.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p006
import Theorems.hex_29.hex_e5.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p065
import Theorems.hex_ca.hex_29.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p075
import Theorems.hex_fa.hex_15.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p079
import Theorems.hex_f7.hex_ec.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p054
import Theorems.hex_4f.hex_cd.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p055
import Theorems.hex_b5.hex_68.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p066
import Theorems.hex_2c.hex_10.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p017
import Theorems.hex_76.hex_98.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p008
import Theorems.hex_64.hex_18.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p016
import Theorems.hex_f4.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p056
import Theorems.hex_db.hex_c2.Thm_HlawkaSchatten_DiagonalCutoff4_activation_min_six_tilt_p083
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators


set_option Elab.async false

section
namespace HlawkaTwoPlusTwo

open Filter Set
open scoped Topology

noncomputable def signedPower (r x : ℝ) : ℝ := if 0 ≤ x then x^r else -(-x)^r

theorem signedPower_of_nonpos {r x : ℝ} (hr : 0 < r) (hx : x ≤ 0) :
    signedPower r x = -(-x)^r := by
  by_cases h : x = 0
  · subst x
    simp [signedPower,Real.zero_rpow hr.ne']
  · simp [signedPower,(lt_of_le_of_ne hx h).not_ge]

/-- Convexity orders equal-length power increments. -/
theorem translated_power_difference {r c x y : ℝ} (hr : 1 ≤ r)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (c+x)^r-x^r ≤ (c+y)^r-y^r := by
  rcases hxy.eq_or_lt with h | h
  · simp [h]
  let a := (y-x)/(c+y-x)
  let b := c/(c+y-x)
  have hd : 0<c+y-x := by linarith
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr h.le) hd.le
  have hb : 0≤b := div_nonneg hc hd.le
  have hab : a+b=1 := by dsimp only [a,b]; field_simp; ring
  have hleft : a*x+b*(c+y)=c+x := by dsimp only [a,b]; field_simp; ring
  have hright : b*x+a*(c+y)=y := by dsimp only [a,b]; field_simp; ring
  have hy : 0 ≤ c+y := add_nonneg hc (hx.trans h.le)
  have h₁ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) ha hb hab
  have h₂ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) hb ha (by linarith only [hab])
  simp only [smul_eq_mul,hleft,hright] at h₁ h₂
  nlinarith only [h₁,h₂,congrArg (fun z : ℝ ↦ z*x^r) hab,
    congrArg (fun z : ℝ ↦ z*(c+y)^r) hab]

theorem power_superadditive {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^r+y^r ≤ (x+y)^r := by
  have h := translated_power_difference (r:=r) (c:=x) (x:=0) (y:=y) hr hx le_rfl hy
  simp only [add_zero,Real.zero_rpow (zero_lt_one.trans_le hr).ne',sub_zero] at h
  linarith only [h]

private theorem mixed_bound {r u v upper lower : ℝ} (hr : 1≤r)
    (hu : (1/2:ℝ)≤u) (hv : 0≤v) (hSmall : v≤1-u)
    (hm : 0≤lower) (hLU : lower≤upper) :
    upper*(u-v)^r-lower*(1-u-v)^r ≤ upper*u^r-lower*(1-u)^r := by
  have h := translated_power_difference (r:=r) (c:=2*u-1) (x:=1-u-v) (y:=1-u)
    hr (by linarith) (by linarith) (by linarith)
  have h₁ : 2*u-1+(1-u-v)=u-v := by ring
  have h₂ : 2*u-1+(1-u)=u := by ring
  rw [h₁,h₂] at h
  have hp := Real.rpow_le_rpow (show 0≤u-v by linarith) (sub_le_self u hv)
    (zero_le_one.trans hr)
  nlinarith only [mul_le_mul_of_nonneg_left h hm,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hLU)]

/-- Bounds the two non-diagonal terms in the derivative as the first
coordinate moves toward the upper edge of a 2+2 sign square. -/
theorem inward_power_bound {r u v b c upper lower : ℝ} (hr : 1≤r)
    (hu : (1/2:ℝ)≤u) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c)
    (hbU : b≤upper) (hcU : c≤upper) :
    b*signedPower r (u-v)+c*signedPower r (u+v-1) ≤ upper*u^r-lower*(1-u)^r := by
  have hr₀ := zero_lt_one.trans_le hr
  have hU : 0≤upper := hL.trans (hbL.trans hbU)
  by_cases hlo : v≤1-u
  · have hpos : 0≤u-v := by linarith
    have hneg : u+v-1≤0 := by linarith
    rw [signedPower,if_pos hpos,signedPower_of_nonpos hr₀ hneg]
    have heq : -(u+v-1)=1-u-v := by ring
    rw [heq]
    have H₁ := mul_le_mul_of_nonneg_right hbU (Real.rpow_nonneg hpos r)
    have H₂ := mul_le_mul_of_nonneg_right hcL (Real.rpow_nonneg (sub_nonneg.mpr hlo) r)
    linarith only [H₁,H₂,mixed_bound hr hu hv hlo hL (hbL.trans hbU)]
  by_cases hhi : u≤v
  · have hpos : 0≤u+v-1 := by linarith
    have hneg : u-v≤0 := by linarith
    rw [signedPower_of_nonpos hr₀ hneg,signedPower,if_pos hpos]
    have heq : -(u-v)=1-u-(1-v) := by ring
    have heq' : u+v-1=u-(1-v) := by ring
    rw [heq,heq']
    have H₁ := mul_le_mul_of_nonneg_right hcU (Real.rpow_nonneg (heq' ▸ hpos) r)
    have H₂ := mul_le_mul_of_nonneg_right hbL
      (Real.rpow_nonneg (show 0≤1-u-(1-v) by linarith) r)
    have H := mixed_bound hr hu (sub_nonneg.mpr hv₁) (show 1-v≤1-u by linarith) hL (hbL.trans hbU)
    linarith only [H₁,H₂,H]
  · have h₁ : 0≤u-v := by linarith
    have h₂ : 0≤u+v-1 := by linarith
    simp only [signedPower,if_pos h₁,if_pos h₂]
    have heq : (u-v)+(u+v-1)=2*u-1 := by ring
    have hA := power_superadditive hr h₁ h₂
    rw [heq] at hA
    have hB := power_superadditive (r:=r) (x:=2*u-1) (y:=1-u) hr (by linarith) (by linarith)
    rw [show (2*u-1)+(1-u)=u by ring] at hB
    have H₁ := mul_le_mul_of_nonneg_right hbU (Real.rpow_nonneg h₁ r)
    have H₂ := mul_le_mul_of_nonneg_right hcU (Real.rpow_nonneg h₂ r)
    have H₃ := mul_le_mul_of_nonneg_right (hbL.trans hbU)
      (Real.rpow_nonneg (sub_nonneg.mpr hu₁) r)
    nlinarith only [H₁,H₂,H₃,mul_le_mul_of_nonneg_left hA hU,mul_le_mul_of_nonneg_left hB hU]


private theorem abs_power_derivative (x : ℝ) {p : ℝ} (hp : 2 < p) :
    HasDerivAt (fun t : ℝ ↦ |t|^p) (p*signedPower (p-1) x) x := by
  have hPos (t : ℝ) (ht : 0 < t) : t^(p-2)*t=t^(p-1) := by
    calc
      _ = t^(p-2)*t^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht, show p-2+1=p-1 by ring]
  have hEq : |x|^(p-2)*x = signedPower (p-1) x := by
    rcases lt_trichotomy x 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg,signedPower_of_nonpos (by linarith) hneg.le, ← hPos (-x) (neg_pos.mpr hneg)]
      ring
    · subst x
      simp [signedPower,Real.zero_rpow (by linarith : p-1 ≠ 0)]
    · rw [abs_of_pos hpos,signedPower,if_pos hpos.le,hPos x hpos]
  convert hasDerivAt_abs_rpow x (by linarith : 1<p) using 1
  rw [mul_assoc,hEq]

noncomputable def sectionDefect (p da db b c u v : ℝ) : ℝ :=
  da*|u|^p+db*|1-u|^p-b*|u-v|^p-c*|u+v-1|^p

private theorem section_derivative (p da db b c u v : ℝ) (hp : 2 < p) :
    HasDerivAt (fun t ↦ sectionDefect p da db b c t v)
      (p*(da*signedPower (p-1) u-db*signedPower (p-1) (1-u)
        -b*signedPower (p-1) (u-v)-c*signedPower (p-1) (u+v-1))) u := by
  have h₁ := abs_power_derivative u hp
  have h₂ := (abs_power_derivative (1-u) hp).comp u ((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u))
  have h₃ := (abs_power_derivative (u-v) hp).comp u ((hasDerivAt_id u).sub (hasDerivAt_const u v))
  have h₄ := (abs_power_derivative (u+v-1) hp).comp u
    (((hasDerivAt_id u).add (hasDerivAt_const u v)).sub (hasDerivAt_const u (1:ℝ)))
  convert (((h₁.const_mul da).add (h₂.const_mul db)).sub (h₃.const_mul b)).sub (h₄.const_mul c) using 1 <;>
    first | rfl | ring

theorem section_monotone_upper {p da db b c lower upper τ v : ℝ}
    (hp : 2 < p) (hτ : (1/2:ℝ)≤τ) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c) (hbU : b≤upper) (hcU : c≤upper)
    (hdb : lower≤db)
    (gate : (db-lower)*((1-τ)/τ)^(p-1)≤da-upper) :
    MonotoneOn (fun t ↦ sectionDefect p da db b c t v) (Set.Icc τ 1) := by
  have derivAt t := section_derivative p da db b c t v hp
  have hτpos : 0<τ := by linarith
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ 1)
    (fun _ _ ↦ (derivAt _).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (derivAt _).hasDerivWithinAt)
  intro u hu
  have huMem : u ∈ Set.Icc τ 1 := interior_subset hu
  have hupos : 0<u := hτpos.trans_le huMem.1
  have hOdds : (1-u)/u≤(1-τ)/τ := (div_le_div_iff₀ hupos hτpos).2 (by nlinarith only [huMem.1])
  have hPow := Real.rpow_le_rpow (div_nonneg (sub_nonneg.mpr huMem.2) hupos.le) hOdds (by linarith : 0≤p-1)
  have hOrder := (mul_le_mul_of_nonneg_left hPow (sub_nonneg.mpr hdb)).trans gate
  have hScale := mul_le_mul_of_nonneg_right hOrder (Real.rpow_nonneg hupos.le (p-1))
  rw [mul_assoc, ← Real.mul_rpow (div_nonneg (sub_nonneg.mpr huMem.2) hupos.le) hupos.le,
    div_mul_cancel₀ _ hupos.ne'] at hScale
  have hB := inward_power_bound (show 1≤p-1 by linarith) (hτ.trans huMem.1) huMem.2 hv hv₁ hL hbL hcL hbU hcU
  rw [show signedPower (p-1) u=u^(p-1) by simp [signedPower,hupos.le],
    show signedPower (p-1) (1-u)=(1-u)^(p-1) by simp [signedPower,sub_nonneg.mpr huMem.2]]
  apply mul_nonneg (by linarith : 0≤p)
  nlinarith only [hB,hScale]

private theorem section_reflect (p da db b c u v : ℝ) :
    sectionDefect p da db b c (1-u) v = sectionDefect p db da c b u v := by
  unfold sectionDefect
  rw [show 1-(1-u)=u by ring, show 1-u-v=-(u+v-1) by ring,
    show 1-u+v-1=-(u-v) by ring, abs_neg, abs_neg]
  ring

/-- Clamp each coordinate to the symmetric interval of possible minimizers. -/
def centralClamp (τ u : ℝ) : ℝ := max (1-τ) (min τ u)

theorem section_centralClamp {p da db b c lower upper τ u v : ℝ}
    (hp : 2 < p) (hτ : (1/2:ℝ)≤τ) (hτ₁ : τ≤1)
    (hu : 0≤u) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c) (hbU : b≤upper) (hcU : c≤upper)
    (hda : lower≤da) (hdb : lower≤db)
    (gateHi : (db-lower)*((1-τ)/τ)^(p-1)≤da-upper)
    (gateLo : (da-lower)*((1-τ)/τ)^(p-1)≤db-upper) :
    sectionDefect p da db b c (centralClamp τ u) v ≤ sectionDefect p da db b c u v := by
  have hRange : 1-τ ≤ τ := by linarith
  by_cases hHi : τ ≤ u
  · rw [centralClamp, min_eq_left hHi, max_eq_right hRange]
    exact section_monotone_upper hp hτ hv hv₁ hL hbL hcL hbU hcU hdb gateHi
      ⟨le_rfl,hτ₁⟩ ⟨hHi,hu₁⟩ hHi
  by_cases hLo : u ≤ 1-τ
  · rw [centralClamp, min_eq_right (le_of_not_ge hHi), max_eq_left hLo]
    have hMono := section_monotone_upper hp hτ hv hv₁ hL hcL hbL hcU hbU hda gateLo
    have hRefl := hMono ⟨le_rfl,hτ₁⟩ (b := 1-u) ⟨by linarith,by linarith⟩ (by linarith)
    change sectionDefect p db da c b τ v ≤ sectionDefect p db da c b (1-u) v at hRefl
    rw [← section_reflect p da db b c τ v, ← section_reflect p da db b c (1-u) v,
      show 1-(1-u)=u by ring] at hRefl
    exact hRefl
  · rw [centralClamp, min_eq_right (le_of_not_ge hHi), max_eq_right (le_of_not_ge hLo)]

noncomputable def squareDefect (p da db dc dd a b c u v : ℝ) : ℝ :=
  sectionDefect p da db b c u v + dc*|v|^p+dd*|1-v|^p-a

private theorem square_swap (p da db dc dd a b c u v : ℝ) :
    squareDefect p da db dc dd a b c u v = squareDefect p dc dd da db a b c v u := by
  unfold squareDefect sectionDefect
  rw [abs_sub_comm u v, show u+v-1=v+u-1 by ring]
  ring

theorem square_centralClamp {p da db dc dd a b c lower upper τ u v : ℝ}
    (hp : 2 < p) (hτ : (1/2:ℝ)≤τ) (hτ₁ : τ≤1)
    (hu : 0≤u) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hL : 0≤lower) (hbL : lower≤b) (hcL : lower≤c) (hbU : b≤upper) (hcU : c≤upper)
    (hda : lower≤da) (hdb : lower≤db) (hdc : lower≤dc) (hdd : lower≤dd)
    (gateUHi : (db-lower)*((1-τ)/τ)^(p-1)≤da-upper)
    (gateULo : (da-lower)*((1-τ)/τ)^(p-1)≤db-upper)
    (gateVHi : (dd-lower)*((1-τ)/τ)^(p-1)≤dc-upper)
    (gateVLo : (dc-lower)*((1-τ)/τ)^(p-1)≤dd-upper) :
    squareDefect p da db dc dd a b c (centralClamp τ u) (centralClamp τ v) ≤
      squareDefect p da db dc dd a b c u v := by
  have hU := section_centralClamp hp hτ hτ₁ hu hu₁ hv hv₁ hL hbL hcL hbU hcU hda hdb gateUHi gateULo
  have hclLo : 0≤centralClamp τ u := (sub_nonneg.mpr hτ₁).trans (le_max_left _ _)
  have hclHi : centralClamp τ u≤1 := max_le (by linarith) ((min_le_left _ _).trans hτ₁)
  have hV := section_centralClamp hp hτ hτ₁ hv hv₁ hclLo hclHi hL hbL hcL hbU hcU hdc hdd gateVHi gateVLo
  calc
    squareDefect p da db dc dd a b c (centralClamp τ u) (centralClamp τ v) =
        squareDefect p dc dd da db a b c (centralClamp τ v) (centralClamp τ u) := square_swap ..
    _ ≤ squareDefect p dc dd da db a b c v (centralClamp τ u) := by unfold squareDefect; linarith only [hV]
    _ = squareDefect p da db dc dd a b c (centralClamp τ u) v := square_swap ..
    _ ≤ squareDefect p da db dc dd a b c u v := by unfold squareDefect; linarith only [hU]


/-- A triple forward difference of the power function on nonnegative arguments. -/
theorem triple_power_difference {p x y z : ℝ} (hp : 2≤p)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    (x+y)^p+(x+z)^p+(y+z)^p ≤ (x+y+z)^p+x^p+y^p+z^p := by
  rcases hp.eq_or_lt with h | hp
  · rw [← h]
    simp only [Real.rpow_two]
    ring_nf
    exact le_rfl
  let F (t : ℝ) := |x+y+t|^p-|x+t|^p-|y+t|^p+|t|^p
  have derivativeAt t : HasDerivAt F (p*(signedPower (p-1) (x+y+t) -
      signedPower (p-1) (x+t) - signedPower (p-1) (y+t) + signedPower (p-1) t)) t := by
    have ha := (abs_power_derivative (x+y+t) hp).comp t
      ((hasDerivAt_const t (x+y)).add (hasDerivAt_id t))
    have hb := (abs_power_derivative (x+t) hp).comp t
      ((hasDerivAt_const t x).add (hasDerivAt_id t))
    have hc := (abs_power_derivative (y+t) hp).comp t
      ((hasDerivAt_const t y).add (hasDerivAt_id t))
    convert ((ha.sub hb).sub hc).add (abs_power_derivative t hp) using 1 <;> first | rfl | ring
  have monotone : MonotoneOn F (Set.Icc 0 z) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
      (fun _ _ ↦ (derivativeAt _).continuousAt.continuousWithinAt)
      (fun _ _ ↦ (derivativeAt _).hasDerivWithinAt)
    intro t ht
    have ht₀ : 0≤t := (interior_subset ht).1
    have inc := translated_power_difference (r := p-1) (c := x) (x := t) (y := y+t)
      (by linarith) hx ht₀ (by linarith)
    simp only [signedPower, if_pos (by positivity : 0≤x+y+t), if_pos (by positivity : 0≤x+t),
      if_pos (by positivity : 0≤y+t), if_pos ht₀]
    apply mul_nonneg (by linarith)
    rw [show x+(y+t)=x+y+t by ring] at inc
    linarith only [inc]
  have hF : F 0 ≤ F z := monotone ⟨le_rfl,hz⟩ ⟨hz,le_rfl⟩ hz
  dsimp only [F] at hF
  simp only [add_zero, abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz,
    abs_of_nonneg (by positivity : 0≤x+y), abs_of_nonneg (by positivity : 0≤x+y+z),
    abs_of_nonneg (by positivity : 0≤x+z), abs_of_nonneg (by positivity : 0≤y+z),
    abs_zero, Real.zero_rpow (by linarith : p≠0)] at hF
  linarith only [hF]

theorem singleton_power_domination {p x y z a b c d e f g cap : ℝ}
    (hp : 2≤p) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hs : x+y+z=1)
    (hcap : 0≤cap) (ha : a≤cap) (hb : b≤cap) (hc : c≤cap)
    (hd : cap≤d) (he : cap≤e) (hf : cap≤f) (hg : cap≤g) :
    a*(1-x)^p+b*(1-y)^p+c*(1-z)^p ≤ d+e*x^p+f*y^p+g*z^p := by
  have diff := triple_power_difference hp hx hy hz
  rw [hs, Real.one_rpow, show x+y=1-z by linarith,
    show x+z=1-y by linarith, show y+z=1-x by linarith] at diff
  have upper := mul_le_mul_of_nonneg_left diff hcap
  have pq (t : ℝ) (ht : 0≤t) := Real.rpow_nonneg ht p
  have a' := mul_le_mul_of_nonneg_right ha (pq (1-x) (by linarith))
  have b' := mul_le_mul_of_nonneg_right hb (pq (1-y) (by linarith))
  have c' := mul_le_mul_of_nonneg_right hc (pq (1-z) (by linarith))
  have e' := mul_le_mul_of_nonneg_right he (pq x hx)
  have f' := mul_le_mul_of_nonneg_right hf (pq y hy)
  have g' := mul_le_mul_of_nonneg_right hg (pq z hz)
  linarith only [upper,a',b',c',hd,e',f',g']


private theorem normalized_power {p s x : ℝ} (hs : 0<s) :
    |x|^p=s^p*|x/s|^p := by
  calc
    |x|^p = |s*(x/s)|^p := by rw [mul_div_cancel₀ _ hs.ne']
    _ = s^p*|x/s|^p := by rw [abs_mul,abs_of_pos hs,Real.mul_rpow hs.le (abs_nonneg _)]

theorem singleton_scaled {p x y z a b c d e f g cap : ℝ}
    (hp : 2≤p) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z)
    (hcap : 0≤cap) (ha : a≤cap) (hb : b≤cap) (hc : c≤cap)
    (hd : cap≤d) (he : cap≤e) (hf : cap≤f) (hg : cap≤g) :
    let s := x+y+z
    a*|s-x|^p+b*|s-y|^p+c*|s-z|^p ≤ d*|s|^p+e*|x|^p+f*|y|^p+g*|z|^p := by
  dsimp only
  let s := x+y+z
  change a*|s-x|^p+b*|s-y|^p+c*|s-z|^p ≤ d*|s|^p+e*|x|^p+f*|y|^p+g*|z|^p
  rcases (show 0≤s by dsimp [s]; positivity).eq_or_lt with h | hs
  · have hsum : x+y+z=0 := h.symm
    have h₁ : x=0 := by linarith
    have h₂ : y=0 := by linarith
    have h₃ : z=0 := by linarith
    simp [h₁,h₂,h₃,s,Real.zero_rpow (by linarith : p≠0)]
  have hs₀ : 0≤s^p := Real.rpow_nonneg hs.le _
  have hsum : x/s+y/s+z/s=1 := by rw [← add_div,← add_div]; exact div_self hs.ne'
  have h := singleton_power_domination hp (div_nonneg hx hs.le) (div_nonneg hy hs.le)
    (div_nonneg hz hs.le) hsum hcap ha hb hc hd he hf hg
  rw [normalized_power (x := s-x) hs, normalized_power (x := s-y) hs,
    normalized_power (x := s-z) hs, normalized_power (x := s) hs,
    normalized_power (x := x) hs, normalized_power (x := y) hs, normalized_power (x := z) hs]
  simp only [sub_div,div_self hs.ne',abs_one,Real.one_rpow,abs_of_nonneg (div_nonneg hx hs.le),
    abs_of_nonneg (div_nonneg hy hs.le),abs_of_nonneg (div_nonneg hz hs.le),
    abs_of_nonneg (show 0≤1-x/s by linarith [div_nonneg hy hs.le,div_nonneg hz hs.le]),
    abs_of_nonneg (show 0≤1-y/s by linarith [div_nonneg hx hs.le,div_nonneg hz hs.le]),
    abs_of_nonneg (show 0≤1-z/s by linarith [div_nonneg hx hs.le,div_nonneg hy hs.le])]
  nlinarith only [mul_le_mul_of_nonneg_left h hs₀]

theorem pair_scaled {p x y z v a b c d e f g : ℝ} (hp : 2≤p)
    (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) (hv : 0≤v) (hsum : x+y=z+v)
    (square : ∀ u t : ℝ, 0≤u → u≤1 → 0≤t → t≤1 →
      0≤squareDefect p d e f g a b c u t) :
    a*|x+y|^p+b*|x-z|^p+c*|x-v|^p ≤ d*|x|^p+e*|y|^p+f*|z|^p+g*|v|^p := by
  let s := x+y
  change a*|s|^p+b*|x-z|^p+c*|x-v|^p ≤ _
  rcases (show 0≤s by exact add_nonneg hx hy).eq_or_lt with h | hs
  · have hxy : x+y=0 := h.symm
    have h₁ : x=0 := by linarith
    have h₂ : y=0 := by linarith
    have h₃ : z=0 := by linarith
    have h₄ : v=0 := by linarith
    simp [h₁,h₂,h₃,h₄,s,Real.zero_rpow (by linarith : p≠0)]
  have hxy : x/s+y/s=1 := by rw [← add_div]; exact div_self hs.ne'
  have hzv : z/s+v/s=1 := by rw [← add_div,← hsum]; exact div_self hs.ne'
  have h := square (x/s) (z/s) (div_nonneg hx hs.le) (by linarith [div_nonneg hy hs.le])
    (div_nonneg hz hs.le) (by linarith [div_nonneg hv hs.le])
  unfold squareDefect sectionDefect at h
  rw [show 1-x/s=y/s by linarith, show 1-z/s=v/s by linarith,
    show x/s+z/s-1=x/s-v/s by linarith] at h
  rw [normalized_power (x := s) hs, normalized_power (x := x-z) hs, normalized_power (x := x-v) hs,
    normalized_power (x := x) hs, normalized_power (x := y) hs,
    normalized_power (x := z) hs, normalized_power (x := v) hs]
  simp only [sub_div,div_self hs.ne',abs_one,Real.one_rpow]
  have hScaled := mul_nonneg (Real.rpow_nonneg hs.le p) h
  nlinarith only [hScaled]


theorem zero_sum_power_domination {p a b c d e f g cap : ℝ} (hp : 2≤p)
    (hcap : 0≤cap) (ha : a≤cap) (hb : b≤cap) (hc : c≤cap)
    (hd : cap≤d) (he : cap≤e) (hf : cap≤f) (hg : cap≤g)
    (ab : ∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 → 0≤squareDefect p d e f g a b c u v)
    (ac : ∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 → 0≤squareDefect p d f e g b a c u v)
    (ad : ∀ u v : ℝ, 0≤u → u≤1 → 0≤v → v≤1 → 0≤squareDefect p d g e f c a b u v)
    {x₀ x₁ x₂ x₃ : ℝ} (hsum : x₀+x₁+x₂+x₃=0) :
    a*|x₀+x₁|^p+b*|x₀+x₂|^p+c*|x₀+x₃|^p ≤ d*|x₀|^p+e*|x₁|^p+f*|x₂|^p+g*|x₃|^p := by
  have pos (x y z t : ℝ) (hs : x+y+z+t=0) (hx : 0≤x) :
      a*|x+y|^p+b*|x+z|^p+c*|x+t|^p ≤ d*|x|^p+e*|y|^p+f*|z|^p+g*|t|^p := by
    by_cases hy : 0≤y <;> by_cases hz : 0≤z <;> by_cases ht : 0≤t
    · have h₁ : x=0 := by linarith
      have h₂ : y=0 := by linarith
      have h₃ : z=0 := by linarith
      have h₄ : t=0 := by linarith
      simp [h₁,h₂,h₃,h₄,Real.zero_rpow (by linarith : p≠0)]
    · have h := singleton_scaled hp hx hy hz hcap hc hb ha hg hd he hf
      dsimp only at h
      rw [show x+y+z-x=-(x+t) by linarith only [hs], show x+y+z-y=x+z by ring,
        show x+y+z-z=x+y by ring, show x+y+z= -t by linarith only [hs],abs_neg,abs_neg] at h
      linarith only [h]
    · have h := singleton_scaled hp hx hy ht hcap hb hc ha hf hd he hg
      dsimp only at h
      rw [show x+y+t-x=-(x+z) by linarith only [hs], show x+y+t-y=x+t by ring,
        show x+y+t-t=x+y by ring, show x+y+t= -z by linarith only [hs],abs_neg,abs_neg] at h
      linarith only [h]
    · have h := pair_scaled hp hx hy (show 0≤-z by linarith) (show 0≤-t by linarith)
        (show x+y= -z+(-t) by linarith only [hs]) ab
      simpa only [sub_neg_eq_add,abs_neg] using h
    · have h := singleton_scaled hp hx hz ht hcap ha hc hb he hd hf hg
      dsimp only at h
      rw [show x+z+t-x=-(x+y) by linarith only [hs], show x+z+t-z=x+t by ring,
        show x+z+t-t=x+z by ring, show x+z+t= -y by linarith only [hs],abs_neg,abs_neg] at h
      linarith only [h]
    · have h := pair_scaled hp hx hz (show 0≤-y by linarith) (show 0≤-t by linarith)
        (show x+z= -y+(-t) by linarith only [hs]) ac
      simp only [sub_neg_eq_add,abs_neg] at h
      linarith only [h]
    · have h := pair_scaled hp hx ht (show 0≤-y by linarith) (show 0≤-z by linarith)
        (show x+t= -y+(-z) by linarith only [hs]) ad
      simp only [sub_neg_eq_add,abs_neg] at h
      linarith only [h]
    · have h := singleton_scaled hp (show 0≤-y by linarith) (show 0≤-z by linarith)
        (show 0≤-t by linarith) hcap ha hb hc hd he hf hg
      dsimp only at h
      rw [show -y+(-z)+(-t)=x by linarith only [hs]] at h
      simpa only [sub_neg_eq_add,abs_neg] using h
  by_cases hx₀ : 0≤x₀
  · exact pos x₀ x₁ x₂ x₃ hsum hx₀
  · have h := pos (-x₀) (-x₁) (-x₂) (-x₃) (by linarith only [hsum]) (by linarith)
    simpa only [← neg_add,abs_neg] using h


private theorem signedPower_le_one {r x : ℝ} (hr : 0<r) (hx : x≤1) : signedPower r x≤1 := by
  by_cases h : 0≤x
  · rw [signedPower,if_pos h,← Real.one_rpow r]
    exact Real.rpow_le_rpow h hx hr.le
  · rw [signedPower_of_nonpos hr (le_of_not_ge h)]
    have := Real.rpow_nonneg (show 0≤-x by linarith) r
    linarith

/-- A large diagonal coefficient forces its coordinate to be small. -/
theorem section_monotone_of_large_diagonal {p da db b c τ v : ℝ} (hp : 2<p)
    (hτ : 0≤τ) (hv : 0≤v) (hv₁ : v≤1)
    (hda : 0≤da) (hdb : 0≤db) (hb : 0≤b) (hc : 0≤c)
    (gate : db+b+c≤da*τ^(p-1)) :
    MonotoneOn (fun t ↦ sectionDefect p da db b c t v) (Set.Icc τ 1) := by
  have dt t := section_derivative p da db b c t v hp
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc τ 1)
    (fun _ _ ↦ (dt _).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (dt _).hasDerivWithinAt)
  intro u hu
  have hMem : u ∈ Set.Icc τ 1 := interior_subset hu
  have hr : 0<p-1 := by linarith
  have hPos : 0≤u := hτ.trans hMem.1
  have hPower := Real.rpow_le_rpow hτ hMem.1 hr.le
  have hLeft := gate.trans (mul_le_mul_of_nonneg_left hPower hda)
  have hR1 := mul_le_mul_of_nonneg_left (signedPower_le_one hr (show 1-u≤1 by linarith)) hdb
  have hR2 := mul_le_mul_of_nonneg_left (signedPower_le_one hr (show u-v≤1 by linarith [hMem.2])) hb
  have hR3 := mul_le_mul_of_nonneg_left (signedPower_le_one hr (show u+v-1≤1 by linarith [hMem.2])) hc
  rw [signedPower,if_pos hPos]
  apply mul_nonneg (by linarith : 0≤p)
  linarith only [hLeft,hR1,hR2,hR3]

theorem sparse_weight_clamp {p w db b c τ u v : ℝ} (hp : 2<p) (hw : 0<w)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hu₁ : u≤1) (hv : 0≤v) (hv₁ : v≤1)
    (hdb : 0≤db) (hb : 0≤b) (hc : 0≤c) (gate : db+b+c≤(τ/w)^(p-1)) :
    sectionDefect p (w^(1-p)) db b c (min τ u) v ≤ sectionDefect p (w^(1-p)) db b c u v := by
  rcases le_total u τ with h | h
  · rw [min_eq_right h]
  · rw [min_eq_left h]
    have prod : (τ/w)^(p-1)=w^(1-p)*τ^(p-1) := by
      rw [Real.div_rpow hτ hw.le,show 1-p=-(p-1) by ring,Real.rpow_neg hw.le,div_eq_mul_inv,mul_comm]
    rw [prod] at gate
    exact section_monotone_of_large_diagonal hp hτ hv hv₁ (Real.rpow_nonneg hw.le _) hdb hb hc gate
      ⟨le_rfl,hτ₁⟩ ⟨h,hu₁⟩ h


private theorem signedPower_factor {r x : ℝ} (hr : 1<r) :
    signedPower r x=x*|x|^(r-1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos (by linarith) h.le,abs_of_neg h,
      show (-x)^r=(-x)^(1:ℝ)*(-x)^(r-1) by rw [← Real.rpow_add (neg_pos.mpr h)]; congr 1; ring,
      Real.rpow_one]
    ring
  · simp [h,signedPower,Real.zero_rpow (by linarith : r≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,
      show x^r=x^(1:ℝ)*x^(r-1) by rw [← Real.rpow_add h]; congr 1; ring,
      Real.rpow_one]

theorem signedPower_derivative {r x : ℝ} (hr : 1<r) :
    HasDerivAt (signedPower r) (r*|x|^(r-1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have d := ((Real.hasDerivAt_rpow_const (p := r) (x := -x)
      (Or.inl (neg_ne_zero.mpr h.ne))).comp x (hasDerivAt_id x).neg).neg
    have near : ∀ᶠ y in 𝓝 x, y<0 := isOpen_Iio.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ -(-y)^r) := by
      filter_upwards [near] with y hy
      exact signedPower_of_nonpos (by linarith) hy.le
    rw [abs_of_neg h]
    convert d.congr_of_eventuallyEq same using 1 <;> first | rfl | simp
  · subst x
    have rpos : 0<r-1 := by linarith
    have cont : Continuous (fun y : ℝ ↦ |y|^(r-1)) := continuous_abs.rpow_const (fun _ ↦ Or.inr rpos.le)
    have limit : Tendsto (fun y : ℝ ↦ |y|^(r-1)) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
      have at_zero := (cont.continuousAt (x := (0:ℝ))).continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
      simpa only [ContinuousWithinAt,abs_zero,Real.zero_rpow rpos.ne'] using at_zero
    rw [abs_zero,Real.zero_rpow rpos.ne',mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    refine limit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y≠0 := hy
    simp [signedPower_factor hr,smul_eq_mul,hy']
  · have d := Real.hasDerivAt_rpow_const (p := r) (x := x) (Or.inl h.ne')
    have near : ∀ᶠ y in 𝓝 x, 0<y := isOpen_Ioi.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ y^r) := by
      filter_upwards [near] with y hy
      simp [signedPower,hy.le]
    rw [abs_of_pos h]
    exact d.congr_of_eventuallyEq same


/-- The perspective of the power function along a line in mass and value. -/
noncomputable def powPerspective (p a b x v t : ℝ) : ℝ :=
  (a+b*t)*|(x+v*t)/(a+b*t)|^p

noncomputable def powPerspectiveDeriv (p a b x v t : ℝ) : ℝ :=
  b*|(x+v*t)/(a+b*t)|^p +
    p*(v*a-b*x)/(a+b*t)*signedPower (p-1) ((x+v*t)/(a+b*t))

private theorem affine_derivative (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a+b*s) b t := by
  convert ((hasDerivAt_id t).const_mul b).const_add a using 1 <;> first | rfl | simp

private theorem affine_quotient_derivative (a b x v t : ℝ) (h : a+b*t≠0) :
    HasDerivAt (fun s : ℝ ↦ (x+v*s)/(a+b*s)) ((v*a-b*x)/(a+b*t)^2) t := by
  convert (affine_derivative x v t).div (affine_derivative a b t) h using 1 <;> first | rfl | ring

theorem powPerspective_hasDerivAt (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspective p a b x v) (powPerspectiveDeriv p a b x v t) t := by
  let y := (x+v*t)/(a+b*t)
  have d := (affine_derivative a b t).mul
    ((abs_power_derivative y hp).comp t (affine_quotient_derivative a b x v t hm.ne'))
  convert d using 1 <;> try rfl
  dsimp [powPerspectiveDeriv,y]
  field_simp [hm.ne']

theorem powPerspective_hasDerivAt2 (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspectiveDeriv p a b x v)
      (p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3) t := by
  let y := (x+v*t)/(a+b*t)
  have quotient := affine_quotient_derivative a b x v t hm.ne'
  have one := ((abs_power_derivative y hp).comp t quotient).const_mul b
  have inner := ((hasDerivAt_const t (p*(v*a-b*x))).div (affine_derivative a b t) hm.ne')
  have two := inner.mul ((signedPower_derivative (x := y) (r := p-1) (by linarith)).comp t quotient)
  convert one.add two using 1 <;> try rfl
  dsimp [y]
  rw [show p-1-1=p-2 by ring]
  field_simp [hm.ne']
  ring


theorem powPerspective_tangent {p a b x v s : ℝ} (hp : 2<p) (hs : 0≤s)
    (hm : ∀ t ∈ Icc 0 s, 0<a+b*t) :
    powPerspective p a b x v 0+s*powPerspectiveDeriv p a b x v 0≤powPerspective p a b x v s := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  let F := powPerspective p a b x v
  let D := powPerspectiveDeriv p a b x v
  let DD (t : ℝ) := p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3
  have d t ht : HasDerivAt F (D t) t := powPerspective_hasDerivAt p a b x v t hp (hm t ht)
  have dd t ht : HasDerivAt D (DD t) t := powPerspective_hasDerivAt2 p a b x v t hp (hm t ht)
  have cv : ConvexOn ℝ (Icc 0 s) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 s) (fun t ht ↦ (d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (d t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (dd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        dsimp only [DD]
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)) (pow_nonneg (hm t (interior_subset ht)).le _))
  have slope := cv.le_slope_of_hasDerivAt (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩)
    (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h (d 0 ⟨le_rfl,hs⟩)
  rw [slope_def_field,sub_zero] at slope
  have scaled := (le_div_iff₀ h).mp slope
  change F 0+s*D 0≤F s
  linarith only [scaled]


theorem signedPower_mul_self {r x : ℝ} (hr : 0<r) : signedPower r x*x=|x|^(r+1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos hr h.le,abs_of_neg h,Real.rpow_add (neg_pos.mpr h),Real.rpow_one]
    ring
  · simp [h,Real.zero_rpow (by linarith : r+1≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,Real.rpow_add h,Real.rpow_one]

theorem zero_strip_first_variation {p u b F y c : ℝ} (hp : 2<p) (hu : 0<u) :
    powPerspectiveDeriv p u (-u) F (-c*y) 0 -
      powPerspectiveDeriv p u (b-u) F ((1-c)*y) 0 =
    (p-1)*b*|F/u|^p-p*y*signedPower (p-1) (F/u) := by
  have moment := signedPower_mul_self (x := F/u) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring] at moment
  unfold powPerspectiveDeriv
  simp only [mul_zero,add_zero]
  rw [← moment]
  field_simp [hu.ne']
  ring


theorem signedPower_strong_monotone {r x y : ℝ} (hr : 1≤r) (hxy : x≤y) :
    (2:ℝ)^(1-r)*(y-x)^r≤signedPower r y-signedPower r x := by
  have hr₀ : 0<r := zero_lt_one.trans_le hr
  have hgap : 0≤y-x := sub_nonneg.mpr hxy
  have hc : (2:ℝ)^(1-r)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hdiff := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hgap r)
  rw [one_mul] at hdiff
  by_cases hx : 0≤x
  · simp only [signedPower,if_pos hx,if_pos (hx.trans hxy)]
    have h := power_superadditive hr hx hgap
    rw [show x+(y-x)=y by ring] at h
    linarith only [h,hdiff]
  by_cases hy : y≤0
  · rw [signedPower_of_nonpos hr₀ hy,signedPower_of_nonpos hr₀ (hxy.trans hy)]
    have h := power_superadditive hr (neg_nonneg.mpr hy) hgap
    rw [show -y+(y-x)= -x by ring] at h
    linarith only [h,hdiff]
  · have hx' := neg_nonneg.mpr (le_of_not_ge hx)
    have hy' := (le_of_not_ge hy : 0≤y)
    have convex := (convexOn_rpow hr).2 (show -x∈Ici 0 from hx') (show y∈Ici 0 from hy')
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at convex
    rw [show (1/2:ℝ)* -x+1/2*y=(y-x)/2 by ring,Real.div_rpow hgap (by norm_num)] at convex
    have scale : (2:ℝ)^(1-r)=2/(2:ℝ)^r := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
    rw [scale,div_mul_eq_mul_div,signedPower_of_nonpos hr₀ (le_of_not_ge hx),signedPower,if_pos hy']
    rw [show 2*(y-x)^r/(2:ℝ)^r=2*((y-x)^r/(2:ℝ)^r) by ring]
    linarith only [convex]

private theorem power_bregman_of_le {p a b : ℝ} (hp : 2<p) (hab : a≤b) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*(b-a)^p≤|b|^p := by
  rcases hab.eq_or_lt with h | h
  · subst b
    simp [Real.zero_rpow (by linarith : p≠0)]
  let C := (2:ℝ)^(2-p)
  let F (t : ℝ) := |t|^p-|a|^p-p*signedPower (p-1) a*(t-a)-C*(t-a)^p
  have df (t : ℝ) : HasDerivAt F
      (p*signedPower (p-1) t-p*signedPower (p-1) a-C*(p*(t-a)^(p-1))) t := by
    have linear := (hasDerivAt_id t).sub_const a
    have constant := (abs_power_derivative t hp).sub_const (|a|^p)
    have power := (Real.hasDerivAt_rpow_const (x := t-a) (p := p) (Or.inr (by linarith))).comp t linear
    convert (constant.sub (linear.const_mul (p*signedPower (p-1) a))).sub (power.const_mul C) using 1 <;>
      first | rfl | ring
  have mono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t _ ↦ (df t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (df t).hasDerivWithinAt)
    intro t ht
    have hat : a≤t := (interior_subset ht).1
    have bound := signedPower_strong_monotone (r := p-1) (by linarith) hat
    rw [show 1-(p-1)=2-p by ring] at bound
    change C*(t-a)^(p-1)≤_ at bound
    have scaled := mul_le_mul_of_nonneg_left bound (by linarith : 0≤p)
    nlinarith only [scaled]
  have hF : F a≤F b := mono ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h.le
  dsimp only [F,C] at hF
  simp only [sub_self,mul_zero,Real.zero_rpow (by linarith : p≠0)] at hF
  linarith only [hF]

/-- A uniform lower bound for the power divergence, valid across zero. -/
theorem power_bregman {p a b : ℝ} (hp : 2<p) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*|b-a|^p≤|b|^p := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact power_bregman_of_le hp h
  · have hNeg := power_bregman_of_le hp (neg_le_neg h)
    rw [abs_neg,abs_neg,show -b-(-a)=a-b by ring] at hNeg
    rw [abs_of_nonpos (sub_nonpos.mpr h),show -(b-a)=a-b by ring]
    simp only [signedPower_factor (show 1<p-1 by linarith),abs_neg] at hNeg ⊢
    nlinarith only [hNeg]


theorem zero_strip_variation_margin {p y y₀ S B : ℝ} (hp : 2<p)
    (hS : signedPower (p-1) y₀=S) :
    (p-1)*(B-|y₀|^p)+(2:ℝ)^(2-p)*|y-y₀|^p ≤ |y|^p-p*S*y+(p-1)*B := by
  have gap := power_bregman (a := y₀) (b := y) hp
  have prod := signedPower_mul_self (x := y₀) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring,hS] at prod
  rw [hS] at gap
  nlinarith only [gap,congrArg (fun x : ℝ ↦ p*x) prod]


end HlawkaTwoPlusTwo
end

section
open Set
open scoped BigOperators

namespace HlawkaDualInterpolation

theorem convex_negative_power {r : ℝ} (hr : r≤0) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ ↦ x^r) := by
  have slope (x : ℝ) (hx : 0<x) : HasDerivAt (fun x : ℝ ↦ x^r) (r*x^(r-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have differentiable : DifferentiableOn ℝ (fun x : ℝ ↦ x^r) (Ioi 0) :=
    fun x hx ↦ (slope x hx).differentiableAt.differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi (0:ℝ)) differentiable.continuousOn
  · simpa only [interior_Ioi] using differentiable
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(slope x hx).deriv,(slope y hy).deriv]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hr

theorem negative_power_tangent {r x c : ℝ} (hr : r≤0) (hx : 0<x) (hc : 0<c) :
    c^r+(r*c^(r-1))*(x-c)≤x^r := by
  have convex := convex_negative_power hr
  have derivative : HasDerivAt (fun t : ℝ ↦ t^r) (r*c^(r-1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc.ne')
  rcases lt_trichotomy c x with h | h | h
  · have secant := convex.le_slope_of_hasDerivAt (by exact hc) (by exact hx) h derivative
    rw [slope_def_field] at secant
    have inequality := (le_div_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]
  · subst x
    simp
  · have secant := convex.slope_le_of_hasDerivAt (by exact hx) (by exact hc) h derivative
    rw [slope_def_field] at secant
    have inequality := (div_le_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]

/-- The numerator at the interpolated exponent is bounded by its endpoint chord. -/
theorem log_affine_moment_chord {p₀ p₁ t b₀ b₁ x : ℝ}
    (hp₀ : 0<p₀) (hp₁ : 0<p₁) (ht : 0≤t) (ht₁ : t≤1) (hb₀ : 0<b₀) (hb₁ : 0<b₁) :
    (b₀^(1-t)*b₁^t)*|x|^((1-t)*p₀+t*p₁) ≤ (1-t)*(b₀*|x|^p₀)+t*(b₁*|x|^p₁) := by
  by_cases hx : x=0
  · have exponent : 0<(1-t)*p₀+t*p₁ := by
      rcases ht.eq_or_lt with h | h
      · simp [← h,hp₀]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) hp₀.le) (mul_pos h hp₁)
    simp [hx,Real.zero_rpow hp₀.ne',Real.zero_rpow hp₁.ne',Real.zero_rpow exponent.ne']
  have base : 0 < |x| := abs_pos.mpr hx
  calc
    _ = (b₀*|x|^p₀)^(1-t)*(b₁*|x|^p₁)^t := by
      rw [Real.mul_rpow hb₀.le (Real.rpow_nonneg base.le _),
        Real.mul_rpow hb₁.le (Real.rpow_nonneg base.le _),
        ← Real.rpow_mul base.le,← Real.rpow_mul base.le,Real.rpow_add base]
      ring_nf
    _ ≤ _ := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht₁) ht
      (mul_nonneg hb₀.le (Real.rpow_nonneg base.le _)) (mul_nonneg hb₁.le (Real.rpow_nonneg base.le _)) (by ring)

/-- Geometric interpolation of the dual coefficients gives an arithmetic
bound on the primal budget, with reciprocal-exponent interpolation weights. -/
theorem budget_log_affine_chord {r₀ r₁ t a₀ a₁ : ℝ}
    (hr₀ : 0<r₀) (hr₁ : 0<r₁) (ht : 0≤t) (ht₁ : t≤1) (ha₀ : 0<a₀) (ha₁ : 0<a₁) :
    let r := (1-t)*r₀+t*r₁
    ((a₀^(-r₀))^(1-t)*(a₁^(-r₁))^t)^(-1/r)
      ≤ ((1-t)*r₀/r)*a₀+(t*r₁/r)*a₁ := by
  dsimp only
  let r := (1-t)*r₀+t*r₁
  change ((a₀^(-r₀))^(1-t)*(a₁^(-r₁))^t)^(-1/r)≤((1-t)*r₀/r)*a₀+(t*r₁/r)*a₁
  have hr : 0<r := by
    rcases ht.eq_or_lt with h | h
    · simp [r,← h,hr₀]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) hr₀.le) (mul_pos h hr₁)
  have lam₀ : 0≤(1-t)*r₀/r := div_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) hr₀.le) hr.le
  have lam₁ : 0≤t*r₁/r := div_nonneg (mul_nonneg ht hr₁.le) hr.le
  rw [Real.mul_rpow (Real.rpow_nonneg (Real.rpow_nonneg ha₀.le _) _)
    (Real.rpow_nonneg (Real.rpow_nonneg ha₁.le _) _),← Real.rpow_mul,← Real.rpow_mul,
    ← Real.rpow_mul,← Real.rpow_mul]
  · rw [show (-r₀)*((1-t)*(-1/r))=(1-t)*r₀/r by ring,
      show (-r₁)*(t*(-1/r))=t*r₁/r by ring]
    exact Real.geom_mean_le_arith_mean2_weighted lam₀ lam₁ ha₀.le ha₁.le (by rw [← add_div]; exact div_self hr.ne')
  all_goals positivity


/-- An affine lower comparison checked at weight vertices is valid at every
convex combination of those vertices. -/
theorem affine_domination_of_vertices {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    {r : ℝ} (hr : r≤0) (mix : ν → ℝ) (hw : ∀ v, 0≤mix v) (hmass : ∑ v,mix v=1)
    (c : ι → ℝ) (hc : ∀ i, 0<c i) (w : ν → ι → ℝ) (hPositive : ∀ i, 0<∑ v,mix v*w v i)
    (β : ν → κ → ℝ) (A : κ → ℝ) (B : ι → ℝ) (hB : ∀ i, 0≤B i)
    (hVertices : ∀ v, (∑ j,β v j*A j) ≤
        ∑ i,((c i)^r+(r*(c i)^(r-1))*(w v i-c i))*B i) :
    (∑ j,(∑ v,mix v*β v j)*A j) ≤ ∑ i,(∑ v,mix v*w v i)^r*B i := by
  let L (i : ι) (x : ℝ) := (r*(c i)^(r-1))*x+((c i)^r-(r*(c i)^(r-1))*c i)
  have affine (i : ι) (x : ℝ) : L i x=(c i)^r+(r*(c i)^(r-1))*(x-c i) := by dsimp [L]; ring
  have weights (i : ι) : (∑ v,mix v*L i (w v i))=L i (∑ v,mix v*w v i) := by
    dsimp [L]
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,Finset.mul_sum,hmass,one_mul]
    apply congrArg₂ (·+·) _ rfl
    apply Finset.sum_congr rfl
    intro v _
    ring
  calc
    _ = ∑ v,mix v*(∑ j,β v j*A j) := by
      simp only [Finset.sum_mul,Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ v,mix v*(∑ i,L i (w v i)*B i) := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (hw v)
      simpa only [affine] using hVertices v
    _ = ∑ i,L i (∑ v,mix v*w v i)*B i := by
      simp only [Finset.mul_sum,← mul_assoc,← weights,Finset.sum_mul]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (by rw [affine]; exact negative_power_tangent hr (hPositive i) (hc i)) (hB i)

theorem budget_of_vertex_coefficients {ι ν : Type*} [Fintype ι] [Fintype ν]
    {r : ℝ} (hr : r≤0) (mix : ν → ℝ) (hw : ∀ v, 0≤mix v) (hmass : ∑ v,mix v=1)
    (β : ν → ι → ℝ) (hβ : ∀ v i, 0<β v i) (C : ν → ℝ)
    (hC : ∀ v, (∑ i,(β v i)^r)≤C v) :
    (∑ i,(∑ v,mix v*β v i)^r)≤∑ v,mix v*C v := by
  calc
    _ ≤ ∑ i,∑ v,mix v*(β v i)^r := by
      apply Finset.sum_le_sum
      intro i _
      exact (convex_negative_power hr).map_sum_le (fun v _ ↦ hw v) hmass (fun v _ ↦ hβ v i)
    _ = ∑ v,mix v*(∑ i,(β v i)^r) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hC v) (hw v)

private theorem quadratic_derivative (M x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (M/2)*y^2) (M*x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul (M/2) using 1 <;> first | rfl | (simp only [id_eq]; ring)

private theorem concave_sub_quadratic {lo hi M : ℝ} {F D DD : ℝ → ℝ}
    (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    ConcaveOn ℝ (Icc lo hi) (fun x : ℝ ↦ F x-(M/2)*x^2) := by
  have linear (x : ℝ) : HasDerivAt (fun y : ℝ ↦ M*y) M x := by
    simpa using (hasDerivAt_id x).const_mul M
  exact
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x ↦ D x-M*x) (f'' := fun x ↦ DD x-M)
      (convex_Icc lo hi) (hF.sub ((continuous_const.mul (continuous_id.pow 2)).continuousOn))
      (fun x hx ↦ (hD x hx).sub (quadratic_derivative M x).hasDerivWithinAt)
      (fun x hx ↦ (hDD x hx).sub (linear x).hasDerivWithinAt)
      (fun x hx ↦ sub_nonpos.mpr (hBound x hx))

/-- An upper bound on the second derivative controls the loss from using
endpoint lower bounds. -/
theorem lower_chord_of_second_derivative {lo hi M t : ℝ} {F D DD : ℝ → ℝ}
    (hInt : lo≤hi) (ht : 0≤t) (ht₁ : t≤1) (hM : 0≤M) (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    (1-t)*F lo+t*F hi-M*(hi-lo)^2/8 ≤ F ((1-t)*lo+t*hi) := by
  have concave := concave_sub_quadratic hF hD hDD hBound
  have h := concave.2 (show lo ∈ Icc lo hi from ⟨le_rfl,hInt⟩) (show hi ∈ Icc lo hi from ⟨hInt,le_rfl⟩)
    (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at h
  have hVariance : (1-t)*lo^2+t*hi^2-((1-t)*lo+t*hi)^2=t*(1-t)*(hi-lo)^2 := by ring
  have hMax : t*(1-t)≤1/4 := by nlinarith only [sq_nonneg (t-1/2)]
  have hScale := mul_le_mul_of_nonneg_left hMax (mul_nonneg (by positivity : 0≤M/2) (sq_nonneg (hi-lo)))
  nlinarith only [h,hScale,congrArg (fun x : ℝ ↦ M/2*x) hVariance]

theorem upper_taylor_of_second_derivative {s M : ℝ} {F D DD : ℝ → ℝ}
    (hs : 0≤s) (hF : ContinuousOn F (Icc 0 s)) (hD₀ : HasDerivAt F (D 0) 0)
    (hD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt F (D x) (interior (Icc 0 s)) x)
    (hDD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt D (DD x) (interior (Icc 0 s)) x)
    (hBound : ∀ x ∈ interior (Icc 0 s), DD x≤M) :
    F s≤F 0+s*D 0+(M/2)*s^2 := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  have concave := concave_sub_quadratic hF hD hDD hBound
  have secant := concave.slope_le_of_hasDerivAt
    (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩) (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h
    (hD₀.sub (quadratic_derivative M 0))
  rw [slope_def_field,sub_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero,mul_zero,sub_zero] at secant
  have scaled := (div_le_iff₀ h).mp secant
  linarith only [scaled]


/-- A lower bound on the scalar cap from the light weight and a cyclic trial. -/
theorem light_cap_lower {q K w : ℝ} (hq : 1≤q) (hK : 1≤K) (hw : 0≤w) (hw₂ : w≤1/2) :
    1+q*((1-2*w)*(1-1/K))≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  have Kpos : 0<K := zero_lt_one.trans_le hK
  have inv_nonneg : 0≤1/K := div_nonneg zero_le_one Kpos.le
  have inv_le : 1/K≤1 := (div_le_iff₀ Kpos).2 (by simpa using hK)
  have bi := (convexOn_rpow hq).2 (show (1/K)∈Ici 0 from inv_nonneg)
    (show (2-1/K)∈Ici 0 by exact sub_nonneg.mpr (inv_le.trans (by norm_num)))
    hw (by linarith : 0≤1-w) (by ring : w+(1-w)=1)
  simp only [smul_eq_mul] at bi
  have change_mean : w*(1/K)+(1-w)*(2-1/K)=1+(1-2*w)*(1-1/K) := by ring
  rw [change_mean] at bi
  have mean_change : 0≤(1-2*w)*(1-1/K) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr inv_le)
  exact (one_add_mul_self_le_rpow_one_add (by linarith only [mean_change]) hq).trans bi


theorem cyclic_trial_one_lower {p : ℝ} (hp : (11/4:ℝ)≤p) :
    (253/250:ℝ)≤(3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1)) := by
  have hp₀ : 0<p := by linarith
  have hroot₁ : 1<(3:ℝ)^(1/p) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3)
      (one_div_pos.mpr hp₀)
    simpa only [Real.one_rpow] using h
  have hroot_upper : (3:ℝ)^(1/p)≤759/509 := by
    have hlo : (1/p:ℝ)≤4/11 := (div_le_iff₀ hp₀).2 (by linarith)
    calc
      _ ≤ (3:ℝ)^(4/11:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
      _ ≤ 759/509 := by
        apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : (0:ℝ)<11)).1
        rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤3),show (4/11:ℝ)*11=4 by norm_num,
          ← Nat.cast_ofNat (R := ℝ) (n := 4),Real.rpow_natCast,
          ← Nat.cast_ofNat (R := ℝ) (n := 11),Real.rpow_natCast]
        norm_num
  apply (le_div_iff₀ (by linarith only [hroot₁] : 0<3*((3:ℝ)^(1/p)-1))).2
  linarith only [hroot_upper]


theorem small_weight_exclusion_above_275 {p K w δ : ℝ}
    (hpL : (11/4:ℝ)≤p) (hpU : p≤(33/10:ℝ)) (hK : (253/250:ℝ)≤K)
    (hw : 0≤w) (hwU : w≤(47/100:ℝ))
    (hcap : w*(1/K)^(p/(p-1))+(1-w)*(2-1/K)^(p/(p-1)) < 1+2*δ) :
    (27/52900:ℝ)<δ := by
  have hq : (33/23:ℝ)≤p/(p-1) := (le_div_iff₀ (by linarith : 0<p-1)).2 (by linarith)
  have hK₀ : 0<K := by linarith only [hK]
  have hMoment := light_cap_lower (q := p/(p-1)) (by linarith only [hq])
    (by linarith only [hK]) hw (by linarith only [hwU])
  have hInv : 1/K≤250/253 := (div_le_iff₀ hK₀).2 (by linarith only [hK])
  have h1 : (3/50:ℝ)≤1-2*w := by linarith only [hwU]
  have h2 : (3/253:ℝ)≤1-1/K := by linarith only [hInv]
  have prod := mul_le_mul h1 h2 (by norm_num : (0:ℝ)≤3/253) (by linarith only [h1])
  have prodq := mul_le_mul hq prod (by positivity : 0≤(3/50:ℝ)*(3/253)) (by linarith only [hq])
  linarith only [prodq,hMoment,hcap]


theorem light_cap_quadratic {q K w : ℝ} (hqL : (33/23:ℝ)≤q) (hqU : q≤2)
    (hK : 1≤K) (hw : w≤1/2) :
    1+(3/20)*(1-1/K)^2≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  let d := 1-1/K
  have Kpos : 0<K := zero_lt_one.trans_le hK
  have h_inv : 0<1/K := one_div_pos.mpr Kpos
  have hd₀ : 0≤d := sub_nonneg.mpr ((div_le_iff₀ Kpos).2 (by simpa using hK))
  have hd₁ : d<1 := by dsimp [d]; linarith
  let G (x : ℝ) := x^q-(3/20)*(x-1)^2
  let D (x : ℝ) := q*x^(q-1)-(3/10)*(x-1)
  let DD (x : ℝ) := q*(q-1)*x^(q-2)-3/10
  have d₁ (x : ℝ) (hx : 0<x) : HasDerivAt G (D x) x := by
    have h := (Real.hasDerivAt_rpow_const (x := x) (p := q) (Or.inl hx.ne')).sub
      ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul (3/20))
    convert h using 1 <;> first | rfl | (dsimp [D]; simp; ring)
  have d₂ (x : ℝ) (hx : 0<x) : HasDerivAt D (DD x) x := by
    have h := ((Real.hasDerivAt_rpow_const (x := x) (p := q-1) (Or.inl hx.ne')).const_mul q).sub
      (((hasDerivAt_id x).sub_const 1).const_mul (3/10))
    convert h using 1 <;> first | rfl | (dsimp [DD]; simp; ring)
  have positive (x : ℝ) (hx : x∈Icc (1-d) (1+d)) : 0<x := by linarith only [hx.1,hd₁]
  have lower (x : ℝ) (hx : x∈Icc (1-d) (1+d)) : 0≤DD x := by
    have powLower : (1/2:ℝ)≤x^(q-2) := by
      have bound := Real.rpow_le_rpow_of_nonpos (positive x hx) (by linarith only [hx.2,hd₁] : x≤2)
        (sub_nonpos.mpr hqU)
      have tiny := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by linarith only [hqL] : (-1:ℝ)≤q-2)
      rw [Real.rpow_neg_one] at tiny
      norm_num at tiny
      exact tiny.trans bound
    have product := mul_le_mul (show (33/23:ℝ)≤q from hqL) (show (10/23:ℝ)≤q-1 by linarith)
      (by norm_num : (0:ℝ)≤10/23) (by linarith)
    have combined := mul_le_mul product powLower (by norm_num : (0:ℝ)≤1/2) (by linarith only [product])
    dsimp [DD]
    linarith only [combined]
  have cv : ConvexOn ℝ (Icc (1-d) (1+d)) G := convexOn_of_hasDerivWithinAt2_nonneg
    (convex_Icc _ _) (fun x hx ↦ (d₁ x (positive x hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (d₁ x (positive x (interior_subset hx))).hasDerivWithinAt)
    (fun x hx ↦ (d₂ x (positive x (interior_subset hx))).hasDerivWithinAt)
    (fun x hx ↦ lower x (interior_subset hx))
  have jensen := cv.2 (show 1-d∈Icc (1-d) (1+d) from ⟨le_rfl,by linarith⟩)
    (show 1+d∈Icc (1-d) (1+d) from ⟨by linarith,le_rfl⟩)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul] at jensen
  rw [show (1/2:ℝ)*(1-d)+1/2*(1+d)=1 by ring] at jensen
  dsimp only [G] at jensen
  simp only [Real.one_rpow] at jensen
  have average : 1+(3/20)*d^2≤(1/2:ℝ)*(1-d)^q+(1/2)*(1+d)^q := by nlinarith only [jensen]
  have ordered := Real.rpow_le_rpow (by linarith : 0≤1-d) (by linarith : 1-d≤1+d)
    (by linarith only [hqL] : 0≤q)
  have shifted := mul_le_mul_of_nonneg_left ordered (by linarith only [hw] : 0≤1/2-w)
  have rise : (1/2:ℝ)*(1-d)^q+(1/2)*(1+d)^q≤w*(1-d)^q+(1-w)*(1+d)^q := by nlinarith only [shifted]
  have lowerEnd : 1-d=1/K := by dsimp [d]; ring
  have upperEnd : 1+d=2-1/K := by dsimp [d]; ring
  have h := average.trans rise
  rw [lowerEnd,upperEnd] at h
  exact h


/-- Averaging the two symmetric second derivatives gives the quadratic coefficient
at the center throughout the full interval. -/
theorem light_cap_centered_quadratic {q K w : ℝ} (hqL : 1≤q) (hqU : q≤2)
    (hK : 1≤K) (hw : w≤1/2) :
    1+(q*(q-1)/2)*(1-1/K)^2≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  let d := 1-1/K
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hd : 0≤d := sub_nonneg.mpr ((div_le_iff₀ hK₀).2 (by simpa using hK))
  have hd₁ : d<1 := by dsimp only [d]; linarith only [one_div_pos.mpr hK₀]
  let F (t : ℝ) := ((1-t)^q+(1+t)^q)/2
  let D (t : ℝ) := (-q*(1-t)^(q-1)+q*(1+t)^(q-1))/2
  let DD (t : ℝ) := q*(q-1)*((1-t)^(q-2)+(1+t)^(q-2))/2
  have positive {t : ℝ} (ht : t∈Icc 0 d) : 0<1-t ∧ 0<1+t :=
    ⟨sub_pos.mpr (ht.2.trans_lt hd₁),by linarith only [ht.1]⟩
  have leftSide (t : ℝ) (ht : t∈Icc 0 d) (r : ℝ) :
      HasDerivAt (fun z : ℝ ↦ (1-z)^r) (-r*(1-t)^(r-1)) t := by
    simpa using (((hasDerivAt_id t).const_sub 1).rpow_const (p := r) (Or.inl (positive ht).1.ne'))
  have rightSide (t : ℝ) (ht : t∈Icc 0 d) (r : ℝ) :
      HasDerivAt (fun z : ℝ ↦ (1+z)^r) (r*(1+t)^(r-1)) t := by
    simpa using (((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl (positive ht).2.ne'))
  have first (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt F (D t) t :=
    ((leftSide t ht q).add (rightSide t ht q)).div_const 2
  have second (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt D (DD t) t := by
    have h := (((leftSide t ht (q-1)).const_mul (-q)).add
      ((rightSide t ht (q-1)).const_mul q)).div_const 2
    have identity : DD t=((-q)*(-(q-1)*(1-t)^(q-1-1))+q*((q-1)*(1+t)^(q-1-1)))/2 := by
      dsimp only [DD]
      rw [show q-1-1=q-2 by ring]
      ring
    rw [identity]
    exact h
  have bound (t : ℝ) (ht : t∈Icc 0 d) : q*(q-1)≤DD t := by
    have nq : q-2≤0 := sub_nonpos.mpr hqU
    have a := negative_power_tangent nq (positive ht).1 (zero_lt_one : (0:ℝ)<1)
    have b := negative_power_tangent nq (positive ht).2 (zero_lt_one : (0:ℝ)<1)
    simp only [Real.one_rpow, mul_one] at a b
    have average : 1≤((1-t)^(q-2)+(1+t)^(q-2))/2 := by linarith only [a,b]
    have h := mul_le_mul_of_nonneg_left average (by positivity : 0≤q*(q-1))
    dsimp only [DD]
    linarith only [h]
  have taylor := upper_taylor_of_second_derivative (M := -(q*(q-1))) hd
    (fun t ht ↦ (first t ht).neg.continuousAt.continuousWithinAt)
    (first 0 ⟨le_rfl,hd⟩).neg
    (fun t ht ↦ (first t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ (second t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ neg_le_neg (bound t (interior_subset ht)))
  simp only [Pi.neg_apply,show F 0=1 by simp [F], show D 0=0 by simp [D],neg_zero,mul_zero,add_zero] at taylor
  have centered : 1+q*(q-1)/2*d^2≤F d := by linarith only [taylor]
  have rise := Real.rpow_le_rpow (positive (t := d) ⟨hd,le_rfl⟩).1.le
    (by linarith only [hd] : 1-d≤1+d) (zero_le_one.trans hqL)
  have weighted := mul_le_mul_of_nonneg_left rise (show 0≤1/2-w by linarith only [hw])
  have shifted : F d≤w*(1-d)^q+(1-w)*(1+d)^q := by
    dsimp only [F]
    linarith only [weighted]
  rw [show 1-d=1/K by dsimp only [d]; ring,show 1+d=2-1/K by dsimp only [d]; ring] at shifted
  exact centered.trans shifted


theorem half_contact_exclusion_above_275 {p K w δ : ℝ}
    (hpL : (11/4:ℝ)≤p) (hpU : p≤(33/10:ℝ)) (hK : (253/250:ℝ)≤K) (hw : w≤1/2)
    (hcap : w*(1/K)^(p/(p-1))+(1-w)*(2-1/K)^(p/(p-1)) < 1+2*δ) :
    (1/100000:ℝ)<δ := by
  have hp₀ : 0<p-1 := by linarith
  have hqL : (33/23:ℝ)≤p/(p-1) := (le_div_iff₀ hp₀).2 (by linarith)
  have hqU : p/(p-1)≤2 := (div_le_iff₀ hp₀).2 (by linarith)
  have hK₀ : 0<K := by linarith only [hK]
  have hInv : 1/K≤250/253 := (div_le_iff₀ hK₀).2 (by linarith only [hK])
  have hStep : (3/253:ℝ)≤1-1/K := by linarith only [hInv]
  have hSquare := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/253) hStep 2
  have hQuadratic := light_cap_quadratic hqL hqU (by linarith only [hK]) hw
  linarith only [hSquare,hQuadratic,hcap]


/-- A Hessian lower bound pays for the displacement of a sampled center
from a true stationary point. The path is parameterized on the unit interval. -/
theorem lower_of_two_direction_curvature {m gx gy dx dy : ℝ} {F D DD : ℝ → ℝ}
    (hm : 0<m) (hF : ContinuousOn F (Icc 0 1))
    (hD₀ : HasDerivAt F (gx*dx+gy*dy) 0) (hOrigin : D 0=gx*dx+gy*dy)
    (hD : ∀ x ∈ interior (Icc 0 1), HasDerivWithinAt F (D x) (interior (Icc 0 1)) x)
    (hDD : ∀ x ∈ interior (Icc 0 1), HasDerivWithinAt D (DD x) (interior (Icc 0 1)) x)
    (hBound : ∀ x ∈ interior (Icc 0 1), m*(dx^2+dy^2)≤DD x) :
    F 0-(gx^2+gy^2)/(2*m)≤F 1 := by
  have start : HasDerivAt F (D 0) 0 := hOrigin.symm ▸ hD₀
  have taylor := upper_taylor_of_second_derivative (s := (1:ℝ))
    (M := -m*(dx^2+dy^2)) zero_le_one hF.neg start.neg
    (fun x hx ↦ (hD x hx).neg) (fun x hx ↦ (hDD x hx).neg)
    (fun x hx ↦ by rw [neg_mul]; exact neg_le_neg (hBound x hx))
  simp only [Pi.neg_apply,one_mul,one_pow,mul_one,hOrigin] at taylor
  have center : -(gx^2+gy^2)/(2*m)≤gx*dx+gy*dy+(m/2)*(dx^2+dy^2) := by
    apply (div_le_iff₀ (by positivity : 0<2*m)).2
    nlinarith only [sq_nonneg (m*dx+gx),sq_nonneg (m*dy+gy)]
  rw [neg_div] at center
  nlinarith only [taylor,center]


end HlawkaDualInterpolation
end

section
open Set Real
open scoped BigOperators

namespace HlawkaDualHalfFar

private noncomputable def exponentPower (x p : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (Real.log x * p)

private theorem exponentPower_eq {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    exponentPower x p = x ^ p := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [exponentPower, Real.zero_rpow hp.ne']
  · simp [exponentPower, h.ne', Real.rpow_def_of_pos h]

private theorem exponentPower_derivative (x p : ℝ) :
    HasDerivAt (exponentPower x) (Real.log x * exponentPower x p) p := by
  by_cases hx : x = 0
  · subst x
    rw [show exponentPower 0 = fun _ ↦ 0 by funext q; simp [exponentPower]]
    simpa using hasDerivAt_const p (0 : ℝ)
  · rw [show exponentPower x = fun t ↦ Real.exp (Real.log x * t) by
      funext q; simp [exponentPower, hx]]
    convert (((hasDerivAt_id' p).const_mul (Real.log x)).exp) using 1
    ring

private theorem exponentPower_curvature {x p : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1)
    (hp : (27/10 : ℝ) ≤ p) :
    0 ≤ Real.log x ^ 2 * exponentPower x p ∧
    Real.log x ^ 2 * exponentPower x p ≤ (2/25 : ℝ) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    norm_num [exponentPower]
  have hp₀ : 0 < p := by linarith
  rw [exponentPower_eq h.le hp₀, Real.rpow_def_of_pos h]
  refine ⟨by positivity, ?_⟩
  let y := -Real.log x * p / 2
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (neg_nonneg.mpr (Real.log_nonpos h.le hx₁)) hp₀.le) (by norm_num)
  have scaled : (y * Real.exp (-y)) ^ 2 ≤ Real.exp (-1 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (Real.mul_exp_neg_le_exp_neg_one y) 2
  have hsv : Real.exp (2 : ℝ) ≥ 7 := by
    have hsum := Real.sum_le_exp_of_nonneg (x := (2:ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ] at hsum ⊢
    exact hsum
  have hexp : Real.exp (-1 : ℝ) ^ 2 ≤ 1 / 7 := by
    rw [pow_two, ← Real.exp_add, show (-1:ℝ)+(-1) = -(2:ℝ) by norm_num, Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<7) hsv
  have hform : (y * Real.exp (-y)) ^ 2 =
      (p/2)^2 * (Real.log x ^ 2 * Real.exp (Real.log x * p)) := by
    rw [mul_pow, pow_two (Real.exp (-y)), ← Real.exp_add,
      show -y + -y = Real.log x * p by dsimp [y]; ring]
    dsimp [y]
    ring
  rw [hform] at scaled
  have hsmall : ((27/20 : ℝ)^2) * (Real.log x ^ 2 * Real.exp (Real.log x * p)) ≤
      (p/2)^2 * (Real.log x ^ 2 * Real.exp (Real.log x * p)) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith only [hsmall.trans (scaled.trans hexp)]

/-- An exponent interval costs at most its squared width divided by fifty.
The positive perspectives have total coefficient two, and the negative
perspectives only decrease the second derivative. -/
theorem exponent_lower_chord {ι κ : Type*} [Fintype ι] [Fintype κ]
    {a : ι → ℝ} {b : κ → ℝ} {x : ι → ℝ} {z : κ → ℝ} {lo hi t : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, x i ∈ Icc 0 1) (hz : ∀ i, z i ∈ Icc 0 1)
    (hm : ∑ i, a i ≤ 2) (hlo : (27/10:ℝ) ≤ lo) (hInt : lo ≤ hi)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1-t)*(∑ i, a i*(x i)^lo - ∑ i, b i*(z i)^lo) +
      t*(∑ i, a i*(x i)^hi - ∑ i, b i*(z i)^hi) - (hi-lo)^2/50 ≤
        (∑ i, a i*(x i)^((1-t)*lo+t*hi) - ∑ i, b i*(z i)^((1-t)*lo+t*hi)) := by
  let F p := ∑ i, a i*exponentPower (x i) p - ∑ i, b i*exponentPower (z i) p
  let D p := ∑ i, (a i * Real.log (x i))*exponentPower (x i) p -
    ∑ i, (b i * Real.log (z i))*exponentPower (z i) p
  let DD p := ∑ i, a i*(Real.log (x i)^2*exponentPower (x i) p) -
    ∑ i, b i*(Real.log (z i)^2*exponentPower (z i) p)
  have d p : HasDerivAt F (D p) p := by
    have left := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (x i) p).const_mul (a i))
    have right := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (z i) p).const_mul (b i))
    simpa only [F, D, mul_assoc] using left.fun_sub right
  have dd p : HasDerivAt D (DD p) p := by
    have left := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (x i) p).const_mul (a i * Real.log (x i)))
    have right := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
      (exponentPower_derivative (z i) p).const_mul (b i * Real.log (z i)))
    simpa only [D, DD, pow_two, mul_assoc] using left.fun_sub right
  have bound p (hp : p ∈ interior (Icc lo hi)) : DD p ≤ 4/25 := by
    have hp₀ := hlo.trans (interior_subset hp).1
    have hL : ∑ i, a i*(Real.log (x i)^2*exponentPower (x i) p) ≤ ∑ i, a i*(2/25:ℝ) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (exponentPower_curvature (hx i).1 (hx i).2 hp₀).2 (ha i)
    have hR : 0 ≤ ∑ i, b i*(Real.log (z i)^2*exponentPower (z i) p) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hb i) (exponentPower_curvature (hz i).1 (hz i).2 hp₀).1
    rw [← Finset.sum_mul] at hL
    dsimp only [DD]
    linarith only [hL, hR, hm]
  have chord := HlawkaDualInterpolation.lower_chord_of_second_derivative
    hInt ht ht₁ (by norm_num : (0:ℝ)≤4/25) (fun p _ ↦ (d p).continuousAt.continuousWithinAt)
    (fun p _ ↦ (d p).hasDerivWithinAt) (fun p _ ↦ (dd p).hasDerivWithinAt) bound
  have change p (hp : 0 < p) : F p = ∑ i, a i*(x i)^p - ∑ i, b i*(z i)^p := by
    simp only [F]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (a i * ·) (exponentPower_eq (hx i).1 hp)
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (b i * ·) (exponentPower_eq (hz i).1 hp)
  have hmean : lo ≤ (1-t)*lo+t*hi := by nlinarith only [mul_nonneg ht (sub_nonneg.mpr hInt)]
  rw [change lo (by linarith), change hi (by linarith), change _ (by linarith)] at chord
  nlinarith only [chord]


open HlawkaTwoPlusTwo

noncomputable def perspective (p m f : ℝ) : ℝ := m*|f/m|^p

theorem perspective_tangent {p m₀ f₀ m f : ℝ} (hp : 2 < p) (hm₀ : 0 < m₀) (hm : 0 < m) :
    ((1-p)*|f₀/m₀|^p)*m+(p*signedPower (p-1) (f₀/m₀))*f ≤ perspective p m f := by
  have hline (t : ℝ) (ht : t ∈ Icc 0 1) : 0 < m₀ + (m-m₀)*t := by
    have h := mul_nonneg ht.1 hm.le
    rcases ht.2.eq_or_lt with h₁ | h₁
    · rw [h₁]; linarith
    · nlinarith only [mul_pos (sub_pos.mpr h₁) hm₀, h]
  have line := powPerspective_tangent (a := m₀) (b := m-m₀) (x := f₀) (v := f-f₀)
    hp (zero_le_one : (0:ℝ)≤1) hline
  have moment := signedPower_mul_self (x := f₀/m₀) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring] at moment
  simp only [powPerspective, powPerspectiveDeriv, mul_zero, add_zero, one_mul, mul_one,
    add_sub_cancel, perspective] at line ⊢
  convert line using 1
  rw [← moment]
  field_simp [hm₀.ne']
  ring

private theorem convex_abs_power {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun f : ℝ ↦ |f|^p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hTriangle : |a*x+b*y| ≤ a*|x|+b*|y| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  apply (Real.rpow_le_rpow (abs_nonneg _) hTriangle (zero_le_one.trans hp)).trans
  simpa only [smul_eq_mul] using (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab

theorem perspective_jensen {ι : Type*} [Fintype ι] {p M : ℝ} {l m f : ι → ℝ}
    (hp : 1 ≤ p) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, 0 < m i)
    (hM : 0 < M) (hMass : M = ∑ i, l i*m i) :
    perspective p M (∑ i, l i*f i) ≤ ∑ i, l i*perspective p (m i) (f i) := by
  let u i := l i*m i/M
  have hu i : 0 ≤ u i := div_nonneg (mul_nonneg (hl i) (hm i).le) hM.le
  have hu₁ : ∑ i, u i = 1 := by
    simp only [u, ← Finset.sum_div, ← hMass, div_self hM.ne']
  have eq_mean : (∑ i, u i*(f i/m i)) = (∑ i, l i*f i)/M := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [(hm i).ne', hM.ne']
  have j := (convex_abs_power hp).map_sum_le (t := Finset.univ) (w := u) (p := fun i ↦ f i/m i)
    (fun i _ ↦ hu i) hu₁ (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, eq_mean] at j
  have b := mul_le_mul_of_nonneg_left j hM.le
  unfold perspective
  rw [Finset.mul_sum] at b
  have same : ∑ i, M*(u i*|f i/m i|^p) = ∑ i, l i*(m i*|f i/m i|^p) := by
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [hM.ne']
  rwa [same] at b


/-- Integer powers certify both directions of each rational endpoint enclosure. -/
theorem power_enclosure {x lower upper : ℝ} {n d : ℕ}
    (hx : 0 ≤ x) (hl : 0 ≤ lower) (hu : 0 ≤ upper) (hd : 0 < d)
    (hL : lower^d ≤ x^n) (hU : x^n ≤ upper^d) :
    lower ≤ x^((n:ℝ)/d) ∧ x^((n:ℝ)/d) ≤ upper := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have exponent : ((n:ℝ)/d)*(d:ℝ)=(n:ℝ) := div_mul_cancel₀ _ hd'.ne'
  have value : (x^((n:ℝ)/d))^(d:ℝ)=x^n := by
    rw [← Real.rpow_mul hx, exponent, Real.rpow_natCast]
  have nonnegative := Real.rpow_nonneg hx ((n:ℝ)/d)
  refine ⟨(Real.rpow_le_rpow_iff hl nonnegative hd').1 ?_,
    (Real.rpow_le_rpow_iff nonnegative hu hd').1 ?_⟩
  · rwa [value, Real.rpow_natCast]
  · rwa [value, Real.rpow_natCast]


private theorem weighted_sum_swap {β T : Type*} [Fintype β] [Fintype T]
    (l : β → ℝ) (u : β → T → ℝ) :
    ∑ k, l k*(∑ i, u k i) = ∑ i, ∑ k, l k*u k i := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- A common tangent and convexity transfer a verified corner bound to a mixture. -/
theorem perspective_gap_of_vertices {β I J : Type*} [Fintype β] [Fintype I] [Fintype J]
    {p gap : ℝ} {l : β → ℝ} {c a b m f : I → ℝ} {n g : J → ℝ}
    {M F : β → I → ℝ} {N G : β → J → ℝ}
    (hp : 1 ≤ p) (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k = 1) (hc : ∀ i, 0 ≤ c i)
    (hn : ∀ j, 0 < n j) (hN : ∀ k j, 0 < N k j)
    (hm : ∀ i, m i = ∑ k, l k*M k i) (hf : ∀ i, f i = ∑ k, l k*F k i)
    (hn' : ∀ j, n j = ∑ k, l k*N k j) (hg : ∀ j, g j = ∑ k, l k*G k j)
    (lower : ∀ i, a i*m i+b i*f i ≤ perspective p (m i) (f i))
    (corners : ∀ k, gap ≤ ∑ i, c i*(a i*M k i+b i*F k i) - ∑ j, perspective p (N k j) (G k j)) :
    gap ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let avg (u : β → ℝ) := ∑ k, l k*u k
  have avg_sub (u v : β → ℝ) : avg (fun k ↦ u k-v k) = avg u-avg v := by
    simp only [avg, mul_sub, Finset.sum_sub_distrib]
  have hA i : avg (fun k ↦ c i*(a i*M k i+b i*F k i)) = c i*(a i*m i+b i*f i) := by
    rw [hm i, hf i]
    simp only [avg, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hB j : perspective p (n j) (g j) ≤ avg (fun k ↦ perspective p (N k j) (G k j)) := by
    rw [hg j]
    exact perspective_jensen hp hl (fun k ↦ hN k j) (hn j) (hn' j)
  calc
    gap = avg (fun _ ↦ gap) := by simp [avg, ← Finset.sum_mul, hl₁]
    _ ≤ avg (fun k ↦ ∑ i, c i*(a i*M k i+b i*F k i) - ∑ j, perspective p (N k j) (G k j)) := by
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (corners k) (hl k)
    _ = ∑ i, c i*(a i*m i+b i*f i) - ∑ j, avg (fun k ↦ perspective p (N k j) (G k j)) := by
      rw [avg_sub]
      congr 1
      · exact (weighted_sum_swap l (fun k i ↦ c i*(a i*M k i+b i*F k i))).trans
          (Finset.sum_congr rfl (fun i _ ↦ hA i))
      · exact weighted_sum_swap l (fun k j ↦ perspective p (N k j) (G k j))
    _ ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
      exact sub_le_sub (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (lower i) (hc i)))
        (Finset.sum_le_sum fun j _ ↦ hB j)


theorem perspective_gap_of_exponents {I J : Type*} [Fintype I] [Fintype J]
    {lo hi p : ℝ} {c m f : I → ℝ} {n g : J → ℝ}
    (hlo : (27/10:ℝ) ≤ lo) (hInt : lo < hi) (hp : p ∈ Icc lo hi)
    (hcm : ∀ i, 0 ≤ c i*m i) (hn : ∀ j, 0 ≤ n j)
    (hf : ∀ i, |f i/m i| ≤ 1) (hg : ∀ j, |g j/n j| ≤ 1) (hMass : ∑ i, c i*m i ≤ 2)
    (hL : (hi-lo)^2/50 ≤ ∑ i, c i*perspective lo (m i) (f i) - ∑ j, perspective lo (n j) (g j))
    (hU : (hi-lo)^2/50 ≤ ∑ i, c i*perspective hi (m i) (f i) - ∑ j, perspective hi (n j) (g j)) :
    0 ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let t := (p-lo)/(hi-lo)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hInt.le)
  have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr hInt)).2 (by linarith [hp.2])
  have hMix : (1-t)*lo+t*hi=p := by
    dsimp only [t]
    field_simp [ne_of_gt (sub_pos.mpr hInt)]
    ring
  have bound := exponent_lower_chord hcm hn (fun i ↦ ⟨abs_nonneg _,hf i⟩) (fun j ↦ ⟨abs_nonneg _,hg j⟩)
    hMass hlo hInt.le ht ht₁
  rw [hMix] at bound
  simp only [perspective] at hL hU ⊢
  simp only [mul_assoc] at bound
  have left := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht₁)
  have right := mul_le_mul_of_nonneg_left hU ht
  nlinarith only [bound, left, right]


theorem perspective_linear_lower {p m₀ f₀ m f a b e : ℝ}
    (hp : 2 < p) (hm₀ : 0 < m₀) (hm : 0 < m) (hf : |f| ≤ m)
    (hA : a+e ≤ (1-p)*|f₀/m₀|^p) (hB : |b-p*signedPower (p-1) (f₀/m₀)| ≤ e) :
    a*m+b*f ≤ perspective p m f := by
  have he : 0 ≤ e := (abs_nonneg _).trans hB
  have move : (b-p*signedPower (p-1) (f₀/m₀))*f≤e*m := by
    calc
      _ ≤ |(b-p*signedPower (p-1) (f₀/m₀))*f| := le_abs_self _
      _ = |b-p*signedPower (p-1) (f₀/m₀)| * |f| := abs_mul _ _
      _ ≤ _ := mul_le_mul hB hf (abs_nonneg _) he
  refine le_trans ?_ (perspective_tangent (f₀ := f₀) hp hm₀ hm)
  nlinarith only [move, mul_le_mul_of_nonneg_right hA hm.le]

theorem perspective_linear_upper {p m f lo hi a b : ℝ}
    (hp : 1 ≤ p) (hm : 0 < m) (hlo : lo ≤ f/m) (hhi : f/m ≤ hi)
    (hL : |lo|^p ≤ a+b*lo) (hU : |hi|^p ≤ a+b*hi) :
    perspective p m f ≤ a*m+b*f := by
  have limit : |f/m|^p ≤ a+b*(f/m) := by
    rcases (hlo.trans hhi).eq_or_lt with h | h
    · have hf : lo=f/m := hlo.antisymm (h ▸ hhi)
      rwa [← hf]
    let t := (f/m-lo)/(hi-lo)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h.le)
    have ht₁ : t ≤ 1 := (div_le_one (sub_pos.mpr h)).2 (by linarith)
    have total : (1-t)*lo+t*hi=f/m := by
      dsimp [t]
      field_simp [ne_of_gt (sub_pos.mpr h), hm.ne']
      ring
    have chord := (convex_abs_power hp).2 (mem_univ lo) (mem_univ hi)
      (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
    simp only [smul_eq_mul, total] at chord
    nlinarith only [chord, congrArg (fun u ↦ b*u) total, mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr ht₁),
      mul_le_mul_of_nonneg_left hU ht]
  have scaled := mul_le_mul_of_nonneg_left limit hm.le
  have normal : m*(a+b*(f/m))=a*m+b*f := by
    field_simp [hm.ne']
  rw [normal] at scaled
  exact scaled


abbrev Corner := Fin 2 × Fin 2 × Fin 2 × Fin 2

def cornerCoordinate {R : Type*} (lo hi : Fin 4 → R) (c : Corner) : Fin 4 → R :=
  ![if c.1=0 then lo 0 else hi 0, if c.2.1=0 then lo 1 else hi 1,
    if c.2.2.1=0 then lo 2 else hi 2, if c.2.2.2=0 then lo 3 else hi 3]

def mixedCoordinate {R : Type*} [Ring R] (lo hi t : Fin 4 → R) : Fin 4 → R :=
  fun i ↦ (1-t i)*lo i+t i*hi i

noncomputable def cornerWeight (t : Fin 4 → ℝ) (c : Corner) : ℝ :=
  (if c.1=0 then 1-t 0 else t 0)*(if c.2.1=0 then 1-t 1 else t 1)*
    (if c.2.2.1=0 then 1-t 2 else t 2)*(if c.2.2.2=0 then 1-t 3 else t 3)

theorem cornerWeight_nonnegative {t : Fin 4 → ℝ} (ht : ∀ i, t i ∈ Icc 0 1) (c : Corner) :
    0 ≤ cornerWeight t c := by
  unfold cornerWeight
  repeat' apply mul_nonneg
  all_goals split <;> first | exact sub_nonneg.mpr (ht _).2 | exact (ht _).1

theorem cornerWeight_total (t : Fin 4 → ℝ) : ∑ c, cornerWeight t c = 1 := by
  simp [cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

def lightMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]

def ray {R : Type*} [Ring R] (u : Fin 4 → R) : Fin 3 → R := ![u 2, u 2+(1-u 2)*u 3, 1]

def lightValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) (i : Fin 3) : R :=
  lightMass e u i * ray u i

theorem lightMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    lightMass e (mixedCoordinate lo hi t) i =
      ∑ c, cornerWeight t c * lightMass e (cornerCoordinate lo hi c) i := by
  fin_cases i <;>
    simp [lightMass,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring

theorem lightValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    lightValue e (mixedCoordinate lo hi t) i =
      ∑ c, cornerWeight t c * lightValue e (cornerCoordinate lo hi c) i := by
  fin_cases i <;>
    simp [lightValue,lightMass,ray,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    ring


def positiveProfile {R : Type*} (m : Fin 3 → R) (mean : R) : Fin 4 → R :=
  ![m 0,m 1,m 2,mean]

def pairedProfile {R : Type*} [Add R] (m : Fin 3 → R) : Fin 3 → R :=
  ![m 0+m 1,m 0+m 2,m 1+m 2]

theorem positiveProfile_mix {β : Type*} [Fintype β] {l : β → ℝ} {m : Fin 3 → ℝ}
    {M : β → Fin 3 → ℝ} {s : ℝ} {S : β → ℝ}
    (hm : ∀ i, m i=∑ k, l k*M k i) (hs : s=∑ k, l k*S k) (i : Fin 4) :
    positiveProfile m s i = ∑ k, l k*positiveProfile (M k) (S k) i := by
  fin_cases i <;> simp [positiveProfile,hm,hs]

theorem pairedProfile_mix {β : Type*} [Fintype β] {l : β → ℝ} {m : Fin 3 → ℝ}
    {M : β → Fin 3 → ℝ} (hm : ∀ i, m i=∑ k, l k*M k i) (i : Fin 3) :
    pairedProfile m i = ∑ k, l k*pairedProfile (M k) i := by
  fin_cases i <;> simp [pairedProfile,hm,mul_add,Finset.sum_add_distrib]

private theorem linear_average {β : Type*} [Fintype β] {l M F : β → ℝ} {m f a b : ℝ}
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k) :
    ∑ k, l k*(a*M k+b*F k) = a*m+b*f := by
  rw [hm,hf]
  simp only [mul_add,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem linear_gap_of_vertices {β I J : Type*} [Fintype β] [Fintype I] [Fintype J]
    {p gap : ℝ} {l : β → ℝ} {c a b m f : I → ℝ} {d e n g : J → ℝ}
    {M F : β → I → ℝ} {N G : β → J → ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k = 1) (hc : ∀ i, 0 ≤ c i)
    (hm : ∀ i, m i = ∑ k, l k*M k i) (hf : ∀ i, f i = ∑ k, l k*F k i)
    (hn : ∀ j, n j = ∑ k, l k*N k j) (hg : ∀ j, g j = ∑ k, l k*G k j)
    (lower : ∀ i, a i*m i+b i*f i ≤ perspective p (m i) (f i))
    (upper : ∀ j, perspective p (n j) (g j) ≤ d j*n j+e j*g j)
    (corners : ∀ k, gap ≤ (∑ i, c i*(a i*M k i+b i*F k i)) - (∑ j, (d j*N k j+e j*G k j))) :
    gap ≤ ∑ i, c i*perspective p (m i) (f i) - ∑ j, perspective p (n j) (g j) := by
  let A (k : β) (i : I) := c i*(a i*M k i+b i*F k i)
  let B (k : β) (j : J) := d j*N k j+e j*G k j
  have hA i : ∑ k, l k*A k i = c i*(a i*m i+b i*f i) := by
    simp only [A,← linear_average (hm i) (hf i),Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  have hB j : ∑ k, l k*B k j = d j*n j+e j*g j := linear_average (hn j) (hg j)
  calc
    gap = ∑ k, l k*gap := by simp [← Finset.sum_mul,hl₁]
    _ ≤ ∑ k, l k*((∑ i, A k i)-(∑ j, B k j)) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (corners k) (hl k)
    _ = (∑ i, c i*(a i*m i+b i*f i))-(∑ j, (d j*n j+e j*g j)) := by
      rw [show (∑ k, l k*((∑ i, A k i)-(∑ j, B k j))) =
        (∑ k, l k*(∑ i, A k i))-(∑ k, l k*(∑ j, B k j)) by
          simp only [mul_sub,Finset.sum_sub_distrib], weighted_sum_swap l A, weighted_sum_swap l B]
      simp only [hA,hB]
    _ ≤ _ := sub_le_sub
      (Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (lower i) (hc i)))
      (Finset.sum_le_sum fun j _ ↦ upper j)


theorem lightMass_total (e : ℝ) (u : Fin 4 → ℝ) : ∑ i, lightMass e u i=1 := by
  simp [lightMass,Fin.sum_univ_three]
  ring

def cubePositiveMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightMass e u) 1

def cubePositiveValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightValue e u) (∑ i, lightValue e u i)

def cubePairMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightMass e u)

def cubePairValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightValue e u)

def relativeCoeff {R : Type*} [Ring R] (c : R) : Fin 4 → R := ![1-c,1-c,1-c,1+c]

theorem cubePositiveMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 4) :
    cubePositiveMass e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePositiveMass e (cornerCoordinate lo hi k) i := by
  exact positiveProfile_mix (lightMass_mix e lo hi t) (by simp [cornerWeight_total]) i

theorem cubePositiveValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 4) :
    cubePositiveValue e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePositiveValue e (cornerCoordinate lo hi k) i := by
  apply positiveProfile_mix (lightValue_mix e lo hi t) _ i
  exact (Finset.sum_congr rfl (fun j _ ↦ lightValue_mix e lo hi t j)).trans
    (weighted_sum_swap (cornerWeight t) (fun k j ↦ lightValue e (cornerCoordinate lo hi k) j)).symm

theorem cubePairMass_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    cubePairMass e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePairMass e (cornerCoordinate lo hi k) i :=
  pairedProfile_mix (lightMass_mix e lo hi t) i

theorem cubePairValue_mix (e : ℝ) (lo hi t : Fin 4 → ℝ) (i : Fin 3) :
    cubePairValue e (mixedCoordinate lo hi t) i =
      ∑ k, cornerWeight t k*cubePairValue e (cornerCoordinate lo hi k) i :=
  pairedProfile_mix (lightValue_mix e lo hi t) i

private theorem average_ratio {β : Type*} [Fintype β] {l M F : β → ℝ} {m f lo hi : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k=1)
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k)
    (corners : ∀ k, 0 < M k ∧ lo*M k≤F k ∧ F k≤hi*M k) :
    0 < m ∧ lo*m≤f ∧ f≤hi*m := by
  have some : ∃ k, 0 < l k := by
    by_contra h
    push Not at h
    have zero := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) ↦ (h k).antisymm (hl k))
    simp [hl₁] at zero
  obtain ⟨k,hk⟩ := some
  constructor
  · rw [hm]
    exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hl i) (corners i).1.le)
      ⟨k,Finset.mem_univ _,mul_pos hk (corners k).1⟩
  rw [hm,hf]
  simp only [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (corners i).2.1 (hl i)
  · apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm hi]
    exact mul_le_mul_of_nonneg_left (corners i).2.2 (hl i)

theorem relative_coeff_total (e c : ℝ) (u : Fin 4 → ℝ) :
    ∑ i, relativeCoeff c i*cubePositiveMass e u i=2 := by
  have mass := lightMass_total e u
  rw [Fin.sum_univ_three] at mass
  simp [relativeCoeff,cubePositiveMass,positiveProfile,Fin.sum_univ_four]
  nlinarith only [mass,congrArg (fun y ↦ c*y) mass]


def NormalizedCube (e : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  (∀ k i, 0 < cubePositiveMass e (cornerCoordinate lo hi k) i ∧
    |cubePositiveValue e (cornerCoordinate lo hi k) i| ≤ cubePositiveMass e (cornerCoordinate lo hi k) i) ∧
  (∀ k j, 0 < cubePairMass e (cornerCoordinate lo hi k) j ∧
    |cubePairValue e (cornerCoordinate lo hi k) j| ≤ cubePairMass e (cornerCoordinate lo hi k) j)

private theorem normalized_average {β : Type*} [Fintype β] {l M F : β → ℝ} {m f : ℝ}
    (hl : ∀ k, 0 ≤ l k) (hl₁ : ∑ k, l k=1)
    (hm : m=∑ k, l k*M k) (hf : f=∑ k, l k*F k)
    (corners : ∀ k, 0 < M k ∧ |F k|≤M k) : 0 < m ∧ |f|≤m := by
  have h := average_ratio (lo := -1) (hi := 1) hl hl₁ hm hf fun k ↦ by
    simpa only [neg_one_mul,one_mul] using And.intro (corners k).1 (abs_le.mp (corners k).2)
  exact ⟨h.1,abs_le.mpr (by simpa only [neg_one_mul,one_mul] using h.2)⟩

private theorem normalized_cube_positive {e : ℝ} {lo hi t : Fin 4 → ℝ}
    (ht : ∀ i, t i ∈ Icc 0 1) (h : NormalizedCube e lo hi) (i : Fin 4) :
    0 < cubePositiveMass e (mixedCoordinate lo hi t) i ∧
      |cubePositiveValue e (mixedCoordinate lo hi t) i| ≤ cubePositiveMass e (mixedCoordinate lo hi t) i :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (cubePositiveMass_mix e lo hi t i) (cubePositiveValue_mix e lo hi t i) (fun k ↦ h.1 k i)

private theorem normalized_cube_pair {e : ℝ} {lo hi t : Fin 4 → ℝ}
    (ht : ∀ i, t i ∈ Icc 0 1) (h : NormalizedCube e lo hi) (j : Fin 3) :
    0 < cubePairMass e (mixedCoordinate lo hi t) j ∧
      |cubePairValue e (mixedCoordinate lo hi t) j| ≤ cubePairMass e (mixedCoordinate lo hi t) j :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (cubePairMass_mix e lo hi t j) (cubePairValue_mix e lo hi t j) (fun k ↦ h.2 k j)

noncomputable def cubeGap (p e c : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (∑ i, relativeCoeff c i*perspective p (cubePositiveMass e u i) (cubePositiveValue e u i)) -
    ∑ j, perspective p (cubePairMass e u j) (cubePairValue e u j)

def cubeAnchor {R : Type*} [Field R] (e : R) (lo hi : Fin 4 → R) (i : Fin 4) : R :=
  cubePositiveValue e (mixedCoordinate lo hi (fun _ ↦ 1/2)) i /
    cubePositiveMass e (mixedCoordinate lo hi (fun _ ↦ 1/2)) i

structure EndpointSupport (e c p gap : ℝ) (lo hi : Fin 4 → ℝ) where
  offset : Fin 4 → ℝ
  slope : Fin 4 → ℝ
  radius : Fin 4 → ℝ
  pairOffset : Fin 3 → ℝ
  pairSlope : Fin 3 → ℝ
  pairLower : Fin 3 → ℝ
  pairUpper : Fin 3 → ℝ
  offset_le : ∀ i, offset i+radius i ≤ (1-p)*|cubeAnchor e lo hi i|^p
  slope_le : ∀ i, |slope i-p*signedPower (p-1) (cubeAnchor e lo hi i)|≤radius i
  pair_lower : ∀ j, |pairLower j|^p ≤ pairOffset j+pairSlope j*pairLower j
  pair_upper : ∀ j, |pairUpper j|^p ≤ pairOffset j+pairSlope j*pairUpper j
  pair_range : ∀ k j,
    pairLower j*cubePairMass e (cornerCoordinate lo hi k) j ≤ cubePairValue e (cornerCoordinate lo hi k) j ∧
    cubePairValue e (cornerCoordinate lo hi k) j ≤ pairUpper j*cubePairMass e (cornerCoordinate lo hi k) j
  vertex_gap : ∀ k,
    gap ≤ (∑ i, relativeCoeff c i*(offset i*cubePositiveMass e (cornerCoordinate lo hi k) i+
      slope i*cubePositiveValue e (cornerCoordinate lo hi k) i)) -
      ∑ j, (pairOffset j*cubePairMass e (cornerCoordinate lo hi k) j+
        pairSlope j*cubePairValue e (cornerCoordinate lo hi k) j)

private theorem nonnegative_relativeCoeff {c : ℝ} (hc : c ∈ Icc 0 1) (i : Fin 4) :
    0 ≤ relativeCoeff c i := by
  fin_cases i <;> simp [relativeCoeff] <;> linarith [hc.1,hc.2]

theorem supported_cube_endpoint {p e c g : ℝ} {lo hi t : Fin 4 → ℝ}
    (hp : 2 < p) (hc : c ∈ Icc 0 1) (ht : ∀ i, t i ∈ Icc 0 1)
    (hn : NormalizedCube e lo hi) (h : EndpointSupport e c p g lo hi) :
    g ≤ cubeGap p e c (mixedCoordinate lo hi t) := by
  have blend := cornerWeight_nonnegative ht
  have norm := normalized_cube_positive ht hn
  have normCenter := normalized_cube_positive (t := fun _ ↦ 1/2) (fun _ ↦ by norm_num) hn
  have lower i := perspective_linear_lower hp (normCenter i).1 (norm i).1 (norm i).2
    (h.offset_le i) (h.slope_le i)
  have upper j := by
    have bound := average_ratio blend (cornerWeight_total t)
      (cubePairMass_mix e lo hi t j) (cubePairValue_mix e lo hi t j)
      (fun k ↦ ⟨(hn.2 k j).1,(h.pair_range k j).1,(h.pair_range k j).2⟩)
    exact perspective_linear_upper (by linarith : 1≤p) bound.1
      ((le_div_iff₀ bound.1).mpr bound.2.1) ((div_le_iff₀ bound.1).mpr bound.2.2)
      (h.pair_lower j) (h.pair_upper j)
  exact linear_gap_of_vertices blend (cornerWeight_total t) (nonnegative_relativeCoeff hc)
    (cubePositiveMass_mix e lo hi t) (cubePositiveValue_mix e lo hi t)
    (cubePairMass_mix e lo hi t) (cubePairValue_mix e lo hi t) lower upper h.vertex_gap

theorem supported_cube {p e c q₀ q₁ : ℝ} {lo hi t : Fin 4 → ℝ}
    (hq₀ : (27/10:ℝ)≤q₀) (hq₁ : q₀<q₁) (hp : p ∈ Icc q₀ q₁)
    (hc : c ∈ Icc 0 1) (ht : ∀ i, t i ∈ Icc 0 1) (hn : NormalizedCube e lo hi)
    (h₀ : EndpointSupport e c q₀ ((q₁-q₀)^2/50) lo hi)
    (h₁ : EndpointSupport e c q₁ ((q₁-q₀)^2/50) lo hi) :
    0 ≤ cubeGap p e c (mixedCoordinate lo hi t) := by
  have norm := normalized_cube_positive ht hn
  have normPair := normalized_cube_pair ht hn
  refine perspective_gap_of_exponents hq₀ hq₁ hp
    (fun i ↦ mul_nonneg (nonnegative_relativeCoeff hc i) (norm i).1.le) (fun j ↦ (normPair j).1.le)
    (fun i ↦ by rw [abs_div,abs_of_pos (norm i).1]; exact (div_le_one (norm i).1).2 (norm i).2)
    (fun j ↦ by rw [abs_div,abs_of_pos (normPair j).1]; exact (div_le_one (normPair j).1).2 (normPair j).2)
    (relative_coeff_total ..).le ?_ ?_
  · exact supported_cube_endpoint (by linarith) hc ht hn h₀
  · exact supported_cube_endpoint (by linarith) hc ht hn h₁


def CoveredBox (e c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ p ∈ Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
    (∀ i, u i ∈ Icc (lo i) (hi i)) → 0≤cubeGap p e c u

theorem coveredBox_of_support {e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hc : c ∈ Icc 0 1) (hInt : ∀ i, lo i<hi i) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c (27/10) (1/20000) lo hi)
    (hU : EndpointSupport e c (11/4) (1/20000) lo hi) : CoveredBox e c lo hi := by
  intro p hp u hu
  let t i := (u i-lo i)/(hi i-lo i)
  have ht : ∀ i, t i ∈ Icc 0 1 := fun i ↦ ⟨
    div_nonneg (sub_nonneg.mpr (hu i).1) (sub_nonneg.mpr (hInt i).le),
    (div_le_one (sub_pos.mpr (hInt i))).2 (sub_le_sub_right (hu i).2 _)⟩
  have same : mixedCoordinate lo hi t=u := by
    funext i
    dsimp [mixedCoordinate,t]
    field_simp [ne_of_gt (sub_pos.mpr (hInt i))]
    ring
  have gate := supported_cube (le_refl (27/10:ℝ)) (by norm_num : (27/10:ℝ)<11/4) hp hc ht h
    (by norm_num; exact hL) (by norm_num; exact hU)
  rwa [same] at gate

theorem coveredBox_split {e c midpoint : ℝ} {lo hi : Fin 4 → ℝ} (axis : Fin 4)
    (hL : CoveredBox e c lo (Function.update hi axis midpoint))
    (hU : CoveredBox e c (Function.update lo axis midpoint) hi) : CoveredBox e c lo hi := by
  intro p hp u hu
  rcases le_total (u axis) midpoint with lower | upper
  · apply hL p hp u
    intro i
    by_cases h : i=axis
    · subst i; exact ⟨(hu axis).1,by simpa using lower⟩
    · simpa [Function.update_of_ne h] using hu i
  · apply hU p hp u
    intro i
    by_cases h : i=axis
    · subst i; exact ⟨by simpa using upper,(hu axis).2⟩
    · simpa [Function.update_of_ne h] using hu i


end HlawkaDualHalfFar
end

section
open HlawkaDualHalfFar
open scoped BigOperators

namespace HlawkaDualHalfFarRational

def realVector {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i ↦ (v i : ℝ)

@[simp] theorem cast_corner (lo hi : Fin 4 → ℚ) (k : Corner) :
    realVector (cornerCoordinate lo hi k)=cornerCoordinate (realVector lo) (realVector hi) k := by
  funext i
  rcases k with ⟨a,b,c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases i <;> rfl

@[simp] theorem cast_pos_mass (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((cubePositiveMass e u i : ℚ) : ℝ)=cubePositiveMass (e:ℝ) (realVector u) i := by
  fin_cases i <;> simp [cubePositiveMass,positiveProfile,lightMass,realVector]

@[simp] theorem cast_pos_value (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((cubePositiveValue e u i : ℚ) : ℝ)=cubePositiveValue (e:ℝ) (realVector u) i := by
  fin_cases i <;> simp [cubePositiveValue,positiveProfile,lightValue,lightMass,ray,realVector,Fin.sum_univ_three]

@[simp] theorem cast_pair_mass (e : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((cubePairMass e u j : ℚ) : ℝ)=cubePairMass (e:ℝ) (realVector u) j := by
  fin_cases j <;> simp [cubePairMass,pairedProfile,lightMass,realVector]

@[simp] theorem cast_pair_value (e : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((cubePairValue e u j : ℚ) : ℝ)=cubePairValue (e:ℝ) (realVector u) j := by
  fin_cases j <;> simp [cubePairValue,pairedProfile,lightValue,lightMass,ray,realVector]

@[simp] theorem cast_relative_coeff (c : ℚ) (i : Fin 4) :
    ((relativeCoeff c i : ℚ) : ℝ)=relativeCoeff (c:ℝ) i := by
  fin_cases i <;> simp [relativeCoeff]

@[simp] theorem cast_anchor (e : ℚ) (lo hi : Fin 4 → ℚ) (i : Fin 4) :
    ((cubeAnchor e lo hi i : ℚ) : ℝ)=cubeAnchor (e:ℝ) (realVector lo) (realVector hi) i := by
  unfold cubeAnchor
  simp only [Rat.cast_div,cast_pos_mass,cast_pos_value]
  have eq : realVector (mixedCoordinate lo hi (fun _ ↦ 1/2)) =
      mixedCoordinate (realVector lo) (realVector hi) (fun _ ↦ 1/2) := by
    funext k
    simp [realVector,mixedCoordinate]
  rw [eq]

def RationalCube (e : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  (∀ k i, 0<cubePositiveMass e (cornerCoordinate lo hi k) i ∧
    |cubePositiveValue e (cornerCoordinate lo hi k) i|≤cubePositiveMass e (cornerCoordinate lo hi k) i) ∧
  (∀ k j, 0<cubePairMass e (cornerCoordinate lo hi k) j ∧
    |cubePairValue e (cornerCoordinate lo hi k) j|≤cubePairMass e (cornerCoordinate lo hi k) j)

theorem normalized_of_rational {e : ℚ} {lo hi : Fin 4 → ℚ}
    (h : RationalCube e lo hi) : NormalizedCube (e:ℝ) (realVector lo) (realVector hi) := by
  constructor
  · intro k i
    have a : (0:ℝ)<((cubePositiveMass e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).1
    have b : |((cubePositiveValue e (cornerCoordinate lo hi k) i:ℚ):ℝ)|≤
        ((cubePositiveMass e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).2
    simpa only [cast_pos_mass,cast_pos_value,cast_corner] using And.intro a b
  · intro k j
    have a : (0:ℝ)<((cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).1
    have b : |((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ)|≤
        ((cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).2
    simpa only [cast_pair_mass,cast_pair_value,cast_corner] using And.intro a b

def RationalPairRange (e : ℚ) (lo hi : Fin 4 → ℚ) (pl pu : Fin 3 → ℚ) : Prop :=
  ∀ k j, pl j*cubePairMass e (cornerCoordinate lo hi k) j≤cubePairValue e (cornerCoordinate lo hi k) j ∧
    cubePairValue e (cornerCoordinate lo hi k) j≤pu j*cubePairMass e (cornerCoordinate lo hi k) j

theorem pair_range_of_rational {e : ℚ} {lo hi : Fin 4 → ℚ} {pl pu : Fin 3 → ℚ}
    (h : RationalPairRange e lo hi pl pu) (k : Corner) (j : Fin 3) :
    realVector pl j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j ∧
    cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      realVector pu j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j := by
  have a : ((pl j*cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).1
  have b : ((cubePairValue e (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((pu j*cubePairMass e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).2
  simpa only [Rat.cast_mul,cast_pair_mass,cast_pair_value,cast_corner,realVector] using And.intro a b

def RationalVertexGap (e c g : ℚ) (lo hi a b : Fin 4 → ℚ) (d f : Fin 3 → ℚ) : Prop :=
  ∀ k, g ≤ (∑ i, relativeCoeff c i*(a i*cubePositiveMass e (cornerCoordinate lo hi k) i+
    b i*cubePositiveValue e (cornerCoordinate lo hi k) i))-
    ∑ j, (d j*cubePairMass e (cornerCoordinate lo hi k) j+f j*cubePairValue e (cornerCoordinate lo hi k) j)

theorem vertex_gap_of_rational {e c g : ℚ} {lo hi a b : Fin 4 → ℚ} {d f : Fin 3 → ℚ}
    (h : RationalVertexGap e c g lo hi a b d f) (k : Corner) :
    (g:ℝ) ≤ (∑ i, relativeCoeff (c:ℝ) i*(realVector a i*
        cubePositiveMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i+
      realVector b i*cubePositiveValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i))-
    ∑ j, (realVector d j*cubePairMass (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j+
      realVector f j*cubePairValue (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j) := by
  have bound : (g:ℝ) ≤ ((∑ i, relativeCoeff c i*(a i*cubePositiveMass e (cornerCoordinate lo hi k) i+
      b i*cubePositiveValue e (cornerCoordinate lo hi k) i))-
      ∑ j, (d j*cubePairMass e (cornerCoordinate lo hi k) j+f j*cubePairValue e (cornerCoordinate lo hi k) j) : ℚ) := by
    exact_mod_cast h k
  simpa only [Rat.cast_sub,Rat.cast_sum,Rat.cast_add,Rat.cast_mul,cast_relative_coeff,
    cast_pos_mass,cast_pos_value,cast_pair_mass,cast_pair_value,cast_corner,realVector] using bound


structure PowerBounds where
  lower : ℚ
  upper : ℚ

def PowerBounds.valid (b : PowerBounds) (x : ℚ) (n d : ℕ) : Prop :=
  0≤x ∧ 0≤b.lower ∧ 0≤b.upper ∧ b.lower^d≤x^n ∧ x^n≤b.upper^d

theorem PowerBounds.sound {b : PowerBounds} {x : ℚ} {n d : ℕ} (hd : 0<d)
    (h : b.valid x n d) : (b.lower:ℝ)≤(x:ℝ)^((n:ℝ)/d) ∧ (x:ℝ)^((n:ℝ)/d)≤(b.upper:ℝ) := by
  exact power_enclosure (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2.1)
    hd (by exact_mod_cast h.2.2.2.1) (by exact_mod_cast h.2.2.2.2)

private theorem absolute_affine_bound {a b l u x r : ℝ} (h : l≤x ∧ x≤u)
    (hl : |b-a*l|≤r) (hu : |b-a*u|≤r) : |b-a*x|≤r := by
  rw [abs_le] at hl hu ⊢
  rcases le_total 0 a with ha | ha
  · have hL := mul_le_mul_of_nonneg_left h.1 ha
    have hU := mul_le_mul_of_nonneg_left h.2 ha
    exact ⟨by linarith [hu.1],by linarith [hl.2]⟩
  · have hL := mul_le_mul_of_nonpos_left h.1 ha
    have hU := mul_le_mul_of_nonpos_left h.2 ha
    exact ⟨by linarith [hl.1],by linarith [hu.2]⟩

def signedSlope (q x : ℚ) : ℚ := if 0≤x then q else -q

private theorem signedSlope_cast {q x : ℚ} {p : ℝ} (hp : (q:ℝ)=p) :
    p*HlawkaTwoPlusTwo.signedPower (p-1) (x:ℝ) = (signedSlope q x:ℝ)*|(x:ℝ)|^(p-1) := by
  by_cases hx : 0≤x
  · have hx' : 0≤(x:ℝ) := by exact_mod_cast hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx',abs_of_nonneg hx',hp]
  · have hx' : (x:ℝ)<0 := by exact_mod_cast lt_of_not_ge hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx'.not_ge,abs_of_neg hx',hp]

structure EndpointData where
  offset : Fin 4 → ℚ
  slope : Fin 4 → ℚ
  radius : Fin 4 → ℚ
  pairOffset : Fin 3 → ℚ
  pairSlope : Fin 3 → ℚ
  pairLower : Fin 3 → ℚ
  pairUpper : Fin 3 → ℚ
  anchorPowers : Fin 4 → PowerBounds
  anchorSlopes : Fin 4 → PowerBounds
  lowerPowers : Fin 3 → PowerBounds
  upperPowers : Fin 3 → PowerBounds

def EndpointData.valid (d : EndpointData) (n den : ℕ) (e c g : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  let q : ℚ := (n:ℚ)/den
  (∀ i,
    let x := cubeAnchor e lo hi i
    let a := signedSlope q x
    (d.anchorPowers i).valid |x| n den ∧ (d.anchorSlopes i).valid |x| (n-den) den ∧
    d.offset i+d.radius i≤(1-q)*(d.anchorPowers i).upper ∧
    |d.slope i-a*(d.anchorSlopes i).lower|≤d.radius i ∧
    |d.slope i-a*(d.anchorSlopes i).upper|≤d.radius i) ∧
  (∀ j,
    (d.lowerPowers j).valid |d.pairLower j| n den ∧ (d.upperPowers j).valid |d.pairUpper j| n den ∧
    (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j ∧
    (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j) ∧
  RationalPairRange e lo hi d.pairLower d.pairUpper ∧
  RationalVertexGap e c g lo hi d.offset d.slope d.pairOffset d.pairSlope

noncomputable def EndpointData.sound {d : EndpointData} {n den : ℕ} {e c g : ℚ} {lo hi : Fin 4 → ℚ}
    (hden : 0<den) (hn : den≤n) (h : d.valid n den e c g lo hi) :
    EndpointSupport (e:ℝ) (c:ℝ) ((n:ℝ)/den) (g:ℝ) (realVector lo) (realVector hi) := by
  let q : ℚ := (n:ℚ)/den
  let p : ℝ := (n:ℝ)/den
  have hden' : (0:ℝ)<den := by exact_mod_cast hden
  have hp : 1≤p := (le_div_iff₀ hden').2 (by simpa only [one_mul] using (show (den:ℝ)≤n by exact_mod_cast hn))
  have hq : (q:ℝ)=p := by simp [q,p]
  have exponent : ((↑(n-den) : ℝ)/den)=p-1 := by
    rw [Nat.cast_sub hn]
    dsimp [p]
    field_simp [hden'.ne']
  refine {
    offset := realVector d.offset, slope := realVector d.slope, radius := realVector d.radius,
    pairOffset := realVector d.pairOffset, pairSlope := realVector d.pairSlope,
    pairLower := realVector d.pairLower, pairUpper := realVector d.pairUpper,
    offset_le := ?_, slope_le := ?_, pair_lower := ?_, pair_upper := ?_,
    pair_range := pair_range_of_rational h.2.2.1,
    vertex_gap := vertex_gap_of_rational h.2.2.2 }
  · intro i
    have fits := h.1 i
    have power := (PowerBounds.sound hden fits.1).2
    simp only [Rat.cast_abs,cast_anchor] at power
    have offset : ((d.offset i+d.radius i:ℚ):ℝ)≤(((1-q)*(d.anchorPowers i).upper:ℚ):ℝ) := by
      exact_mod_cast fits.2.2.1
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,hq] at offset
    exact offset.trans (mul_le_mul_of_nonpos_left power (sub_nonpos.mpr hp))
  · intro i
    have fits := h.1 i
    let a := signedSlope q (cubeAnchor e lo hi i)
    have power := PowerBounds.sound hden fits.2.1
    simp only [Rat.cast_abs,cast_anchor,exponent] at power
    have lower : |((d.slope i-a*(d.anchorSlopes i).lower:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.1
    have upper : |((d.slope i-a*(d.anchorSlopes i).upper:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.2
    simp only [Rat.cast_sub,Rat.cast_mul] at lower upper
    have form := signedSlope_cast (x := cubeAnchor e lo hi i) hq
    rw [cast_anchor] at form
    change |(d.slope i:ℝ)-p*HlawkaTwoPlusTwo.signedPower (p-1)
      (cubeAnchor (e:ℝ) (realVector lo) (realVector hi) i)|≤(d.radius i:ℝ)
    rw [form]
    exact absolute_affine_bound power lower upper
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j := fits.2.2.1
    exact power.trans (by change ((d.lowerPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairLower j:ℝ); exact_mod_cast cap)
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.2.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j := fits.2.2.2
    exact power.trans (by change ((d.upperPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairUpper j:ℝ); exact_mod_cast cap)


inductive CertificateTree where
  | cell (lower upper : EndpointData)
  | split (axis : Fin 4) (midpoint : ℚ) (lower upper : CertificateTree)

def CertificateTree.valid (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Prop
  | .cell eL eU => (∀ i, lo i<hi i) ∧ RationalCube e lo hi ∧
      eL.valid 27 10 e c (1/20000) lo hi ∧ eU.valid 11 4 e c (1/20000) lo hi
  | .split axis midpoint eL eU =>
      CertificateTree.valid e c lo (Function.update hi axis midpoint) eL ∧
      CertificateTree.valid e c (Function.update lo axis midpoint) hi eU

instance (e : ℚ) (lo hi : Fin 4 → ℚ) : Decidable (RationalCube e lo hi) := by
  unfold RationalCube
  infer_instance

instance (d : EndpointData) (n den : ℕ) (e c g : ℚ) (lo hi : Fin 4 → ℚ) :
    Decidable (d.valid n den e c g lo hi) := by
  unfold EndpointData.valid PowerBounds.valid RationalPairRange RationalVertexGap
  infer_instance

private def decideTree (e c : ℚ) (lo hi : Fin 4 → ℚ) (tree : CertificateTree) :
    Decidable (tree.valid e c lo hi) :=
  match tree with
  | .cell lower upper => by
      change Decidable ((∀ i, lo i<hi i) ∧ RationalCube e lo hi ∧
        lower.valid 27 10 e c (1/20000) lo hi ∧ upper.valid 11 4 e c (1/20000) lo hi)
      infer_instance
  | .split axis midpoint lower upper => by
      change Decidable (lower.valid e c lo (Function.update hi axis midpoint) ∧
        upper.valid e c (Function.update lo axis midpoint) hi)
      letI := decideTree e c lo (Function.update hi axis midpoint) lower
      letI := decideTree e c (Function.update lo axis midpoint) hi upper
      infer_instance
termination_by structural tree

instance (e c : ℚ) (lo hi : Fin 4 → ℚ) (tree : CertificateTree) : Decidable (tree.valid e c lo hi) :=
  decideTree e c lo hi tree

@[simp] theorem realVector_update {n : ℕ} (m : Fin n → ℚ) (axis : Fin n) (v : ℚ) :
    realVector (Function.update m axis v)=Function.update (realVector m) axis (v:ℝ) := by
  funext i
  by_cases h : i=axis
  · subst i; simp [realVector]
  · simp [realVector,Function.update_of_ne h]

theorem CertificateTree.sound {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Set.Icc 0 1) (h : tree.valid e c lo hi) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    rcases h with ⟨positive,norm,checkLow,checkHigh⟩
    have low := EndpointData.sound (by decide : 0<10) (by decide : 10≤27) checkLow
    have high := EndpointData.sound (by decide : 0<4) (by decide : 4≤11) checkHigh
    have error : (((1/20000:ℚ):ℝ))=(1/20000:ℝ) := by norm_num
    rw [error] at low high
    exact coveredBox_of_support hc (fun i ↦ Rat.cast_lt.mpr (positive i))
      (normalized_of_rational norm) low high
  | split axis midpoint lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := h
    apply coveredBox_split axis (midpoint := (midpoint:ℝ))
    · simpa only [realVector_update] using ihL hL
    · simpa only [realVector_update] using ihU hU


theorem covered_rational_split {e c midpoint : ℚ} {lo hi : Fin 4 → ℚ} (axis : Fin 4)
    (hL : CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector (Function.update hi axis midpoint)))
    (hU : CoveredBox (e:ℝ) (c:ℝ) (realVector (Function.update lo axis midpoint)) (realVector hi)) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  apply coveredBox_split axis (midpoint := (midpoint:ℝ))
  · simpa only [realVector_update] using hL
  · simpa only [realVector_update] using hU


def CertificateTree.check (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Bool
  | .cell lower upper =>
      decide (∀ i, lo i<hi i) && decide (RationalCube e lo hi) &&
        decide (lower.valid 27 10 e c (1/20000) lo hi) && decide (upper.valid 11 4 e c (1/20000) lo hi)
  | .split axis midpoint lower upper =>
      CertificateTree.check e c lo (Function.update hi axis midpoint) lower &&
      CertificateTree.check e c (Function.update lo axis midpoint) hi upper

theorem CertificateTree.valid_of_check {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (h : tree.check e c lo hi=true) : tree.valid e c lo hi := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    simpa [CertificateTree.check,CertificateTree.valid,Bool.and_eq_true_iff,and_assoc] using h
  | split axis midpoint lower upper ihL ihU =>
    have both := Bool.and_eq_true_iff.mp h
    exact ⟨ihL both.1,ihU both.2⟩

theorem CertificateTree.sound_checked {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Set.Icc 0 1) (h : tree.check e c lo hi=true) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) :=
  CertificateTree.sound hc (CertificateTree.valid_of_check h)



end HlawkaDualHalfFarRational
end


section
open Set HlawkaDualHalfFar
open scoped BigOperators

namespace HlawkaDualHalfTiltedTensor

set_option autoImplicit false
set_option maxHeartbeats 3000000

def masses {R : Type*} [Ring R] (face : Fin 3) (η : R) (u : Fin 4→R) : Fin 3→R :=
  let a := η+(1-3*η)*u 1
  let b := η+(1-3*η)*(1-u 1)
  if face=0 then ![η,a,b] else if face=1 then ![a,η,b] else ![a,b,η]

def value {R : Type*} [Ring R] (face : Fin 3) (η : R) (u : Fin 4→R) (j : Fin 3) : R :=
  masses face η u j * ray u j

def meanValue {R : Type*} [Ring R] (face : Fin 3) (η : R) (u : Fin 4→R) : R :=
  ∑ j,value face η u j

def rowMass {R : Type*} [Ring R] (face : Fin 3) (η : R) (u : Fin 4→R) : Fin 4→R :=
  ![u 0,(1-u 0)*masses face η u 0,(1-u 0)*masses face η u 1,(1-u 0)*masses face η u 2]

def rowValue {R : Type*} [Field R] (face : Fin 3) (η : R) (u : Fin 4→R) : Fin 4→R :=
  ![(-1/4)*meanValue face η u,(1/4)*value face η u 0,(1/4)*value face η u 1,(1/4)*value face η u 2]

def pairMass {R : Type*} [Field R] (face : Fin 3) (η γ : R) (u : Fin 4→R) (j : Fin 3) : R :=
  let a := masses face η u j
  2*((1-a)/2+(1-2*u 0)*γ*(a-1/3))

def pairValue {R : Type*} [Field R] (face : Fin 3) (η : R) (u : Fin 4→R) (j : Fin 3) : R :=
  (1/2)*(meanValue face η u-value face η u j)

private def massBase (face : Fin 3) (η : ℝ) (j : Fin 3) : ℝ := masses face η ![0,0,0,0] j
private def massSlope (face : Fin 3) (η : ℝ) (j : Fin 3) : ℝ :=
  masses face η ![0,1,0,0] j-massBase face η j

private theorem mass_affine (face : Fin 3) (η : ℝ) (u : Fin 4→ℝ) (j : Fin 3) :
    masses face η u j=massBase face η j+massSlope face η j*u 1 := by
  fin_cases face <;> fin_cases j <;> simp [masses,massBase,massSlope] <;> ring

private def bilinear (a b c d : ℝ) (u : Fin 4→ℝ) : ℝ := a+b*u 0+c*u 1+d*u 0*u 1

private theorem bilinear_mix (a b c d : ℝ) (lo hi t : Fin 4→ℝ) :
    bilinear a b c d (mixedCoordinate lo hi t)=
      ∑ k,cornerWeight t k*bilinear a b c d (cornerCoordinate lo hi k) := by
  simp [bilinear,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

private theorem lightRowMass_mix (face : Fin 3) (η : ℝ) (lo hi t : Fin 4→ℝ) (j : Fin 3) :
    (1-mixedCoordinate lo hi t 0)*masses face η (mixedCoordinate lo hi t) j=
      ∑ k,cornerWeight t k*((1-cornerCoordinate lo hi k 0)*masses face η (cornerCoordinate lo hi k) j) := by
  let a := massBase face η j
  let b := massSlope face η j
  have shape (u : Fin 4→ℝ) : (1-u 0)*masses face η u j=bilinear a (-a) b (-b) u := by
    rw [mass_affine]
    dsimp only [a,b,bilinear]
    ring
  simp_rw [shape]
  exact bilinear_mix a (-a) b (-b) lo hi t

theorem rowMass_mix (face : Fin 3) (η : ℝ) (lo hi t : Fin 4→ℝ) (i : Fin 4) :
    rowMass face η (mixedCoordinate lo hi t) i=
      ∑ k, cornerWeight t k*rowMass face η (cornerCoordinate lo hi k) i := by
  fin_cases i
  · change mixedCoordinate lo hi t 0=∑ k,cornerWeight t k*cornerCoordinate lo hi k 0
    simpa only [bilinear,zero_mul,one_mul,zero_add,add_zero] using bilinear_mix 0 1 0 0 lo hi t
  · exact lightRowMass_mix face η lo hi t 0
  · exact lightRowMass_mix face η lo hi t 1
  · exact lightRowMass_mix face η lo hi t 2

private theorem value_mix (face : Fin 3) (η : ℝ) (lo hi t : Fin 4→ℝ) (j : Fin 3) :
    value face η (mixedCoordinate lo hi t) j=
      ∑ k,cornerWeight t k*value face η (cornerCoordinate lo hi k) j := by
  let a := massBase face η j
  let b := massSlope face η j
  have aux (a' b' : ℝ) (j' : Fin 3) :
      (a'+b'*mixedCoordinate lo hi t 1)*ray (mixedCoordinate lo hi t) j'=
        ∑ k,cornerWeight t k*((a'+b'*cornerCoordinate lo hi k 1)*ray (cornerCoordinate lo hi k) j') := by
    fin_cases j' <;> simp [ray,mixedCoordinate,cornerCoordinate,cornerWeight,Fintype.sum_prod_type,Fin.sum_univ_two] <;> ring
  simp_rw [value,mass_affine]
  exact aux a b j

private theorem meanValue_mix (face : Fin 3) (η : ℝ) (lo hi t : Fin 4→ℝ) :
    meanValue face η (mixedCoordinate lo hi t)=
      ∑ k,cornerWeight t k*meanValue face η (cornerCoordinate lo hi k) := by
  unfold meanValue
  simp_rw [value_mix,Finset.mul_sum]
  exact Finset.sum_comm

private theorem scale_mix {a : ℝ} {u : Corner→ℝ} {t : Fin 4→ℝ} (s : ℝ)
    (h : a=∑ k,cornerWeight t k*u k) : s*a=∑ k,cornerWeight t k*(s*u k) := by
  rw [h,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem rowValue_mix (face : Fin 3) (η : ℝ) (lo hi t : Fin 4→ℝ) (i : Fin 4) :
    rowValue face η (mixedCoordinate lo hi t) i=
      ∑ k, cornerWeight t k*rowValue face η (cornerCoordinate lo hi k) i := by
  fin_cases i
  · exact scale_mix (-1/4) (meanValue_mix face η lo hi t)
  · exact scale_mix (1/4) (value_mix face η lo hi t 0)
  · exact scale_mix (1/4) (value_mix face η lo hi t 1)
  · exact scale_mix (1/4) (value_mix face η lo hi t 2)

theorem pairMass_mix (face : Fin 3) (η γ : ℝ) (lo hi t : Fin 4→ℝ) (j : Fin 3) :
    pairMass face η γ (mixedCoordinate lo hi t) j=
      ∑ k, cornerWeight t k*pairMass face η γ (cornerCoordinate lo hi k) j := by
  let a := massBase face η j
  let b := massSlope face η j
  have shape (u : Fin 4→ℝ) : pairMass face η γ u j=
      bilinear (1-a+2*γ*(a-1/3)) (-4*γ*(a-1/3)) (-b+2*γ*b) (-4*γ*b) u := by
    simp only [pairMass,bilinear,a,b,mass_affine]
    ring
  simp_rw [shape]
  exact bilinear_mix _ _ _ _ lo hi t

theorem pairValue_mix (face : Fin 3) (η : ℝ) (lo hi t : Fin 4→ℝ) (j : Fin 3) :
    pairValue face η (mixedCoordinate lo hi t) j=
      ∑ k, cornerWeight t k*pairValue face η (cornerCoordinate lo hi k) j := by
  unfold pairValue
  apply scale_mix (1/2)
  rw [meanValue_mix,value_mix,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ ↦ by ring)

theorem rowMass_total (face : Fin 3) (η : ℝ) (u : Fin 4→ℝ) : ∑ i,2*rowMass face η u i=2 := by
  fin_cases face <;> simp [rowMass,masses,Fin.sum_univ_four] <;> ring

noncomputable def gap (p : ℝ) (face : Fin 3) (η γ : ℝ) (u : Fin 4→ℝ) : ℝ :=
  (∑ i,2*perspective p (rowMass face η u i) (rowValue face η u i))-
    ∑ j,perspective p (pairMass face η γ u j) (pairValue face η u j)

def TiltNormalized (face : Fin 3) (η γ : ℝ) (lo hi : Fin 4→ℝ) : Prop :=
  (∀ k i,0<rowMass face η (cornerCoordinate lo hi k) i ∧
     |rowValue face η (cornerCoordinate lo hi k) i|≤rowMass face η (cornerCoordinate lo hi k) i) ∧
  (∀ k j,0<pairMass face η γ (cornerCoordinate lo hi k) j ∧
     |pairValue face η (cornerCoordinate lo hi k) j|≤pairMass face η γ (cornerCoordinate lo hi k) j)

private theorem ratio_average {β : Type*} [Fintype β] {l M F : β→ℝ} {m f low high : ℝ}
    (hL : ∀ i,0≤l i) (hSum : ∑ i,l i=1)
    (hm : m=∑ i,l i*M i) (hf : f=∑ i,l i*F i)
    (corners : ∀ i,0<M i ∧ low*M i≤F i ∧ F i≤high*M i) :
    0<m ∧ low*m≤f ∧ f≤high*m := by
  have some : ∃ i,0<l i := by
    by_contra! h
    have zero := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) ↦ (h i).antisymm (hL i))
    simp [hSum] at zero
  obtain ⟨i,hi⟩ := some
  constructor
  · rw [hm]
    exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hL j) (corners j).1.le)
      ⟨i,Finset.mem_univ _,mul_pos hi (corners i).1⟩
  rw [hm,hf]
  simp only [Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (corners j).2.1 (hL j)
  · apply Finset.sum_le_sum
    intro j _
    rw [mul_left_comm high]
    exact mul_le_mul_of_nonneg_left (corners j).2.2 (hL j)

private theorem normalized_average {β : Type*} [Fintype β] {l M F : β→ℝ} {m f : ℝ}
    (hL : ∀ i,0≤l i) (sum : ∑ i,l i=1) (hm : m=∑ i,l i*M i) (hf : f=∑ i,l i*F i)
    (corners : ∀ i,0<M i ∧ |F i|≤M i) : 0<m ∧ |f|≤m := by
  have b := ratio_average (low := -1) (high := 1) hL sum hm hf (fun i ↦
    ⟨(corners i).1,by simpa only [neg_one_mul,one_mul] using (abs_le.mp (corners i).2)⟩)
  exact ⟨b.1,abs_le.mpr (by simpa only [neg_one_mul,one_mul] using b.2)⟩

private theorem normalized_row {face : Fin 3} {η γ : ℝ} {lo hi t : Fin 4→ℝ}
    (ht : ∀ i,t i∈Icc 0 1) (h : TiltNormalized face η γ lo hi) (i : Fin 4) :
    0<rowMass face η (mixedCoordinate lo hi t) i ∧
      |rowValue face η (mixedCoordinate lo hi t) i|≤rowMass face η (mixedCoordinate lo hi t) i :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (rowMass_mix face η lo hi t i) (rowValue_mix face η lo hi t i) (fun k ↦ h.1 k i)

private theorem normalized_pair {face : Fin 3} {η γ : ℝ} {lo hi t : Fin 4→ℝ}
    (ht : ∀ i,t i∈Icc 0 1) (h : TiltNormalized face η γ lo hi) (j : Fin 3) :
    0<pairMass face η γ (mixedCoordinate lo hi t) j ∧
      |pairValue face η (mixedCoordinate lo hi t) j|≤pairMass face η γ (mixedCoordinate lo hi t) j :=
  normalized_average (cornerWeight_nonnegative ht) (cornerWeight_total t)
    (pairMass_mix face η γ lo hi t j) (pairValue_mix face η lo hi t j) (fun k ↦ h.2 k j)

def anchor {R : Type*} [Field R] (face : Fin 3) (η : R) (lo hi : Fin 4→R) (i : Fin 4) : R :=
  rowValue face η (mixedCoordinate lo hi (fun _ ↦ 1/2)) i /
    rowMass face η (mixedCoordinate lo hi (fun _ ↦ 1/2)) i

structure TiltEndpoint (face : Fin 3) (η γ p bound : ℝ) (lo hi : Fin 4→ℝ) where
  offset : Fin 4→ℝ
  slope : Fin 4→ℝ
  radius : Fin 4→ℝ
  pairOffset : Fin 3→ℝ
  pairSlope : Fin 3→ℝ
  pairLower : Fin 3→ℝ
  pairUpper : Fin 3→ℝ
  offset_le : ∀ i,offset i+radius i≤(1-p)*|anchor face η lo hi i|^p
  slope_le : ∀ i,|slope i-p*HlawkaTwoPlusTwo.signedPower (p-1) (anchor face η lo hi i)|≤radius i
  pair_lower : ∀ j,|pairLower j|^p≤pairOffset j+pairSlope j*pairLower j
  pair_upper : ∀ j,|pairUpper j|^p≤pairOffset j+pairSlope j*pairUpper j
  pair_range : ∀ k j,
    pairLower j*pairMass face η γ (cornerCoordinate lo hi k) j≤pairValue face η (cornerCoordinate lo hi k) j ∧
    pairValue face η (cornerCoordinate lo hi k) j≤pairUpper j*pairMass face η γ (cornerCoordinate lo hi k) j
  vertex_gap : ∀ k,
    bound≤(∑ i,2*(offset i*rowMass face η (cornerCoordinate lo hi k) i+
      slope i*rowValue face η (cornerCoordinate lo hi k) i))-
      ∑ j,(pairOffset j*pairMass face η γ (cornerCoordinate lo hi k) j+
        pairSlope j*pairValue face η (cornerCoordinate lo hi k) j)

theorem tilt_endpoint {face : Fin 3} {η γ p bound : ℝ} {lo hi t : Fin 4→ℝ} (hp : 2<p)
    (ht : ∀ i,t i∈Icc 0 1) (norm : TiltNormalized face η γ lo hi)
    (h : TiltEndpoint face η γ p bound lo hi) : bound≤gap p face η γ (mixedCoordinate lo hi t) := by
  have blend := cornerWeight_nonnegative ht
  have hr := normalized_row ht norm
  have center := normalized_row (t := fun _ ↦ (1/2:ℝ)) (fun _ ↦ by norm_num) norm
  have low i := perspective_linear_lower hp (center i).1 (hr i).1 (hr i).2
    (h.offset_le i) (h.slope_le i)
  have high j := by
    have b := ratio_average blend (cornerWeight_total t) (pairMass_mix face η γ lo hi t j)
      (pairValue_mix face η lo hi t j) (fun k ↦ ⟨(norm.2 k j).1,(h.pair_range k j).1,(h.pair_range k j).2⟩)
    exact perspective_linear_upper (by linarith : 1≤p) b.1
      ((le_div_iff₀ b.1).2 b.2.1) ((div_le_iff₀ b.1).2 b.2.2) (h.pair_lower j) (h.pair_upper j)
  exact linear_gap_of_vertices blend (cornerWeight_total t) (fun _ ↦ by norm_num : ∀ _ : Fin 4,0≤(2:ℝ))
    (rowMass_mix face η lo hi t) (rowValue_mix face η lo hi t) (pairMass_mix face η γ lo hi t)
    (pairValue_mix face η lo hi t) low high h.vertex_gap

theorem tilt_box {face : Fin 3} {η γ p p₀ p₁ : ℝ} {lo hi t : Fin 4→ℝ}
    (hp₀ : (27/10:ℝ)≤p₀) (hp₁ : p₀<p₁) (hp : p∈Icc p₀ p₁)
    (ht : ∀ i,t i∈Icc 0 1) (hn : TiltNormalized face η γ lo hi)
    (h₀ : TiltEndpoint face η γ p₀ ((p₁-p₀)^2/50) lo hi)
    (h₁ : TiltEndpoint face η γ p₁ ((p₁-p₀)^2/50) lo hi) :
    0≤gap p face η γ (mixedCoordinate lo hi t) := by
  have hr := normalized_row ht hn
  have hq := normalized_pair ht hn
  refine perspective_gap_of_exponents hp₀ hp₁ hp
    (fun i ↦ mul_nonneg (by norm_num : (0:ℝ)≤2) (hr i).1.le) (fun j ↦ (hq j).1.le)
    (fun i ↦ by rw [abs_div,abs_of_pos (hr i).1]; exact (div_le_one (hr i).1).2 (hr i).2)
    (fun j ↦ by rw [abs_div,abs_of_pos (hq j).1]; exact (div_le_one (hq j).1).2 (hq j).2)
    (rowMass_total face η _).le ?_ ?_
  · exact tilt_endpoint (by linarith only [hp₀]) ht hn h₀
  · exact tilt_endpoint (by linarith only [hp₀,hp₁]) ht hn h₁


end HlawkaDualHalfTiltedTensor
end


section
open Set HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfTiltedTensor HlawkaTwoPlusTwo
open scoped BigOperators

namespace HlawkaDualHalfTiltedRational

set_option autoImplicit false

@[simp] theorem cast_row_mass (face : Fin 3) (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((rowMass face e u i : ℚ) : ℝ)=rowMass face (e:ℝ) (realVector u) i := by
  fin_cases face <;> fin_cases i <;> simp [rowMass,masses,realVector]

@[simp] theorem cast_row_value (face : Fin 3) (e : ℚ) (u : Fin 4 → ℚ) (i : Fin 4) :
    ((rowValue face e u i : ℚ) : ℝ)=rowValue face (e:ℝ) (realVector u) i := by
  fin_cases face <;> fin_cases i <;> simp [rowValue,meanValue,value,masses,ray,realVector,Fin.sum_univ_three]

@[simp] theorem cast_pair_mass (face : Fin 3) (e γ : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((pairMass face e γ u j : ℚ) : ℝ)=pairMass face (e:ℝ) (γ:ℝ) (realVector u) j := by
  fin_cases face <;> fin_cases j <;> simp [pairMass,masses,realVector]

@[simp] theorem cast_pair_value (face : Fin 3) (e : ℚ) (u : Fin 4 → ℚ) (j : Fin 3) :
    ((pairValue face e u j : ℚ) : ℝ)=pairValue face (e:ℝ) (realVector u) j := by
  fin_cases face <;> fin_cases j <;> simp [pairValue,meanValue,value,masses,ray,realVector,Fin.sum_univ_three]

@[simp] theorem cast_anchor (face : Fin 3) (e : ℚ) (lo hi : Fin 4 → ℚ) (i : Fin 4) :
    ((anchor face e lo hi i : ℚ) : ℝ)=anchor face (e:ℝ) (realVector lo) (realVector hi) i := by
  unfold anchor
  simp only [Rat.cast_div,cast_row_mass,cast_row_value]
  have eq : realVector (mixedCoordinate lo hi (fun _ ↦ 1/2)) =
      mixedCoordinate (realVector lo) (realVector hi) (fun _ ↦ 1/2) := by
    funext k
    simp [realVector,mixedCoordinate]
  rw [eq]

def RationalTiltCube (face : Fin 3) (e γ : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  (∀ k i, 0<rowMass face e (cornerCoordinate lo hi k) i ∧
    |rowValue face e (cornerCoordinate lo hi k) i|≤rowMass face e (cornerCoordinate lo hi k) i) ∧
  (∀ k j, 0<pairMass face e γ (cornerCoordinate lo hi k) j ∧
    |pairValue face e (cornerCoordinate lo hi k) j|≤pairMass face e γ (cornerCoordinate lo hi k) j)

theorem normalized_of_rational {face : Fin 3} {e γ : ℚ} {lo hi : Fin 4 → ℚ}
    (h : RationalTiltCube face e γ lo hi) : TiltNormalized face (e:ℝ) (γ:ℝ) (realVector lo) (realVector hi) := by
  constructor
  · intro k i
    have a : (0:ℝ)<((rowMass face e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).1
    have b : |((rowValue face e (cornerCoordinate lo hi k) i:ℚ):ℝ)|≤
        ((rowMass face e (cornerCoordinate lo hi k) i:ℚ):ℝ) := by exact_mod_cast (h.1 k i).2
    simpa only [cast_row_mass,cast_row_value,cast_corner] using And.intro a b
  · intro k j
    have a : (0:ℝ)<((pairMass face e γ (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).1
    have b : |((pairValue face e (cornerCoordinate lo hi k) j:ℚ):ℝ)|≤
        ((pairMass face e γ (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h.2 k j).2
    simpa only [cast_pair_mass,cast_pair_value,cast_corner] using And.intro a b

def RationalTiltPairRange (face : Fin 3) (e γ : ℚ) (lo hi : Fin 4 → ℚ) (pl pu : Fin 3 → ℚ) : Prop :=
  ∀ k j, pl j*pairMass face e γ (cornerCoordinate lo hi k) j≤pairValue face e (cornerCoordinate lo hi k) j ∧
    pairValue face e (cornerCoordinate lo hi k) j≤pu j*pairMass face e γ (cornerCoordinate lo hi k) j

theorem pair_range_of_rational {face : Fin 3} {e γ : ℚ} {lo hi : Fin 4 → ℚ} {pl pu : Fin 3 → ℚ}
    (h : RationalTiltPairRange face e γ lo hi pl pu) (k : Corner) (j : Fin 3) :
    realVector pl j*pairMass face (e:ℝ) (γ:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      pairValue face (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j ∧
    pairValue face (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j≤
      realVector pu j*pairMass face (e:ℝ) (γ:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j := by
  have a : ((pl j*pairMass face e γ (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((pairValue face e (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).1
  have b : ((pairValue face e (cornerCoordinate lo hi k) j:ℚ):ℝ)≤
      ((pu j*pairMass face e γ (cornerCoordinate lo hi k) j:ℚ):ℝ) := by exact_mod_cast (h k j).2
  simpa only [Rat.cast_mul,cast_pair_mass,cast_pair_value,cast_corner,realVector] using And.intro a b

def RationalTiltVertexGap (face : Fin 3) (e γ g : ℚ) (lo hi a b : Fin 4 → ℚ) (d f : Fin 3 → ℚ) : Prop :=
  ∀ k, g ≤ (∑ i, (2:ℚ)*(a i*rowMass face e (cornerCoordinate lo hi k) i+
    b i*rowValue face e (cornerCoordinate lo hi k) i))-
    ∑ j, (d j*pairMass face e γ (cornerCoordinate lo hi k) j+f j*pairValue face e (cornerCoordinate lo hi k) j)

theorem vertex_gap_of_rational {face : Fin 3} {e γ g : ℚ} {lo hi a b : Fin 4 → ℚ} {d f : Fin 3 → ℚ}
    (h : RationalTiltVertexGap face e γ g lo hi a b d f) (k : Corner) :
    (g:ℝ) ≤ (∑ i, (2:ℝ)*(realVector a i*
        rowMass face (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i+
      realVector b i*rowValue face (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) i))-
    ∑ j, (realVector d j*pairMass face (e:ℝ) (γ:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j+
      realVector f j*pairValue face (e:ℝ) (cornerCoordinate (realVector lo) (realVector hi) k) j) := by
  have bound : (g:ℝ) ≤ ((∑ i, (2:ℚ)*(a i*rowMass face e (cornerCoordinate lo hi k) i+
      b i*rowValue face e (cornerCoordinate lo hi k) i))-
      ∑ j, (d j*pairMass face e γ (cornerCoordinate lo hi k) j+f j*pairValue face e (cornerCoordinate lo hi k) j) : ℚ) := by
    exact_mod_cast h k
  simpa only [Rat.cast_sub,Rat.cast_sum,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,
    cast_row_mass,cast_row_value,cast_pair_mass,cast_pair_value,cast_corner,realVector] using bound


private theorem absolute_affine_bound {a b l u x r : ℝ} (h : l≤x ∧ x≤u)
    (hl : |b-a*l|≤r) (hu : |b-a*u|≤r) : |b-a*x|≤r := by
  rw [abs_le] at hl hu ⊢
  rcases le_total 0 a with ha | ha
  · have hL := mul_le_mul_of_nonneg_left h.1 ha
    have hU := mul_le_mul_of_nonneg_left h.2 ha
    exact ⟨by linarith [hu.1],by linarith [hl.2]⟩
  · have hL := mul_le_mul_of_nonpos_left h.1 ha
    have hU := mul_le_mul_of_nonpos_left h.2 ha
    exact ⟨by linarith [hl.1],by linarith [hu.2]⟩


private theorem signedSlope_cast {q x : ℚ} {p : ℝ} (hp : (q:ℝ)=p) :
    p*HlawkaTwoPlusTwo.signedPower (p-1) (x:ℝ) = (signedSlope q x:ℝ)*|(x:ℝ)|^(p-1) := by
  by_cases hx : 0≤x
  · have hx' : 0≤(x:ℝ) := by exact_mod_cast hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx',abs_of_nonneg hx',hp]
  · have hx' : (x:ℝ)<0 := by exact_mod_cast lt_of_not_ge hx
    simp [HlawkaTwoPlusTwo.signedPower,signedSlope,hx,hx'.not_ge,abs_of_neg hx',hp]


def endpointValid (d : EndpointData) (n den : ℕ) (face : Fin 3) (e γ g : ℚ) (lo hi : Fin 4 → ℚ) : Prop :=
  let q : ℚ := (n:ℚ)/den
  (∀ i,
    let x := anchor face e lo hi i
    let a := signedSlope q x
    (d.anchorPowers i).valid |x| n den ∧ (d.anchorSlopes i).valid |x| (n-den) den ∧
    d.offset i+d.radius i≤(1-q)*(d.anchorPowers i).upper ∧
    |d.slope i-a*(d.anchorSlopes i).lower|≤d.radius i ∧
    |d.slope i-a*(d.anchorSlopes i).upper|≤d.radius i) ∧
  (∀ j,
    (d.lowerPowers j).valid |d.pairLower j| n den ∧ (d.upperPowers j).valid |d.pairUpper j| n den ∧
    (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j ∧
    (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j) ∧
  RationalTiltPairRange face e γ lo hi d.pairLower d.pairUpper ∧
  RationalTiltVertexGap face e γ g lo hi d.offset d.slope d.pairOffset d.pairSlope

noncomputable def endpointSound {d : EndpointData} {n den : ℕ} {face : Fin 3} {e γ g : ℚ} {lo hi : Fin 4 → ℚ}
    (hden : 0<den) (hn : den≤n) (h : endpointValid d n den face e γ g lo hi) :
    TiltEndpoint face (e:ℝ) (γ:ℝ) ((n:ℝ)/den) (g:ℝ) (realVector lo) (realVector hi) := by
  let q : ℚ := (n:ℚ)/den
  let p : ℝ := (n:ℝ)/den
  have hden' : (0:ℝ)<den := by exact_mod_cast hden
  have hp : 1≤p := (le_div_iff₀ hden').2 (by simpa only [one_mul] using (show (den:ℝ)≤n by exact_mod_cast hn))
  have hq : (q:ℝ)=p := by simp [q,p]
  have exponent : ((↑(n-den) : ℝ)/den)=p-1 := by
    rw [Nat.cast_sub hn]
    dsimp [p]
    field_simp [hden'.ne']
  refine {
    offset := realVector d.offset, slope := realVector d.slope, radius := realVector d.radius,
    pairOffset := realVector d.pairOffset, pairSlope := realVector d.pairSlope,
    pairLower := realVector d.pairLower, pairUpper := realVector d.pairUpper,
    offset_le := ?_, slope_le := ?_, pair_lower := ?_, pair_upper := ?_,
    pair_range := pair_range_of_rational h.2.2.1,
    vertex_gap := vertex_gap_of_rational h.2.2.2 }
  · intro i
    have fits := h.1 i
    have power := (PowerBounds.sound hden fits.1).2
    simp only [Rat.cast_abs,cast_anchor] at power
    have offset : ((d.offset i+d.radius i:ℚ):ℝ)≤(((1-q)*(d.anchorPowers i).upper:ℚ):ℝ) := by
      exact_mod_cast fits.2.2.1
    simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,hq] at offset
    exact offset.trans (mul_le_mul_of_nonpos_left power (sub_nonpos.mpr hp))
  · intro i
    have fits := h.1 i
    let a := signedSlope q (anchor face e lo hi i)
    have power := PowerBounds.sound hden fits.2.1
    simp only [Rat.cast_abs,cast_anchor,exponent] at power
    have lower : |((d.slope i-a*(d.anchorSlopes i).lower:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.1
    have upper : |((d.slope i-a*(d.anchorSlopes i).upper:ℚ):ℝ)|≤(d.radius i:ℝ) := by
      exact_mod_cast fits.2.2.2.2
    simp only [Rat.cast_sub,Rat.cast_mul] at lower upper
    have form := signedSlope_cast (x := anchor face e lo hi i) hq
    rw [cast_anchor] at form
    change |(d.slope i:ℝ)-p*HlawkaTwoPlusTwo.signedPower (p-1)
      (anchor face (e:ℝ) (realVector lo) (realVector hi) i)|≤(d.radius i:ℝ)
    rw [form]
    exact absolute_affine_bound power lower upper
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.lowerPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairLower j := fits.2.2.1
    exact power.trans (by change ((d.lowerPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairLower j:ℝ); exact_mod_cast cap)
  · intro j
    have fits := h.2.1 j
    have power := (PowerBounds.sound hden fits.2.1).2
    rw [Rat.cast_abs] at power
    have cap : (d.upperPowers j).upper≤d.pairOffset j+d.pairSlope j*d.pairUpper j := fits.2.2.2
    exact power.trans (by change ((d.upperPowers j).upper:ℝ)≤(d.pairOffset j:ℝ)+(d.pairSlope j:ℝ)*(d.pairUpper j:ℝ); exact_mod_cast cap)


def TiltCoveredRange (p₀ p₁ : ℝ) (face : Fin 3) (η γ : ℝ) (lo hi : Fin 4→ℝ) : Prop :=
  ∀ p∈Icc p₀ p₁, ∀ u : Fin 4→ℝ, (∀ i,u i∈Icc (lo i) (hi i)) → 0≤gap p face η γ u

theorem coveredFromEndpoints {p₀ p₁ e γ : ℝ} {face : Fin 3} {lo hi : Fin 4→ℝ}
    (hp₀ : (27/10:ℝ)≤p₀) (hp₁ : p₀<p₁) (hWidth : ∀ i,lo i<hi i)
    (hn : TiltNormalized face e γ lo hi) (lower : TiltEndpoint face e γ p₀ ((p₁-p₀)^2/50) lo hi)
    (upper : TiltEndpoint face e γ p₁ ((p₁-p₀)^2/50) lo hi) : TiltCoveredRange p₀ p₁ face e γ lo hi := by
  intro p hp u hu
  let t i := (u i-lo i)/(hi i-lo i)
  have ht (i : Fin 4) : t i∈Icc 0 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hu i).1) (sub_nonneg.mpr (hWidth i).le),
      (div_le_one (sub_pos.mpr (hWidth i))).2 (sub_le_sub_right (hu i).2 _)⟩
  have eq : mixedCoordinate lo hi t=u := by
    funext i
    dsimp only [mixedCoordinate,t]
    field_simp [(sub_pos.mpr (hWidth i)).ne'] <;> ring
  rw [← eq]
  exact tilt_box hp₀ hp₁ hp ht hn lower upper

instance (face : Fin 3) (e γ : ℚ) (lo hi : Fin 4→ℚ) : Decidable (RationalTiltCube face e γ lo hi) := by
  unfold RationalTiltCube
  infer_instance

instance (d : EndpointData) (n den : ℕ) (face : Fin 3) (e γ g : ℚ) (lo hi : Fin 4→ℚ) :
    Decidable (endpointValid d n den face e γ g lo hi) := by
  unfold endpointValid PowerBounds.valid RationalTiltPairRange RationalTiltVertexGap
  infer_instance

structure EndpointExponent where
  num : ℕ
  den : ℕ

def EndpointExponent.rational (q : EndpointExponent) : ℚ := (q.num:ℚ)/q.den
noncomputable def EndpointExponent.real (q : EndpointExponent) : ℝ := (q.num:ℝ)/q.den

@[simp] theorem EndpointExponent.cast_rational (q : EndpointExponent) : (q.rational:ℝ)=q.real := by
  simp [EndpointExponent.rational,EndpointExponent.real]

def endpointError (q₀ q₁ : EndpointExponent) : ℚ := (q₁.rational-q₀.rational)^2/50

@[simp] theorem cast_endpointError (q₀ q₁ : EndpointExponent) :
    (endpointError q₀ q₁:ℝ)=(q₁.real-q₀.real)^2/50 := by
  simp [endpointError]

inductive TiltTree where
  | cell (lower upper : EndpointData)
  | split (axis : Fin 4) (mid : ℚ) (lower upper : TiltTree)
  | splitExponent (mid : EndpointExponent) (lower upper : TiltTree)

def TiltTree.check (face : Fin 3) (e γ : ℚ) (q₀ q₁ : EndpointExponent) (lo hi : Fin 4→ℚ) : TiltTree→Bool
  | .cell lower upper =>
      decide (0<q₀.den ∧ q₀.den≤q₀.num ∧ 0<q₁.den ∧ q₁.den≤q₁.num ∧
        (27/10:ℚ)≤q₀.rational ∧ q₀.rational<q₁.rational ∧ ∀ i,lo i<hi i) &&
      decide (RationalTiltCube face e γ lo hi) &&
      decide (endpointValid lower q₀.num q₀.den face e γ (endpointError q₀ q₁) lo hi) &&
      decide (endpointValid upper q₁.num q₁.den face e γ (endpointError q₀ q₁) lo hi)
  | .split axis mid left right =>
      left.check face e γ q₀ q₁ lo (Function.update hi axis mid) &&
        right.check face e γ q₀ q₁ (Function.update lo axis mid) hi
  | .splitExponent mid left right =>
      left.check face e γ q₀ mid lo hi && right.check face e γ mid q₁ lo hi

theorem coveredJoinCoordinate {face : Fin 3} {e γ p₀ p₁ : ℝ} {lo hi : Fin 4→ℚ}
    (axis : Fin 4) (mid : ℚ)
    (L : TiltCoveredRange p₀ p₁ face e γ (realVector lo) (realVector (Function.update hi axis mid)))
    (R : TiltCoveredRange p₀ p₁ face e γ (realVector (Function.update lo axis mid)) (realVector hi)) :
    TiltCoveredRange p₀ p₁ face e γ (realVector lo) (realVector hi) := by
  rw [realVector_update] at L R
  intro p hp u hu
  rcases le_total (u axis) (mid:ℝ) with ha|ha
  · apply L p hp u
    intro i
    by_cases hIndex : i=axis
    · subst i
      exact ⟨(hu _).1,by simpa using ha⟩
    · simpa [Function.update_of_ne hIndex] using hu i
  · apply R p hp u
    intro i
    by_cases hIndex : i=axis
    · subst i
      exact ⟨by simpa using ha,(hu _).2⟩
    · simpa [Function.update_of_ne hIndex] using hu i

theorem coveredJoinCoordinateExplicit {face : Fin 3} {e γ p₀ p₁ : ℝ} {lo hi leftHi rightLo : Fin 4→ℚ}
    (axis : Fin 4) (mid : ℚ)
    (leftBound : Function.update hi axis mid=leftHi) (rightBound : Function.update lo axis mid=rightLo)
    (L : TiltCoveredRange p₀ p₁ face e γ (realVector lo) (realVector leftHi))
    (R : TiltCoveredRange p₀ p₁ face e γ (realVector rightLo) (realVector hi)) :
    TiltCoveredRange p₀ p₁ face e γ (realVector lo) (realVector hi) := by
  subst leftHi
  subst rightLo
  exact coveredJoinCoordinate axis mid L R

theorem coveredJoinExponent {face : Fin 3} {e γ p₀ mid p₁ : ℝ} {lo hi : Fin 4→ℝ}
    (L : TiltCoveredRange p₀ mid face e γ lo hi) (R : TiltCoveredRange mid p₁ face e γ lo hi) :
    TiltCoveredRange p₀ p₁ face e γ lo hi := by
  intro p hp u hu
  rcases le_total p mid with ha|ha
  · exact L p ⟨hp.1,ha⟩ u hu
  · exact R p ⟨ha,hp.2⟩ u hu

theorem TiltTree.sound {face : Fin 3} {e γ : ℚ} {q₀ q₁ : EndpointExponent} {lo hi : Fin 4→ℚ}
    {tree : TiltTree} (h : tree.check face e γ q₀ q₁ lo hi = true) :
    TiltCoveredRange q₀.real q₁.real face (e:ℝ) (γ:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing q₀ q₁ lo hi with
  | cell lower upper =>
    simp only [TiltTree.check,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] at h
    obtain ⟨hden,hnum,hden',hnum',fa,fb,width,hn,low,high⟩ := h
    have fa' : (27/10:ℝ)≤q₀.real := by
      have tmp : ((27/10:ℚ):ℝ)≤(q₀.rational:ℝ) := by exact_mod_cast fa
      rwa [EndpointExponent.cast_rational, show (((27/10:ℚ):ℝ))=(27/10:ℝ) by norm_num] at tmp
    have fb' : q₀.real<q₁.real := by
      have tmp : (q₀.rational:ℝ)<(q₁.rational:ℝ) := by exact_mod_cast fb
      simpa only [EndpointExponent.cast_rational] using tmp
    have wd (i : Fin 4) : realVector lo i<realVector hi i := by
      change (lo i:ℝ)<(hi i:ℝ)
      exact_mod_cast width i
    have low' := endpointSound hden hnum low
    have high' := endpointSound hden' hnum' high
    rw [cast_endpointError] at low' high'
    exact coveredFromEndpoints fa' fb' wd (normalized_of_rational hn) low' high'
  | split axis mid left right ihLeft ihRight =>
    obtain ⟨hL,hR⟩ := Bool.and_eq_true_iff.mp h
    exact coveredJoinCoordinate axis mid (ihLeft hL) (ihRight hR)
  | splitExponent mid left right ihLeft ihRight =>
    obtain ⟨hL,hR⟩ := Bool.and_eq_true_iff.mp h
    exact coveredJoinExponent (ihLeft hL) (ihRight hR)


end HlawkaDualHalfTiltedRational
end

open HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfTiltedTensor HlawkaDualHalfTiltedRational
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

open HlawkaDualHalfFar HlawkaDualHalfFarRational HlawkaDualHalfTiltedTensor HlawkaDualHalfTiltedRational

open scoped BigOperators

set_option Elab.async false

set_option maxHeartbeats 0

namespace HlawkaHalfTiltedMinSix1FirstPart000Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![191/400,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-1/2:ℚ),(1/2:ℚ)]=(![97/200,1,-1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1,0]:Fin 4→ℝ) i) ((![97/200,1,-1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p020).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart000Split4

namespace HlawkaHalfTiltedMinSix1FirstPart001Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1/2:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1/2:ℚ),(0:ℚ)]=(![191/400,0,-1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]=(![97/200,1,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1/2,0]:Fin 4→ℝ) i) ((![97/200,1,0,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p012).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart001Split4

namespace HlawkaHalfTiltedMinSix1FirstPart002Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]=(![191/400,0,-1,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]=(![97/200,1,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1,1/2]:Fin 4→ℝ) i) ((![97/200,1,0,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p071).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart002Split4

namespace HlawkaHalfTiltedMinSix1FirstPart003Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]=(![191/400,0,-1,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]=(![97/200,1,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1,3/4]:Fin 4→ℝ) i) ((![97/200,1,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p025).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart003Split4

namespace HlawkaHalfTiltedMinSix1FirstPart004Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]=(![191/400,0,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)]=(![97/200,1,1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,0,0]:Fin 4→ℝ) i) ((![97/200,1,1/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p021).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart004Split4

namespace HlawkaHalfTiltedMinSix1FirstPart005Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]=(![191/400,0,1/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![97/200,1/2,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,1/4,0]:Fin 4→ℝ) i) ((![97/200,1/2,1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p051).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart005Split4

namespace HlawkaHalfTiltedMinSix1FirstPart006Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(1/4:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(1/4:ℚ),(0:ℚ)]=(![191/400,1/2,1/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![97/200,1,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,1/4,0]:Fin 4→ℝ) i) ((![97/200,1,1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p048).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart006Split4

namespace HlawkaHalfTiltedMinSix1FirstPart007Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]=(![191/400,0,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)]=(![97/200,1,1/2,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,0,1/2]:Fin 4→ℝ) i) ((![97/200,1,1/2,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p062).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart007Split4

namespace HlawkaHalfTiltedMinSix1FirstPart008Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(3/4:ℚ)]=(![191/400,0,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]=(![97/200,1,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,0,3/4]:Fin 4→ℝ) i) ((![97/200,1,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p082).2.2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart008Split4

namespace HlawkaHalfTiltedMinSix1FirstPart009Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(5/8:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]=(![191/400,0,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(5/8:ℚ),(1/2:ℚ)]=(![97/200,1,5/8,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,1/2,0]:Fin 4→ℝ) i) ((![97/200,1,5/8,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p007).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart009Split4

namespace HlawkaHalfTiltedMinSix1FirstPart010Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(3/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]=(![191/400,0,5/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(3/4:ℚ),(1/2:ℚ)]=(![97/200,1/2,3/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,5/8,0]:Fin 4→ℝ) i) ((![97/200,1/2,3/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p035).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart010Split4

namespace HlawkaHalfTiltedMinSix1FirstPart011Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(5/8:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(5/8:ℚ),(0:ℚ)]=(![191/400,1/2,5/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]=(![97/200,1,3/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,5/8,0]:Fin 4→ℝ) i) ((![97/200,1,3/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p044).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart011Split4

namespace HlawkaHalfTiltedMinSix1FirstPart012Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![191/400,0,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]=(![97/200,1,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,1/2,1/2]:Fin 4→ℝ) i) ((![97/200,1,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p002).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart012Split4

namespace HlawkaHalfTiltedMinSix1FirstPart013Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(7/8:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]=(![191/400,0,3/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(7/8:ℚ),(1/2:ℚ)]=(![97/200,1/2,7/8,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,3/4,0]:Fin 4→ℝ) i) ((![97/200,1/2,7/8,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p012).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart013Split4

namespace HlawkaHalfTiltedMinSix1FirstPart014Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(3/4:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(3/4:ℚ),(0:ℚ)]=(![191/400,1/2,3/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1/2:ℚ)]=(![97/200,1,7/8,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,3/4,0]:Fin 4→ℝ) i) ((![97/200,1,7/8,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p073).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart014Split4

namespace HlawkaHalfTiltedMinSix1FirstPart015Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(1/2:ℚ)]=(![191/400,0,3/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1:ℚ)]=(![97/200,1,7/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,3/4,1/2]:Fin 4→ℝ) i) ((![97/200,1,7/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p024).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart015Split4

namespace HlawkaHalfTiltedMinSix1FirstPart016Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(7/8:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(7/8:ℚ),(0:ℚ)]=(![191/400,0,7/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]=(![97/200,1,1,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,7/8,0]:Fin 4→ℝ) i) ((![97/200,1,1,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (0:Fin 3)=0 then ![e,l,r] else if (0:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p052).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1FirstPart016Split4

namespace HlawkaHalfTiltedMinSix1SecondPart000Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![191/400,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)]=(![97/200,1/4,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1,0]:Fin 4→ℝ) i) ((![97/200,1/4,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p013).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart000Split4

namespace HlawkaHalfTiltedMinSix1SecondPart001Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/4:ℚ),(-1:ℚ),(0:ℚ)]=(![191/400,1/4,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]=(![97/200,1/2,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/4,-1,0]:Fin 4→ℝ) i) ((![97/200,1/2,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p072).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart001Split4

namespace HlawkaHalfTiltedMinSix1SecondPart002Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(-1:ℚ),(0:ℚ)]=(![191/400,1/2,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-1/2:ℚ),(1:ℚ)]=(![97/200,1,-1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,-1,0]:Fin 4→ℝ) i) ((![97/200,1,-1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p033).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart002Split4

namespace HlawkaHalfTiltedMinSix1SecondPart003Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(0:ℚ)]=(![191/400,1/2,-1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]=(![97/200,1,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,-1/2,0]:Fin 4→ℝ) i) ((![97/200,1,0,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p084).2.2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart003Split4

namespace HlawkaHalfTiltedMinSix1SecondPart004Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-1/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]=(![191/400,1/2,-1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-1/4:ℚ),(1:ℚ)]=(![97/200,1,-1/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,-1/2,1/2]:Fin 4→ℝ) i) ((![97/200,1,-1/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p034).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart004Split4

namespace HlawkaHalfTiltedMinSix1SecondPart005Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(-1/4:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(-1/4:ℚ),(1/2:ℚ)]=(![191/400,1/2,-1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)]=(![97/200,3/4,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,-1/4,1/2]:Fin 4→ℝ) i) ((![97/200,3/4,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p084).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart005Split4

namespace HlawkaHalfTiltedMinSix1SecondPart006Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(1/2:ℚ)]=(![191/400,3/4,-1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]=(![97/200,1,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,3/4,-1/4,1/2]:Fin 4→ℝ) i) ((![97/200,1,0,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p085).2.2.2.2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart006Split4

namespace HlawkaHalfTiltedMinSix1SecondPart007Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(7/8:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]=(![191/400,3/4,-1/4,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(7/8:ℚ)]=(![97/200,1,-1/8,7/8]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,3/4,-1/4,3/4]:Fin 4→ℝ) i) ((![97/200,1,-1/8,7/8]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p085).2.2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart007Split4

namespace HlawkaHalfTiltedMinSix1SecondPart008Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(7/8:ℚ)]) (realVector ![(97/200:ℚ),(7/8:ℚ),(-1/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(7/8:ℚ)]=(![191/400,3/4,-1/4,7/8]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(7/8:ℚ),(-1/8:ℚ),(1:ℚ)]=(![97/200,7/8,-1/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,3/4,-1/4,7/8]:Fin 4→ℝ) i) ((![97/200,7/8,-1/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p085).2.2.2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart008Split4

namespace HlawkaHalfTiltedMinSix1SecondPart009Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(7/8:ℚ),(-1/4:ℚ),(7/8:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-3/16:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(7/8:ℚ),(-1/4:ℚ),(7/8:ℚ)]=(![191/400,7/8,-1/4,7/8]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-3/16:ℚ),(1:ℚ)]=(![97/200,1,-3/16,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,7/8,-1/4,7/8]:Fin 4→ℝ) i) ((![97/200,1,-3/16,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p084).2.2.2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart009Split4

namespace HlawkaHalfTiltedMinSix1SecondPart010Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(7/8:ℚ),(-3/16:ℚ),(7/8:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(7/8:ℚ),(-3/16:ℚ),(7/8:ℚ)]=(![191/400,7/8,-3/16,7/8]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]=(![97/200,1,-1/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,7/8,-3/16,7/8]:Fin 4→ℝ) i) ((![97/200,1,-1/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p063).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart010Split4

namespace HlawkaHalfTiltedMinSix1SecondPart011Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(3/4:ℚ),(-1/8:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(3/4:ℚ),(-1/8:ℚ),(3/4:ℚ)]=(![191/400,3/4,-1/8,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]=(![97/200,1,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,3/4,-1/8,3/4]:Fin 4→ℝ) i) ((![97/200,1,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p035).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart011Split4

namespace HlawkaHalfTiltedMinSix1SecondPart012Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/4:ℚ),(1/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]=(![191/400,0,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/4:ℚ),(1/4:ℚ),(1:ℚ)]=(![97/200,1/4,1/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,0,0]:Fin 4→ℝ) i) ((![97/200,1/4,1/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p003).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart012Split4

namespace HlawkaHalfTiltedMinSix1SecondPart013Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/4:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]=(![191/400,0,1/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/4:ℚ),(1/2:ℚ),(1:ℚ)]=(![97/200,1/4,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,1/4,0]:Fin 4→ℝ) i) ((![97/200,1/4,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p072).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart013Split4

namespace HlawkaHalfTiltedMinSix1SecondPart014Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/4:ℚ),(0:ℚ),(0:ℚ)]=(![191/400,1/4,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]=(![97/200,1/2,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/4,0,0]:Fin 4→ℝ) i) ((![97/200,1/2,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p034).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart014Split4

namespace HlawkaHalfTiltedMinSix1SecondPart015Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ)]=(![191/400,1/2,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/4:ℚ),(1:ℚ)]=(![97/200,1,1/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,0,0]:Fin 4→ℝ) i) ((![97/200,1,1/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p003).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart015Split4

namespace HlawkaHalfTiltedMinSix1SecondPart016Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(1/4:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(1/4:ℚ),(0:ℚ)]=(![191/400,1/2,1/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]=(![97/200,1,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,1/4,0]:Fin 4→ℝ) i) ((![97/200,1,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p022).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart016Split4

namespace HlawkaHalfTiltedMinSix1SecondPart017Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/4:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]=(![191/400,0,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/4:ℚ),(3/4:ℚ),(1:ℚ)]=(![97/200,1/4,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,1/2,0]:Fin 4→ℝ) i) ((![97/200,1/4,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p004).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart017Split4

namespace HlawkaHalfTiltedMinSix1SecondPart018Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/4:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/4:ℚ),(1/2:ℚ),(0:ℚ)]=(![191/400,1/4,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]=(![97/200,1/2,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/4,1/2,0]:Fin 4→ℝ) i) ((![97/200,1/2,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p011).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart018Split4

namespace HlawkaHalfTiltedMinSix1SecondPart019Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(1/2:ℚ),(0:ℚ)]=(![191/400,1/2,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]=(![97/200,1,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,1/2,0]:Fin 4→ℝ) i) ((![97/200,1,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p023).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart019Split4

namespace HlawkaHalfTiltedMinSix1SecondPart020Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]=(![191/400,0,3/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1:ℚ)]=(![97/200,1,7/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,3/4,0]:Fin 4→ℝ) i) ((![97/200,1,7/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p014).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart020Split4

namespace HlawkaHalfTiltedMinSix1SecondPart021Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(7/8:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(7/8:ℚ),(0:ℚ)]=(![191/400,0,7/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]=(![97/200,1,1,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,7/8,0]:Fin 4→ℝ) i) ((![97/200,1,1,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (1:Fin 3)=0 then ![e,l,r] else if (1:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p081).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1SecondPart021Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart000Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![191/400,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-1/2:ℚ),(1/2:ℚ)]=(![97/200,1,-1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1,0]:Fin 4→ℝ) i) ((![97/200,1,-1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p064).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart000Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart001Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1/2:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1/2:ℚ),(0:ℚ)]=(![191/400,0,-1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]=(![97/200,1,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1/2,0]:Fin 4→ℝ) i) ((![97/200,1,0,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p043).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart001Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart002Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]=(![191/400,0,-1,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(3/4:ℚ)]=(![97/200,1/2,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1,1/2]:Fin 4→ℝ) i) ((![97/200,1/2,0,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p047).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart002Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart003Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]=(![191/400,0,-1,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)]=(![97/200,1/4,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1,3/4]:Fin 4→ℝ) i) ((![97/200,1/4,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p010).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart003Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart004Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/4:ℚ),(-1:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/4:ℚ),(-1:ℚ),(3/4:ℚ)]=(![191/400,1/4,-1,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]=(![97/200,1/2,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/4,-1,3/4]:Fin 4→ℝ) i) ((![97/200,1/2,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p058).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart004Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart005Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(-1:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(-1:ℚ),(1/2:ℚ)]=(![191/400,1/2,-1,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-1/2:ℚ),(1:ℚ)]=(![97/200,1,-1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,-1,1/2]:Fin 4→ℝ) i) ((![97/200,1,-1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p042).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart005Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart006Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]=(![191/400,1/2,-1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(3/4:ℚ)]=(![97/200,1,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,-1/2,1/2]:Fin 4→ℝ) i) ((![97/200,1,0,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p018).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart006Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart007Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-1/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(3/4:ℚ)]=(![191/400,1/2,-1/2,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-1/4:ℚ),(1:ℚ)]=(![97/200,1,-1/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,-1/2,3/4]:Fin 4→ℝ) i) ((![97/200,1,-1/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p053).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart007Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart008Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(-1/4:ℚ),(3/4:ℚ)]=(![191/400,1/2,-1/4,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(3/4:ℚ),(0:ℚ),(1:ℚ)]=(![97/200,3/4,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,-1/4,3/4]:Fin 4→ℝ) i) ((![97/200,3/4,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p007).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart008Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart009Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(7/8:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]=(![191/400,3/4,-1/4,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(7/8:ℚ)]=(![97/200,1,0,7/8]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,3/4,-1/4,3/4]:Fin 4→ℝ) i) ((![97/200,1,0,7/8]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p006).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart009Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart010Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(7/8:ℚ)]) (realVector ![(97/200:ℚ),(7/8:ℚ),(-1/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(7/8:ℚ)]=(![191/400,3/4,-1/4,7/8]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(7/8:ℚ),(-1/8:ℚ),(1:ℚ)]=(![97/200,7/8,-1/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,3/4,-1/4,7/8]:Fin 4→ℝ) i) ((![97/200,7/8,-1/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p081).2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart010Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart011Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(7/8:ℚ),(-1/4:ℚ),(7/8:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-3/16:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(7/8:ℚ),(-1/4:ℚ),(7/8:ℚ)]=(![191/400,7/8,-1/4,7/8]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-3/16:ℚ),(1:ℚ)]=(![97/200,1,-3/16,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,7/8,-1/4,7/8]:Fin 4→ℝ) i) ((![97/200,1,-3/16,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p084).2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart011Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart012Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(7/8:ℚ),(-3/16:ℚ),(7/8:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(7/8:ℚ),(-3/16:ℚ),(7/8:ℚ)]=(![191/400,7/8,-3/16,7/8]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]=(![97/200,1,-1/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,7/8,-3/16,7/8]:Fin 4→ℝ) i) ((![97/200,1,-1/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p065).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart012Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart013Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(3/4:ℚ),(-1/8:ℚ),(7/8:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(3/4:ℚ),(-1/8:ℚ),(7/8:ℚ)]=(![191/400,3/4,-1/8,7/8]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]=(![97/200,1,0,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,3/4,-1/8,7/8]:Fin 4→ℝ) i) ((![97/200,1,0,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p075).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart013Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart014Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]=(![191/400,0,0,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)]=(![97/200,1,1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,0,0]:Fin 4→ℝ) i) ((![97/200,1,1/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p079).2.1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart014Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart015Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]=(![191/400,0,1/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![97/200,1,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,1/4,0]:Fin 4→ℝ) i) ((![97/200,1,1/2,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p054).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart015Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart016Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(3/4:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]=(![191/400,0,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(3/4:ℚ)]=(![97/200,1/2,1/2,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,0,1/2]:Fin 4→ℝ) i) ((![97/200,1/2,1/2,3/4]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p023).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart016Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart017Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(3/4:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(0:ℚ),(3/4:ℚ)]=(![191/400,0,0,3/4]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]=(![97/200,1/2,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,0,3/4]:Fin 4→ℝ) i) ((![97/200,1/2,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p075).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart017Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart018Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)]=(![191/400,1/2,0,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/4:ℚ),(1:ℚ)]=(![97/200,1,1/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,0,1/2]:Fin 4→ℝ) i) ((![97/200,1,1/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p055).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart018Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart019Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)]=(![191/400,1/2,1/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]=(![97/200,1,1/2,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,1/4,1/2]:Fin 4→ℝ) i) ((![97/200,1,1/2,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p066).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart019Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart020Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(5/8:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]=(![191/400,0,1/2,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(5/8:ℚ),(1/2:ℚ)]=(![97/200,1,5/8,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,1/2,0]:Fin 4→ℝ) i) ((![97/200,1,5/8,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p017).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart020Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart021Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]=(![191/400,0,5/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]=(![97/200,1,3/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,5/8,0]:Fin 4→ℝ) i) ((![97/200,1,3/4,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p042).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart021Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart022Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![191/400,0,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]=(![97/200,1/2,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,1/2,1/2]:Fin 4→ℝ) i) ((![97/200,1/2,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p008).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart022Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart023Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(1/2:ℚ),(1/2:ℚ),(1/2:ℚ)]=(![191/400,1/2,1/2,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]=(![97/200,1,3/4,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,1/2,1/2,1/2]:Fin 4→ℝ) i) ((![97/200,1,3/4,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p024).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart023Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart024Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1/2:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]=(![191/400,0,3/4,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1/2:ℚ)]=(![97/200,1,7/8,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,3/4,0]:Fin 4→ℝ) i) ((![97/200,1,7/8,1/2]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p016).2
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart024Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart025Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(1/2:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(1/2:ℚ)]=(![191/400,0,3/4,1/2]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1:ℚ)]=(![97/200,1,7/8,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,3/4,1/2]:Fin 4→ℝ) i) ((![97/200,1,7/8,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p056).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart025Split4

namespace HlawkaHalfTiltedMinSix1ThirdPart026Split4
private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num
private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num
private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]
private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]
theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(7/8:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) := by
  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(7/8:ℚ),(0:ℚ)]=(![191/400,0,7/8,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]=(![97/200,1,1,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]
  have port :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,7/8,0]:Fin 4→ℝ) i) ((![97/200,1,1,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (2:Fin 3)=0 then ![e,l,r] else if (2:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := (HlawkaSchatten.DiagonalCutoff4.activation_min_six_tilt_p083).1
  simpa only [TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using port
end HlawkaHalfTiltedMinSix1ThirdPart026Split4

section
open HlawkaDualHalfFarRational HlawkaDualHalfTiltedRational

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace HlawkaHalfTiltedMinSix1FirstSplit4

theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 0 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) :=
  (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (0:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) 2 (-1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1FirstPart000Split4.certified HlawkaHalfTiltedMinSix1FirstPart001Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1FirstPart002Split4.certified HlawkaHalfTiltedMinSix1FirstPart003Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) 2 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1FirstPart004Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/4:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1FirstPart005Split4.certified HlawkaHalfTiltedMinSix1FirstPart006Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1FirstPart007Split4.certified HlawkaHalfTiltedMinSix1FirstPart008Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) 2 (5/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1FirstPart009Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(5/8:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1FirstPart010Split4.certified HlawkaHalfTiltedMinSix1FirstPart011Split4.certified)) HlawkaHalfTiltedMinSix1FirstPart012Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (7/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1/2:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1FirstPart013Split4.certified HlawkaHalfTiltedMinSix1FirstPart014Split4.certified) HlawkaHalfTiltedMinSix1FirstPart015Split4.certified) HlawkaHalfTiltedMinSix1FirstPart016Split4.certified))))


end HlawkaHalfTiltedMinSix1FirstSplit4
end


section
open HlawkaDualHalfFarRational HlawkaDualHalfTiltedRational

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace HlawkaHalfTiltedMinSix1SecondSplit4

theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 1 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) :=
  (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (0:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) 1 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart000Split4.certified HlawkaHalfTiltedMinSix1SecondPart001Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart002Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart003Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart004Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(-1/4:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 1 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart005Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart006Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]) 3 (7/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart007Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(7/8:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]) 1 (7/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart008Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(7/8:ℚ),(-1/4:ℚ),(7/8:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]) 2 (-3/16:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart009Split4.certified HlawkaHalfTiltedMinSix1SecondPart010Split4.certified))) HlawkaHalfTiltedMinSix1SecondPart011Split4.certified))))))) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]) 1 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1/4:ℚ),(1/2:ℚ),(1:ℚ)]) 2 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart012Split4.certified HlawkaHalfTiltedMinSix1SecondPart013Split4.certified) HlawkaHalfTiltedMinSix1SecondPart014Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 2 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart015Split4.certified HlawkaHalfTiltedMinSix1SecondPart016Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1/2:ℚ),(3/4:ℚ),(1:ℚ)]) 1 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart017Split4.certified HlawkaHalfTiltedMinSix1SecondPart018Split4.certified) HlawkaHalfTiltedMinSix1SecondPart019Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (7/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1SecondPart020Split4.certified HlawkaHalfTiltedMinSix1SecondPart021Split4.certified))))


end HlawkaHalfTiltedMinSix1SecondSplit4
end


section
open HlawkaDualHalfFarRational HlawkaDualHalfTiltedRational

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace HlawkaHalfTiltedMinSix1ThirdSplit4

theorem certified : TiltCoveredRange (⟨27,10⟩ : EndpointExponent).real (⟨11,4⟩ : EndpointExponent).real 2 ((6/53:ℚ):ℝ) ((11/64:ℚ):ℝ) (realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) :=
  (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (0:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)]) 2 (-1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart000Split4.certified HlawkaHalfTiltedMinSix1ThirdPart001Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart002Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(3/4:ℚ)]) (hi := ![(97/200:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)]) 1 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart003Split4.certified HlawkaHalfTiltedMinSix1ThirdPart004Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(-1:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart005Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart006Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(-1/2:ℚ),(3/4:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart007Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 1 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart008Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(3/4:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 3 (7/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart009Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(7/8:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)]) 2 (-1/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(3/4:ℚ),(-1/4:ℚ),(7/8:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]) 1 (7/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart010Split4.certified (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(7/8:ℚ),(-1/4:ℚ),(7/8:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(-1/8:ℚ),(1:ℚ)]) 2 (-3/16:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart011Split4.certified HlawkaHalfTiltedMinSix1ThirdPart012Split4.certified)) HlawkaHalfTiltedMinSix1ThirdPart013Split4.certified)))))))) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1/2:ℚ)]) 2 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart014Split4.certified HlawkaHalfTiltedMinSix1ThirdPart015Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(0:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)]) 3 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart016Split4.certified HlawkaHalfTiltedMinSix1ThirdPart017Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)]) 2 (1/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart018Split4.certified HlawkaHalfTiltedMinSix1ThirdPart019Split4.certified))) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (3/4:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1/2:ℚ)]) 2 (5/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart020Split4.certified HlawkaHalfTiltedMinSix1ThirdPart021Split4.certified) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(1/2:ℚ),(1/2:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)]) 1 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart022Split4.certified HlawkaHalfTiltedMinSix1ThirdPart023Split4.certified)) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]) 2 (7/8:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (coveredJoinCoordinateExplicit (lo := ![(191/400:ℚ),(0:ℚ),(3/4:ℚ),(0:ℚ)]) (hi := ![(97/200:ℚ),(1:ℚ),(7/8:ℚ),(1:ℚ)]) 3 (1/2:ℚ) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) (by funext i; fin_cases i <;> norm_num [Function.update] <;> decide) HlawkaHalfTiltedMinSix1ThirdPart024Split4.certified HlawkaHalfTiltedMinSix1ThirdPart025Split4.certified) HlawkaHalfTiltedMinSix1ThirdPart026Split4.certified))))


end HlawkaHalfTiltedMinSix1ThirdSplit4
end


private theorem hEta : ((6/53:ℚ):ℝ)=(6/53:ℝ) := by norm_num

private theorem hGamma : ((11/64:ℚ):ℝ)=(11/64:ℝ) := by norm_num

private theorem hp0 : (⟨27,10⟩ : EndpointExponent).real=(27/10:ℝ) := by norm_num [EndpointExponent.real]

private theorem hp1 : (⟨11,4⟩ : EndpointExponent).real=(11/4:ℝ) := by norm_num [EndpointExponent.real]

theorem solution :
    ∀ face : Fin 3,
      ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4→ℝ,
      (∀ i, u i∈Set.Icc ((![191/400,0,-1,0]:Fin 4→ℝ) i) ((![97/200,1,1,1]:Fin 4→ℝ) i)) →
      let e : ℝ := 6/53
      let gamma : ℝ := 11/64
      let l := e+(1-3*e)*u 1
      let r := e+(1-3*e)*(1-u 1)
      let a : Fin 3→ℝ := if (face:Fin 3)=0 then ![e,l,r] else if (face:Fin 3)=1 then ![l,e,r] else ![l,r,e]
      let z : Fin 3→ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let n : Fin 3→ℝ := fun i ↦ a i*z i
      let m : ℝ := ∑ i,n i
      let rowMass : Fin 4→ℝ := ![u 0,(1-u 0)*a 0,(1-u 0)*a 1,(1-u 0)*a 2]
      let rowValue : Fin 4→ℝ := ![(-1/4)*m,(1/4)*n 0,(1/4)*n 1,(1/4)*n 2]
      let pairMass : Fin 3→ℝ := fun i ↦ 2*((1-a i)/2+(1-2*u 0)*gamma*(a i-1/3))
      let pairValue : Fin 3→ℝ := fun i ↦ (1/2)*(m-n i)
      0≤(∑ i,2*(rowMass i*|rowValue i/rowMass i|^p))-
        ∑ i,pairMass i*|pairValue i/pairMass i|^p := by

  have loCast : realVector ![(191/400:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ)]=(![191/400,0,-1,0]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]

  have hiCast : realVector ![(97/200:ℚ),(1:ℚ),(1:ℚ),(1:ℚ)]=(![97/200,1,1,1]:Fin 4→ℝ) := by
    funext i; fin_cases i <;> norm_num [realVector]

  intro face
  fin_cases face
  · have hFace : (⟨0,by decide⟩:Fin 3)=(0:Fin 3) := by decide
    simpa only [hFace,TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using HlawkaHalfTiltedMinSix1FirstSplit4.certified
  · have hFace : (⟨1,by decide⟩:Fin 3)=(1:Fin 3) := by decide
    simpa only [hFace,TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using HlawkaHalfTiltedMinSix1SecondSplit4.certified
  · have hFace : (⟨2,by decide⟩:Fin 3)=(2:Fin 3) := by decide
    simpa only [hFace,TiltCoveredRange,loCast,hiCast,hEta,hGamma,hp0,hp1,gap,masses,ray,value,meanValue,rowMass,rowValue,pairMass,pairValue,perspective] using HlawkaHalfTiltedMinSix1ThirdSplit4.certified

#print axioms solution
