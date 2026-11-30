-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_004
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:00:02.773598+00:00
-- url     : https://prove2.me/submissions/fb676016-2a2c-4bf6-8c44-3487d6979483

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
import Mathlib.Tactic.NormNum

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
namespace HlawkaHalfFarEta12CoverPart009
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 2 (-5/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (7/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (7/8 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 1 (1/2 : ℚ)
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-34752916799221/200000000000000 : ℚ), (-17/10 : ℚ), (-35803444944131/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-128455701024501/200000000000000 : ℚ), (27/10 : ℚ), (-130887066150603/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3497817670101/4140625000000 : ℚ), (-3849364104764111/28330000000000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-7638442670101/4140625000000 : ℚ), (-293042769564237/442656250000000 : ℚ), (1061441476551/1820312500000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-13/21 : ℚ), (0 : ℚ)]
          pairUpper := ![(-75/128 : ℚ), (-83/352 : ℚ), (233/320 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(210608499671/2000000000000 : ℚ),(263260624589/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2378809278231/10000000000000 : ℚ),(297351159779/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(302979319793/1250000000000 : ℚ),(484766911669/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17121230447/62500000000 : ℚ),(2739396871521/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(1180778664949/5000000000000 : ℚ),(2361557329899/10000000000000 : ℚ)⟩, ⟨(101115017733/5000000000000 : ℚ),(202230035467/10000000000000 : ℚ)⟩, ⟨(4245765906203/10000000000000 : ℚ),(1061441476551/2500000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-13718227955877/80000000000000 : ℚ), (-7/4 : ℚ), (-14140705598821/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-50169519381421/80000000000000 : ℚ), (11/4 : ℚ), (-51147310306763/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3560099255983/4140625000000 : ℚ), (-118772707124547/885312500000000 : ℚ), (0 : ℚ)]
          pairSlope := ![(-7700724255983/4140625000000 : ℚ), (-287173988797773/442656250000000 : ℚ), (4178941989201/7281250000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-13/21 : ℚ), (0 : ℚ)]
          pairUpper := ![(-75/128 : ℚ), (-83/352 : ℚ), (233/320 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(505025199957/5000000000000 : ℚ),(202010079983/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(456086539831/2000000000000 : ℚ),(570108174789/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72652429413/312500000000 : ℚ),(2324877741217/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2674491108063/10000000000000 : ℚ),(83577847127/312500000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
          upperPowers := ![⟨(143704734001/625000000000 : ℚ),(2299275744017/10000000000000 : ℚ)⟩, ⟨(188136226697/10000000000000 : ℚ),(94068113349/5000000000000 : ℚ)⟩, ⟨(10447354973/25000000000 : ℚ),(4178941989201/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-11916717773779/200000000000000 : ℚ), (-17/10 : ℚ), (-12401060909849/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-65475638515089/200000000000000 : ℚ), (27/10 : ℚ), (-67138821186381/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-25886867709511/62500000000000 : ℚ), (-234530589659731/6640000000000000 : ℚ), (-68520317325331/1060000000000000 : ℚ)]
          pairSlope := ![(-4735775574947/3906250000000 : ℚ), (-145211866355787/415000000000000 : ℚ), (4686471697079/6625000000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-157/336 : ℚ), (3/32 : ℚ)]
          pairUpper := ![(-27/64 : ℚ), (-19/176 : ℚ), (121/160 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182368542791/5000000000000 : ℚ),(364737085583/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(1212511824353/10000000000000 : ℚ),(606255912177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1243311503451/10000000000000 : ℚ),(310827875863/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1281778588281/10000000000000 : ℚ),(640889294141/5000000000000 : ℚ)⟩, ⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(24532992127/10000000000000 : ℚ),(191664001/78125000000 : ℚ)⟩, ⟨(4703233566237/10000000000000 : ℚ),(2351616783119/5000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-4611639605647/80000000000000 : ℚ), (-7/4 : ℚ), (-960523408871/16000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-25070226118641/80000000000000 : ℚ), (11/4 : ℚ), (-25726021679413/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-104091900077247/250000000000000 : ℚ), (-227216456327401/6640000000000000 : ℚ), (-6776805214397/106000000000000 : ℚ)]
          pairSlope := ![(-2358949840293/1953125000000 : ℚ), (-139983984931329/415000000000000 : ℚ), (2311549592431/3312500000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-157/336 : ℚ), (3/32 : ℚ)]
          pairUpper := ![(-27/64 : ℚ), (-19/176 : ℚ), (121/160 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68608814919/2000000000000 : ℚ),(85761018649/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(227911146533/2000000000000 : ℚ),(569777866333/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1169364621791/10000000000000 : ℚ),(36542644431/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1233931443727/10000000000000 : ℚ),(77120715233/625000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(21948890209/10000000000000 : ℚ),(2194889021/1000000000000 : ℚ)⟩, ⟨(4637990087021/10000000000000 : ℚ),(2318995043511/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-74628275107539/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (-271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (-207842856901191/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7291942701007/7296875000000 : ℚ), (-148835160778753/545000000000000 : ℚ), (145546188818863/2305000000000000 : ℚ)]
            pairSlope := ![(-14588817701007/7296875000000 : ℚ), (-318644680587/340625000000 : ℚ), (-95012722587/1800781250000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-7/10 : ℚ), (-2/5 : ℚ)]
            pairUpper := ![(-941/1408 : ℚ), (-23/64 : ℚ), (41/128 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2194949267867/10000000000000 : ℚ),(548737316967/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1924470897233/5000000000000 : ℚ),(3848941794467/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(763474794417/2000000000000 : ℚ),(1908686986043/5000000000000 : ℚ)⟩, ⟨(842484610773/10000000000000 : ℚ),(421242305387/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1684359613407/5000000000000 : ℚ),(673743845363/2000000000000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-29878354766117/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (-82331908272911/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-18599442832617/18242187500000 : ℚ), (-59392098758031/218000000000000 : ℚ), (138403898586911/2305000000000000 : ℚ)]
            pairSlope := ![(-36841630332617/18242187500000 : ℚ), (-196902768397/212890625000 : ℚ), (-367911570001/7203125000000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-7/10 : ℚ), (-2/5 : ℚ)]
            pairUpper := ![(-941/1408 : ℚ), (-23/64 : ℚ), (41/128 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1067084098789/5000000000000 : ℚ),(2134168197579/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(74847189339/200000000000 : ℚ),(3742359466951/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(468737417597/1250000000000 : ℚ),(3749899340777/10000000000000 : ℚ)⟩, ⟨(804757394997/10000000000000 : ℚ),(402378697499/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(660304351541/2000000000000 : ℚ),(1650760878853/5000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-10686936383851/40000000000000 : ℚ), (-17/10 : ℚ), (-31807117138561/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (-168417930426651/200000000000000 : ℚ), (27/10 : ℚ), (-121488019043139/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7075706123077/13937500000000 : ℚ), (-13056310194727/128750000000000 : ℚ), (103946992593207/2110000000000000 : ℚ)]
            pairSlope := ![(-5781518467549/4355468750000 : ℚ), (-433786409881/804687500000 : ℚ), (502327939677/6593750000000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (-173/320 : ℚ), (-43/160 : ℚ)]
            pairUpper := ![(-349/704 : ℚ), (-7/32 : ℚ), (25/64 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1571608291741/10000000000000 : ℚ),(785804145871/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3742013781/40000000000 : ℚ),(935503445251/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(24366020027/78125000000 : ℚ),(3118850563457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(562444532607/2500000000000 : ℚ),(2249778130429/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1900288486211/10000000000000 : ℚ),(475072121553/2500000000000 : ℚ)⟩, ⟨(143949738817/5000000000000 : ℚ),(57579895527/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(300754731739/2000000000000 : ℚ),(187971707337/1250000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-4252260185171/16000000000000 : ℚ), (-7/4 : ℚ), (-12534837608437/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (-66303237438713/80000000000000 : ℚ), (11/4 : ℚ), (-47370465953591/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1141191935903817/2230000000000000 : ℚ), (-820102239759/8240000000000 : ℚ), (98538435064857/2110000000000000 : ℚ)]
            pairSlope := ![(-23086949760171/17421875000000 : ℚ), (-422420697107/804687500000 : ℚ), (484352939509/6593750000000 : ℚ)]
            pairLower := ![(-13/16 : ℚ), (-173/320 : ℚ), (-43/160 : ℚ)]
            pairUpper := ![(-349/704 : ℚ), (-7/32 : ℚ), (25/64 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(303732870369/2000000000000 : ℚ),(759332175923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(447672771729/5000000000000 : ℚ),(895345543459/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3013783519941/10000000000000 : ℚ),(1506891759971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215320299789/1000000000000 : ℚ),(2153202997891/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(921370594311/5000000000000 : ℚ),(1842741188623/10000000000000 : ℚ)⟩, ⟨(33699100869/1250000000000 : ℚ),(269592806953/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(725964051703/5000000000000 : ℚ),(1451928103407/10000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-3915258371041/200000000000000 : ℚ), (-17/10 : ℚ), (-44323119020501/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (-32487714118161/200000000000000 : ℚ), (27/10 : ℚ), (-149715533316069/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1117518273824571/1758437500000000 : ℚ), (-148835160778753/545000000000000 : ℚ), (3190036236987/191000000000000 : ℚ)]
            pairSlope := ![(-679618289842569/439609375000000 : ℚ), (-318644680587/340625000000 : ℚ), (978558858977/2984375000000 : ℚ)]
            pairLower := ![(-19/21 : ℚ), (-7/10 : ℚ), (-1/20 : ℚ)]
            pairUpper := ![(-369/704 : ℚ), (-23/64 : ℚ), (35/64 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(11515465797/1000000000000 : ℚ),(115154657971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65181057383/500000000000 : ℚ),(1303621147661/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(601624335521/10000000000000 : ℚ),(300812167761/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2772509876223/10000000000000 : ℚ),(338441147/1220703125 : ℚ)⟩]
            lowerPowers := ![⟨(7632074952287/10000000000000 : ℚ),(238502342259/312500000000 : ℚ)⟩, ⟨(763474794417/2000000000000 : ℚ),(1908686986043/5000000000000 : ℚ)⟩, ⟨(614114013/2000000000000 : ℚ),(1535285033/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1747933914689/10000000000000 : ℚ),(174793391469/1000000000000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-1484251003267/80000000000000 : ℚ), (-7/4 : ℚ), (-17574919623937/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-12185570918763/80000000000000 : ℚ), (11/4 : ℚ), (-58736720897437/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4526058944846433/7033750000000000 : ℚ), (-59392098758031/218000000000000 : ℚ), (30893316294433/1910000000000000 : ℚ)]
            pairSlope := ![(-1363269339208623/879218750000000 : ℚ), (-196902768397/212890625000 : ℚ), (949638172377/2984375000000 : ℚ)]
            pairLower := ![(-19/21 : ℚ), (-7/10 : ℚ), (-1/20 : ℚ)]
            pairUpper := ![(-369/704 : ℚ), (-23/64 : ℚ), (35/64 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(313837850427/2500000000000 : ℚ),(1255351401709/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(34618099201/625000000000 : ℚ),(553889587217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2669850949883/10000000000000 : ℚ),(667462737471/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7593978130471/10000000000000 : ℚ),(949247266309/1250000000000 : ℚ)⟩, ⟨(468737417597/1250000000000 : ℚ),(3749899340777/10000000000000 : ℚ)⟩, ⟨(1321714079/5000000000000 : ℚ),(2643428159/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(846189629719/5000000000000 : ℚ),(1692379259439/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-303295337019/200000000000000 : ℚ), (-17/10 : ℚ), (-16431459546667/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (-6490332412083/200000000000000 : ℚ), (27/10 : ℚ), (-16030805375799/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1962217897893873/6647500000000000 : ℚ), (-13056310194727/128750000000000 : ℚ), (-37401387288151/1745000000000000 : ℚ)]
            pairSlope := ![(-41004997187847/41546875000000 : ℚ), (-433786409881/804687500000 : ℚ), (2444721581569/5453125000000 : ℚ)]
            pairLower := ![(-61/84 : ℚ), (-173/320 : ℚ), (31/640 : ℚ)]
            pairUpper := ![(-129/352 : ℚ), (-7/32 : ℚ), (19/32 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(8920451087/10000000000000 : ℚ),(557528193/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(483278221959/10000000000000 : ℚ),(12081955549/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(30047835241/2500000000000 : ℚ),(24038268193/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(371083457773/2500000000000 : ℚ),(1484333831093/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4215377587891/10000000000000 : ℚ),(1053844396973/2500000000000 : ℚ)⟩, ⟨(1900288486211/10000000000000 : ℚ),(475072121553/2500000000000 : ℚ)⟩, ⟨(704580553/2500000000000 : ℚ),(2818322213/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(665161381151/10000000000000 : ℚ),(20786293161/312500000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-109658053789/80000000000000 : ℚ), (-7/4 : ℚ), (-6396737697137/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (-464356510409/16000000000000 : ℚ), (11/4 : ℚ), (-30873619599097/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-122538035253413/415468750000000 : ℚ), (-820102239759/8240000000000 : ℚ), (-114064266339/5453125000000 : ℚ)]
            pairSlope := ![(-406084117687941/415468750000000 : ℚ), (-422420697107/804687500000 : ℚ), (595536738661/1363281250000 : ℚ)]
            pairLower := ![(-61/84 : ℚ), (-173/320 : ℚ), (31/640 : ℚ)]
            pairUpper := ![(-129/352 : ℚ), (-7/32 : ℚ), (19/32 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(3916359063/5000000000000 : ℚ),(7832718127/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114227458877/2500000000000 : ℚ),(456909835509/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(105535570547/10000000000000 : ℚ),(26383892637/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1403346345413/10000000000000 : ℚ),(701673172707/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(829696017059/2000000000000 : ℚ),(259280005331/625000000000 : ℚ)⟩, ⟨(921370594311/5000000000000 : ℚ),(1842741188623/10000000000000 : ℚ)⟩, ⟨(484484319/2000000000000 : ℚ),(605605399/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(632600278473/10000000000000 : ℚ),(316300139237/5000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 2 (-13/16 : ℚ)
    (.split 0 (15/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-114372208881129/200000000000000 : ℚ), (-17/10 : ℚ), (-15957621270127/40000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (-271943827927839/200000000000000 : ℚ), (27/10 : ℚ), (-216778518934443/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3449645623397/3195312500000 : ℚ), (-1245255349060541/3865000000000000 : ℚ), (123105750279181/1895000000000000 : ℚ)]
            pairSlope := ![(-6644958123397/3195312500000 : ℚ), (-61324063334611/60390625000000 : ℚ), (244457281461/1480468750000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-5/7 : ℚ), (-1/4 : ℚ)]
            pairUpper := ![(-999/1408 : ℚ), (-141/352 : ℚ), (251/512 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1681944248251/5000000000000 : ℚ),(3363888496503/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2346709010311/10000000000000 : ℚ),(293338626289/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2517998406739/5000000000000 : ℚ),(5035996813479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(501802127163/1250000000000 : ℚ),(802883403461/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3959128978729/10000000000000 : ℚ),(395912897873/1000000000000 : ℚ)⟩, ⟨(845719633233/10000000000000 : ℚ),(422859816617/5000000000000 : ℚ)⟩, ⟨(729558560411/5000000000000 : ℚ),(1459117120823/10000000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-46153796903967/80000000000000 : ℚ), (-7/4 : ℚ), (-31983730275417/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-21715804859067/16000000000000 : ℚ), (11/4 : ℚ), (-85977933707699/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-35237343298393/31953125000000 : ℚ), (-2490683830754053/7730000000000000 : ℚ), (235690877964411/3790000000000000 : ℚ)]
            pairSlope := ![(-67190468298393/31953125000000 : ℚ), (-243029343215659/241562500000000 : ℚ), (1187054051309/7402343750000 : ℚ)]
            pairLower := ![(-1 : ℚ), (-5/7 : ℚ), (-1/4 : ℚ)]
            pairUpper := ![(-999/1408 : ℚ), (-141/352 : ℚ), (251/512 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(3296699778853/10000000000000 : ℚ),(1648349889427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71392255079/312500000000 : ℚ),(2284552162529/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(2467705097621/5000000000000 : ℚ),(4935410195243/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977021973951/2500000000000 : ℚ),(781617579161/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(972943902309/2500000000000 : ℚ),(3891775609237/10000000000000 : ℚ)⟩, ⟨(807904887111/10000000000000 : ℚ),(100988110889/1250000000000 : ℚ)⟩, ⟨(1408024920429/10000000000000 : ℚ),(140802492043/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-3915258371041/200000000000000 : ℚ), (-17/10 : ℚ), (-56103792406437/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (-32487714118161/200000000000000 : ℚ), (27/10 : ℚ), (-173666859138297/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12606607006785203/15870000000000000 : ℚ), (-1245255349060541/3865000000000000 : ℚ), (-51191517462473/1530000000000000 : ℚ)]
            pairSlope := ![(-430746933532993/247968750000000 : ℚ), (-61324063334611/60390625000000 : ℚ), (3253104743849/5976562500000 : ℚ)]
            pairLower := ![(-13/14 : ℚ), (-5/7 : ℚ), (1/16 : ℚ)]
            pairUpper := ![(-427/704 : ℚ), (-141/352 : ℚ), (169/256 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(11515465797/1000000000000 : ℚ),(115154657971/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(412527885341/2500000000000 : ℚ),(330022308273/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(601624335521/10000000000000 : ℚ),(300812167761/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(643210589401/2000000000000 : ℚ),(1608026473503/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4093279111631/5000000000000 : ℚ),(8186558223263/10000000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2592442203353/10000000000000 : ℚ),(1296221101677/5000000000000 : ℚ)⟩, ⟨(845719633233/10000000000000 : ℚ),(422859816617/5000000000000 : ℚ)⟩, ⟨(651742724507/2000000000000 : ℚ),(407339202817/1250000000000 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-1484251003267/80000000000000 : ℚ), (-7/4 : ℚ), (-4468696284869/16000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (-12185570918763/80000000000000 : ℚ), (11/4 : ℚ), (-68431392344249/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1280900070215569/1587000000000000 : ℚ), (-2490683830754053/7730000000000000 : ℚ), (-50242765415827/1530000000000000 : ℚ)]
            pairSlope := ![(-433344034249049/247968750000000 : ℚ), (-243029343215659/241562500000000 : ℚ), (318686473303/597656250000 : ℚ)]
            pairLower := ![(-13/14 : ℚ), (-5/7 : ℚ), (1/16 : ℚ)]
            pairUpper := ![(-427/704 : ℚ), (-141/352 : ℚ), (169/256 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9974768493/62500000000 : ℚ),(1595962958881/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(34618099201/625000000000 : ℚ),(553889587217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3110517833829/10000000000000 : ℚ),(311051783383/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1631255978621/2000000000000 : ℚ),(4078139946553/5000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(632108823117/2500000000000 : ℚ),(2528435292469/10000000000000 : ℚ)⟩, ⟨(807904887111/10000000000000 : ℚ),(100988110889/1250000000000 : ℚ)⟩, ⟨(319174754553/1000000000000 : ℚ),(3191747545531/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-34752916799221/200000000000000 : ℚ), (-17/10 : ℚ), (-84255141200527/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-128455701024501/200000000000000 : ℚ), (27/10 : ℚ), (-224342823674907/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3719729777811/3875000000000 : ℚ), (-180377779194499/430000000000000 : ℚ), (7077356101397/130000000000000 : ℚ)]
          pairSlope := ![(-7594729777811/3875000000000 : ℚ), (-31141112307701/26875000000000 : ℚ), (699767362133/2031250000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-8/11 : ℚ), (-1/7 : ℚ)]
          pairUpper := ![(-57/88 : ℚ), (-85/176 : ℚ), (137/224 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2478092388249/10000000000000 : ℚ),(9912369553/40000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2378809278231/10000000000000 : ℚ),(297351159779/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1622850287/3906250000 : ℚ),(4154496734721/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2116180554171/5000000000000 : ℚ),(4232361108343/10000000000000 : ℚ)⟩, ⟨(6533491117/1250000000000 : ℚ),(52267928937/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3095700201989/10000000000000 : ℚ),(309570020199/1000000000000 : ℚ)⟩, ⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(265140384543/1000000000000 : ℚ),(2651403845431/10000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-13718227955877/80000000000000 : ℚ), (-7/4 : ℚ), (-33808467332399/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-50169519381421/80000000000000 : ℚ), (11/4 : ℚ), (-89067867909053/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1223508299999/1250000000000 : ℚ), (-181105270148173/430000000000000 : ℚ), (89281409042353/1690000000000000 : ℚ)]
          pairSlope := ![(-2473508299999/1250000000000 : ℚ), (-30956574011/26875000000 : ℚ), (17777174051161/52812500000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-8/11 : ℚ), (-1/7 : ℚ)]
          pairUpper := ![(-57/88 : ℚ), (-85/176 : ℚ), (137/224 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2414890523741/10000000000000 : ℚ),(1207445261871/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(456086539831/2000000000000 : ℚ),(570108174789/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4048539450411/10000000000000 : ℚ),(1012134862603/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(520688029011/1250000000000 : ℚ),(4165504232089/10000000000000 : ℚ)⟩, ⟨(5927757149/1250000000000 : ℚ),(47422057193/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(151460194091/500000000000 : ℚ),(3029203881821/10000000000000 : ℚ)⟩, ⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(517403670043/2000000000000 : ℚ),(323377293777/1250000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (15/16 : ℚ)
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-11916717773779/200000000000000 : ℚ), (-17/10 : ℚ), (-27969797671449/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-65475638515089/200000000000000 : ℚ), (27/10 : ℚ), (-4481651498229/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-286251074543623/655000000000000 : ℚ), (-466463954769871/3670000000000000 : ℚ), (67549326117531/1060000000000000 : ℚ)]
          pairSlope := ![(-50781443482979/40937500000000 : ℚ), (-136599941285423/229375000000000 : ℚ), (3705818283393/8281250000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-31/56 : ℚ), (-17/128 : ℚ)]
          pairUpper := ![(-155/352 : ℚ), (-45/176 : ℚ), (89/128 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(411320553991/5000000000000 : ℚ),(822641107983/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(1212511824353/10000000000000 : ℚ),(606255912177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2074838656587/10000000000000 : ℚ),(518709664147/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(25320886903/125000000000 : ℚ),(2025670952241/10000000000000 : ℚ)⟩, ⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(546009750139/5000000000000 : ℚ),(1092019500279/10000000000000 : ℚ)⟩, ⟨(251645740741/10000000000000 : ℚ),(125822870371/5000000000000 : ℚ)⟩, ⟨(3748746729617/10000000000000 : ℚ),(1874373364809/5000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-4611639605647/80000000000000 : ℚ), (-7/4 : ℚ), (-10996380202231/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-25070226118641/80000000000000 : ℚ), (11/4 : ℚ), (-43583119844363/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-575912656776323/1310000000000000 : ℚ), (-57398260945067/458750000000000 : ℚ), (33017509598007/530000000000000 : ℚ)]
          pairSlope := ![(-50615554051447/40937500000000 : ℚ), (-133332780079499/229375000000000 : ℚ), (45530518507/103515625000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-31/56 : ℚ), (-17/128 : ℚ)]
          pairUpper := ![(-155/352 : ℚ), (-45/176 : ℚ), (89/128 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(785455728729/10000000000000 : ℚ),(78545572873/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(227911146533/2000000000000 : ℚ),(569777866333/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3869240043/19531250000 : ℚ),(1981050902017/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1966652297393/10000000000000 : ℚ),(983326148697/5000000000000 : ℚ)⟩, ⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1048141327851/10000000000000 : ℚ),(262035331963/2500000000000 : ℚ)⟩, ⟨(117528875453/5000000000000 : ℚ),(235057750907/10000000000000 : ℚ)⟩, ⟨(1840624108329/5000000000000 : ℚ),(3681248216659/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-11916717773779/200000000000000 : ℚ), (-17/10 : ℚ), (-7385379506729/40000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-65475638515089/200000000000000 : ℚ), (27/10 : ℚ), (-133458152027283/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-8919499340933/18437500000000 : ℚ), (-74674345359853/415000000000000 : ℚ), (101470125859/6160000000000 : ℚ)]
          pairSlope := ![(-1495736361273/1152343750000 : ℚ), (-4523074997463/6484375000000 : ℚ), (786778132523/1718750000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-199/352 : ℚ), (-1/28 : ℚ)]
          pairUpper := ![(-21/44 : ℚ), (-29/88 : ℚ), (73/112 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(1212511824353/10000000000000 : ℚ),(606255912177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2144065827013/10000000000000 : ℚ),(1072032913507/5000000000000 : ℚ)⟩, ⟨(123786509/1000000000000 : ℚ),(1237865091/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1357281311391/10000000000000 : ℚ),(42415040981/312500000000 : ℚ)⟩, ⟨(499311282481/10000000000000 : ℚ),(249655641241/5000000000000 : ℚ)⟩, ⟨(1574175197591/5000000000000 : ℚ),(3148350395183/10000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-4611639605647/80000000000000 : ℚ), (-7/4 : ℚ), (-14592764297647/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-25070226118641/80000000000000 : ℚ), (11/4 : ℚ), (-417454976631/640000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-287518451456871/590000000000000 : ℚ), (-14772111698903/83000000000000 : ℚ), (3100809395427/192500000000000 : ℚ)]
          pairSlope := ![(-23878546772157/18437500000000 : ℚ), (-8862892415663/12968750000000 : ℚ), (3080637526017/6875000000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-199/352 : ℚ), (-1/28 : ℚ)]
          pairUpper := ![(-21/44 : ℚ), (-29/88 : ℚ), (73/112 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(227911146533/2000000000000 : ℚ),(569777866333/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2083788493487/10000000000000 : ℚ),(130236780843/625000000000 : ℚ)⟩, ⟨(1047889319/10000000000000 : ℚ),(26197233/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(654000686977/5000000000000 : ℚ),(261600274791/2000000000000 : ℚ)⟩, ⟨(472353508821/10000000000000 : ℚ),(236176754411/5000000000000 : ℚ)⟩, ⟨(385210676917/1250000000000 : ℚ),(3081685415337/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (7/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (7/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (1/2 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/2 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (-13/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-11486897162591/200000000000000 : ℚ), (-17/10 : ℚ), (-16655972779009/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (63978592415409/200000000000000 : ℚ), (27/10 : ℚ), (-80841859607313/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1231311138729053/2415000000000000 : ℚ), (-3849364104764111/28330000000000000 : ℚ), (-652915579944627/1165000000000000 : ℚ)]
          pairSlope := ![(-2562982449943/1886718750000 : ℚ), (-293042769564237/442656250000000 : ℚ), (5201256157113/3640625000000 : ℚ)]
          pairLower := ![(-17/20 : ℚ), (-13/21 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(-121/256 : ℚ), (-83/352 : ℚ), (553/640 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(244940776161/5000000000000 : ℚ),(489881552323/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1184788748433/10000000000000 : ℚ),(592394374217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1497071474209/10000000000000 : ℚ),(149707147421/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6448090131713/10000000000000 : ℚ),(3224045065857/5000000000000 : ℚ)⟩, ⟨(17121230447/62500000000 : ℚ),(2739396871521/10000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1322125231827/10000000000000 : ℚ),(330531307957/2500000000000 : ℚ)⟩, ⟨(101115017733/5000000000000 : ℚ),(202230035467/10000000000000 : ℚ)⟩, ⟨(3370093336897/5000000000000 : ℚ),(1348037334759/2000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-4442280689879/80000000000000 : ℚ), (-7/4 : ℚ), (-6485770074487/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (979214279659/3200000000000 : ℚ), (11/4 : ℚ), (-31146384709363/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-103497998970451/201250000000000 : ℚ), (-118772707124547/885312500000000 : ℚ), (-659560388053819/1165000000000000 : ℚ)]
          pairSlope := ![(-170746764213/125781250000 : ℚ), (-287173988797773/442656250000000 : ℚ), (5204616713601/3640625000000 : ℚ)]
          pairLower := ![(-17/20 : ℚ), (-13/21 : ℚ), (1/2 : ℚ)]
          pairUpper := ![(-121/256 : ℚ), (-83/352 : ℚ), (553/640 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(463269291033/10000000000000 : ℚ),(231634645517/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(278185874903/2500000000000 : ℚ),(1112743499613/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(353936189879/2500000000000 : ℚ),(1415744759517/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6395905607911/10000000000000 : ℚ),(799488200989/1250000000000 : ℚ)⟩, ⟨(2674491108063/10000000000000 : ℚ),(83577847127/312500000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1273502681521/10000000000000 : ℚ),(636751340761/5000000000000 : ℚ)⟩, ⟨(188136226697/10000000000000 : ℚ),(94068113349/5000000000000 : ℚ)⟩, ⟨(3345562803677/5000000000000 : ℚ),(1338225121471/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-163051373441549/200000000000000 : ℚ), (-17/10 : ℚ), (-8561410701427/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (339973180460829/200000000000000 : ℚ), (27/10 : ℚ), (-53168915055807/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-421376496263577/1330000000000000 : ℚ), (-3849364104764111/28330000000000000 : ℚ), (-725244701001/625000000000 : ℚ)]
          pairSlope := ![(-4393824429307/4156250000000 : ℚ), (-293042769564237/442656250000000 : ℚ), (1350244701001/625000000000 : ℚ)]
          pairLower := ![(-31/40 : ℚ), (-13/21 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(-23/64 : ℚ), (-83/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251806197099/10000000000000 : ℚ),(2518061971/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(6295799638163/10000000000000 : ℚ),(1573949909541/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98460953807/1000000000000 : ℚ),(984609538071/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2512375797761/5000000000000 : ℚ),(5024751595523/10000000000000 : ℚ)⟩, ⟨(17121230447/62500000000 : ℚ),(2739396871521/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(101115017733/5000000000000 : ℚ),(202230035467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-3292945694427/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (-20233771357547/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12053253793467/38000000000000 : ℚ), (-118772707124547/885312500000000 : ℚ), (-2966658100119/2500000000000 : ℚ)]
          pairSlope := ![(-311547455867/296875000000 : ℚ), (-287173988797773/442656250000000 : ℚ), (5466658100119/2500000000000 : ℚ)]
          pairLower := ![(-31/40 : ℚ), (-13/21 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(-23/64 : ℚ), (-83/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(235210406743/10000000000000 : ℚ),(29401300843/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57482304993/625000000000 : ℚ),(919716879889/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2480559714281/5000000000000 : ℚ),(4961119428563/10000000000000 : ℚ)⟩, ⟨(2674491108063/10000000000000 : ℚ),(83577847127/312500000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(188136226697/10000000000000 : ℚ),(94068113349/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (13/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-2645009468107/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-1015154909217/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-313816449763481/1415000000000000 : ℚ), (-64975518308937/2213000000000000 : ℚ), (-136254134896861/212000000000000 : ℚ)]
            pairSlope := ![(-115625250367/138183593750 : ℚ), (-203802990561973/691562500000000 : ℚ), (5080289331511/3312500000000 : ℚ)]
            pairLower := ![(-407/608 : ℚ), (-17/41 : ℚ), (35/64 : ℚ)]
            pairUpper := ![(-41/128 : ℚ), (-19/176 : ℚ), (281/320 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77794396119/10000000000000 : ℚ),(1944859903/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(469979124637/10000000000000 : ℚ),(234989562319/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(676698535413/2000000000000 : ℚ),(1691746338533/5000000000000 : ℚ)⟩, ⟨(928315655373/10000000000000 : ℚ),(464157827687/5000000000000 : ℚ)⟩, ⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(24532992127/10000000000000 : ℚ),(191664001/78125000000 : ℚ)⟩, ⟨(704047761953/1000000000000 : ℚ),(7040477619531/10000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-199090176941/16000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-9450281302187/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3307753945637/15000000000000 : ℚ), (-313172659146921/11065000000000000 : ℚ), (-689663616393347/1060000000000000 : ℚ)]
            pairSlope := ![(-38663635933/46875000000 : ℚ), (-97685530731767/345781250000000 : ℚ), (1018590985511/662500000000 : ℚ)]
            pairLower := ![(-407/608 : ℚ), (-17/41 : ℚ), (35/64 : ℚ)]
            pairUpper := ![(-41/128 : ℚ), (-19/176 : ℚ), (281/320 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3555181731/500000000000 : ℚ),(71103634621/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26847390063/625000000000 : ℚ),(429558241009/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3316269237901/10000000000000 : ℚ),(1658134618951/5000000000000 : ℚ)⟩, ⟨(888339406677/10000000000000 : ℚ),(444169703339/5000000000000 : ℚ)⟩, ⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(21948890209/10000000000000 : ℚ),(2194889021/1000000000000 : ℚ)⟩, ⟨(6994874700467/10000000000000 : ℚ),(1748718675117/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-658892458293/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-10578397703553/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-135807957087217/1152500000000000 : ℚ), (-64975518308937/2213000000000000 : ℚ), (-171058064423/141601562500 : ℚ)]
            pairSlope := ![(-22120095738287/36015625000000 : ℚ), (-203802990561973/691562500000000 : ℚ), (312659626923/141601562500 : ℚ)]
            pairLower := ![(-727/1216 : ℚ), (-17/41 : ℚ), (99/128 : ℚ)]
            pairUpper := ![(-7/32 : ℚ), (-19/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4844797487/2500000000000 : ℚ),(19379189949/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(195896253769/10000000000000 : ℚ),(19589625377/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2493573977033/10000000000000 : ℚ),(1246786988517/5000000000000 : ℚ)⟩, ⟨(928315655373/10000000000000 : ℚ),(464157827687/5000000000000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(24532992127/10000000000000 : ℚ),(191664001/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-241673554511/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-3838966179433/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-535175048044673/4610000000000000 : ℚ), (-313172659146921/11065000000000000 : ℚ), (-2800713278353/2265625000000 : ℚ)]
            pairSlope := ![(-10816695902403/18007812500000 : ℚ), (-97685530731767/345781250000000 : ℚ), (5066338278353/2265625000000 : ℚ)]
            pairLower := ![(-727/1216 : ℚ), (-17/41 : ℚ), (99/128 : ℚ)]
            pairUpper := ![(-7/32 : ℚ), (-19/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17262396749/10000000000000 : ℚ),(69049587/40000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(174498462701/10000000000000 : ℚ),(87249231351/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1215128768771/5000000000000 : ℚ),(2430257537543/10000000000000 : ℚ)⟩, ⟨(888339406677/10000000000000 : ℚ),(444169703339/5000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(21948890209/10000000000000 : ℚ),(2194889021/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-1253339781383/40000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-43685658802539/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10810068523163053/41865000000000000 : ℚ), (-172062207688793/2637500000000000 : ℚ), (-7669614784133/12200000000000 : ℚ)]
            pairSlope := ![(-23452701696919/26165625000000 : ℚ), (-136468248628173/329687500000000 : ℚ), (7186460353941/4765625000000 : ℚ)]
            pairLower := ![(-433/640 : ℚ), (-157/336 : ℚ), (35/64 : ℚ)]
            pairUpper := ![(-469/1312 : ℚ), (-2/11 : ℚ), (83/96 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(184314673731/10000000000000 : ℚ),(46078668433/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101124210191/1250000000000 : ℚ),(808993681529/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(870505258793/2500000000000 : ℚ),(3482021035173/10000000000000 : ℚ)⟩, ⟨(1281778588281/10000000000000 : ℚ),(640889294141/5000000000000 : ℚ)⟩, ⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(621935462377/10000000000000 : ℚ),(310967731189/5000000000000 : ℚ)⟩, ⟨(20047062023/2000000000000 : ℚ),(25058827529/2500000000000 : ℚ)⟩, ⟨(6751161857313/10000000000000 : ℚ),(3375580928657/5000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-2396451734793/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-3305814994867/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-287223871270713/1116400000000000 : ℚ), (-335119668027933/5275000000000000 : ℚ), (-194007357722891/305000000000000 : ℚ)]
            pairSlope := ![(-38593297702401/43609375000000 : ℚ), (-131887825455309/329687500000000 : ℚ), (2880181837677/1906250000000 : ℚ)]
            pairLower := ![(-433/640 : ℚ), (-157/336 : ℚ), (35/64 : ℚ)]
            pairUpper := ![(-469/1312 : ℚ), (-2/11 : ℚ), (83/96 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21396890489/1250000000000 : ℚ),(171175123913/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(375660794871/5000000000000 : ℚ),(751321589743/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3414654648287/10000000000000 : ℚ),(106707957759/312500000000 : ℚ)⟩, ⟨(1233931443727/10000000000000 : ℚ),(77120715233/625000000000 : ℚ)⟩, ⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(147688704101/2500000000000 : ℚ),(118150963281/2000000000000 : ℚ)⟩, ⟨(92045509049/10000000000000 : ℚ),(1840910181/200000000000 : ℚ)⟩, ⟨(6702222835707/10000000000000 : ℚ),(1675555708927/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-2645009468107/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-1015154909217/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-288376942712747/1860312500000000 : ℚ), (-172062207688793/2637500000000000 : ℚ), (-171058064423/141601562500 : ℚ)]
            pairSlope := ![(-1591962572343/2325390625000 : ℚ), (-136468248628173/329687500000000 : ℚ), (312659626923/141601562500 : ℚ)]
            pairLower := ![(-779/1280 : ℚ), (-157/336 : ℚ), (99/128 : ℚ)]
            pairUpper := ![(-11/41 : ℚ), (-2/11 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77794396119/10000000000000 : ℚ),(1944859903/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(469979124637/10000000000000 : ℚ),(234989562319/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2616279978211/10000000000000 : ℚ),(654069994553/2500000000000 : ℚ)⟩, ⟨(1281778588281/10000000000000 : ℚ),(640889294141/5000000000000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(286578652831/10000000000000 : ℚ),(8955582901/312500000000 : ℚ)⟩, ⟨(20047062023/2000000000000 : ℚ),(25058827529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-199090176941/16000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-9450281302187/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-27363516846038123/178590000000000000 : ℚ), (-335119668027933/5275000000000000 : ℚ), (-2800713278353/2265625000000 : ℚ)]
            pairSlope := ![(-93635141939053/139523437500000 : ℚ), (-131887825455309/329687500000000 : ℚ), (5066338278353/2265625000000 : ℚ)]
            pairLower := ![(-779/1280 : ℚ), (-157/336 : ℚ), (99/128 : ℚ)]
            pairUpper := ![(-11/41 : ℚ), (-2/11 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3555181731/500000000000 : ℚ),(71103634621/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26847390063/625000000000 : ℚ),(429558241009/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(510423413679/2000000000000 : ℚ),(638029267099/2500000000000 : ℚ)⟩, ⟨(1233931443727/10000000000000 : ℚ),(77120715233/625000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(134166559331/5000000000000 : ℚ),(268333118663/10000000000000 : ℚ)⟩, ⟨(92045509049/10000000000000 : ℚ),(1840910181/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-11486897162591/200000000000000 : ℚ), (-17/10 : ℚ), (-23227095256959/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (63978592415409/200000000000000 : ℚ), (27/10 : ℚ), (-99671384395989/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2297434291831011/6350500000000000 : ℚ), (-148835160778753/545000000000000 : ℚ), (-255905566423723/1010000000000000 : ℚ)]
          pairSlope := ![(-1136255246830011/992265625000000 : ℚ), (-318644680587/340625000000 : ℚ), (4609985511007/4734375000000 : ℚ)]
          pairLower := ![(-17/21 : ℚ), (-7/10 : ℚ), (3/10 : ℚ)]
          pairUpper := ![(-535/1408 : ℚ), (-23/64 : ℚ), (99/128 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(683149860497/10000000000000 : ℚ),(341574930249/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1184788748433/10000000000000 : ℚ),(592394374217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1845766377703/10000000000000 : ℚ),(230720797213/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1130446432439/2000000000000 : ℚ),(1413058040549/2500000000000 : ℚ)⟩, ⟨(763474794417/2000000000000 : ℚ),(1908686986043/5000000000000 : ℚ)⟩, ⟨(24216278639/625000000000 : ℚ),(15498418329/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(366689139907/5000000000000 : ℚ),(146675655963/2000000000000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-4442280689879/80000000000000 : ℚ), (-7/4 : ℚ), (-9100410489027/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (979214279659/3200000000000 : ℚ), (11/4 : ℚ), (-38638154447101/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-368883068722671/1016080000000000 : ℚ), (-59392098758031/218000000000000 : ℚ), (-127779191644369/505000000000000 : ℚ)]
          pairSlope := ![(-28263358988403/24806640625000 : ℚ), (-196902768397/212890625000 : ℚ), (1522945893283/1578125000000 : ℚ)]
          pairLower := ![(-17/21 : ℚ), (-7/10 : ℚ), (3/10 : ℚ)]
          pairUpper := ![(-535/1408 : ℚ), (-23/64 : ℚ), (99/128 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(650029320643/10000000000000 : ℚ),(162507330161/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(278185874903/2500000000000 : ℚ),(1112743499613/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(351255949519/2000000000000 : ℚ),(439069936899/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(349551757959/625000000000 : ℚ),(1118565625469/2000000000000 : ℚ)⟩, ⟨(468737417597/1250000000000 : ℚ),(3749899340777/10000000000000 : ℚ)⟩, ⟨(364824041797/10000000000000 : ℚ),(182412020899/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(87342498853/1250000000000 : ℚ),(27949599633/400000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-1368185693003/40000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-46164996387513/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-8560809148502431/59530000000000000 : ℚ), (-13056310194727/128750000000000 : ℚ), (-155076018517429/460000000000000 : ℚ)]
          pairSlope := ![(-128895840326253/186031250000000 : ℚ), (-433786409881/804687500000 : ℚ), (1585313660393/1437500000000 : ℚ)]
          pairLower := ![(-215/336 : ℚ), (-173/320 : ℚ), (117/320 : ℚ)]
          pairUpper := ![(-167/704 : ℚ), (-7/32 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201203778381/10000000000000 : ℚ),(100601889191/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(854907340509/10000000000000 : ℚ),(85490734051/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(748872359843/2500000000000 : ℚ),(2995489439373/10000000000000 : ℚ)⟩, ⟨(1900288486211/10000000000000 : ℚ),(475072121553/2500000000000 : ℚ)⟩, ⟨(660993038011/10000000000000 : ℚ),(165248259503/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(205536185557/10000000000000 : ℚ),(102768092779/5000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-2620293997633/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-17495549252643/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4231928582139119/29765000000000000 : ℚ), (-820102239759/8240000000000 : ℚ), (-77723869269877/230000000000000 : ℚ)]
          pairSlope := ![(-632498937525609/930156250000000 : ℚ), (-422420697107/804687500000 : ℚ), (1181805305453/1078125000000 : ℚ)]
          pairLower := ![(-215/336 : ℚ), (-173/320 : ℚ), (117/320 : ℚ)]
          pairUpper := ![(-167/704 : ℚ), (-7/32 : ℚ), (51/64 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46790964243/2500000000000 : ℚ),(187163856973/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198813059689/2500000000000 : ℚ),(795252238757/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2929360033133/10000000000000 : ℚ),(1464680016567/5000000000000 : ℚ)⟩, ⟨(921370594311/5000000000000 : ℚ),(1842741188623/10000000000000 : ℚ)⟩, ⟨(314281403379/5000000000000 : ℚ),(628562806759/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(95634697247/5000000000000 : ℚ),(38253878899/2000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (13/16 : ℚ)
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-163051373441549/200000000000000 : ℚ), (-17/10 : ℚ), (-6851663518867/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (339973180460829/200000000000000 : ℚ), (27/10 : ℚ), (-46210595984757/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9618021203853507/62770000000000000 : ℚ), (-1043601978654419/3950000000000000 : ℚ), (-674976914351/700000000000 : ℚ)]
            pairSlope := ![(-721455484947461/980781250000000 : ℚ), (-56209487361293/61718750000000 : ℚ), (1374976914351/700000000000 : ℚ)]
            pairLower := ![(-55/82 : ℚ), (-13/19 : ℚ), (13/20 : ℚ)]
            pairUpper := ![(-83/352 : ℚ), (-23/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201519515259/10000000000000 : ℚ),(10075975763/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(6295799638163/10000000000000 : ℚ),(1573949909541/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(171150355499/2000000000000 : ℚ),(106968972187/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(425198646311/1250000000000 : ℚ),(3401589170489/10000000000000 : ℚ)⟩, ⟨(1794660618931/5000000000000 : ℚ),(3589321237863/10000000000000 : ℚ)⟩, ⟨(781278857061/2500000000000 : ℚ),(625023085649/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(101115017733/5000000000000 : ℚ),(202230035467/10000000000000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-2624482072503/80000000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (-17513339058787/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-9525585182601871/62770000000000000 : ℚ), (-1040305258179641/3950000000000000 : ℚ), (-688295428113/700000000000 : ℚ)]
            pairSlope := ![(-1418935892210089/1961562500000000 : ℚ), (-13881413059973/15429687500000 : ℚ), (1388295428113/700000000000 : ℚ)]
            pairLower := ![(-55/82 : ℚ), (-13/19 : ℚ), (13/20 : ℚ)]
            pairUpper := ![(-83/352 : ℚ), (-23/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187463005177/10000000000000 : ℚ),(93731502589/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(199015216577/2500000000000 : ℚ),(796060866309/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(833583886059/2500000000000 : ℚ),(3334335544237/10000000000000 : ℚ)⟩, ⟨(880464448973/2500000000000 : ℚ),(3521857795893/10000000000000 : ℚ)⟩, ⟨(1529261429717/5000000000000 : ℚ),(611704571887/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(188136226697/10000000000000 : ℚ),(94068113349/5000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-965517935043/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-13455637817859/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-63226354625013/1542500000000000 : ℚ), (-182234958287979/1870000000000000 : ℚ), (-1629285525733/1585937500000 : ℚ)]
            pairSlope := ![(-737116255268327/1831718750000000 : ℚ), (-6089047731961/11687500000000 : ℚ), (3215223025733/1585937500000 : ℚ)]
            pairLower := ![(-1349/2624 : ℚ), (-10/19 : ℚ), (437/640 : ℚ)]
            pairUpper := ![(-19/176 : ℚ), (-7/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28397586323/10000000000000 : ℚ),(7099396581/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62294619527/2500000000000 : ℚ),(249178478109/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(414734276451/2500000000000 : ℚ),(331787421161/2000000000000 : ℚ)⟩, ⟨(883761914391/5000000000000 : ℚ),(1767523828783/10000000000000 : ℚ)⟩, ⟨(3569553948533/10000000000000 : ℚ),(1784776974267/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(24532992127/10000000000000 : ℚ),(191664001/78125000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-356654747243/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-4917810102579/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-123010866362077/3085000000000000 : ℚ), (-22334673000551/233750000000000 : ℚ), (-3326021126791/3171875000000 : ℚ)]
            pairSlope := ![(-713801544455241/1831718750000000 : ℚ), (-29614186405839/58437500000000 : ℚ), (6497896126791/3171875000000 : ℚ)]
            pairLower := ![(-1349/2624 : ℚ), (-10/19 : ℚ), (437/640 : ℚ)]
            pairUpper := ![(-19/176 : ℚ), (-7/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25475339087/10000000000000 : ℚ),(1592208693/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55884205711/2500000000000 : ℚ),(44707364569/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3209314829/20000000000 : ℚ),(1604657414501/10000000000000 : ℚ)⟩, ⟨(68467991599/400000000000 : ℚ),(213962473747/1250000000000 : ℚ)⟩, ⟨(437762984151/1250000000000 : ℚ),(3502103873209/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21948890209/10000000000000 : ℚ),(2194889021/1000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (-13/16 : ℚ)
        (.cell
          { offset := ![(-260644502897461/200000000000000 : ℚ), (-163051373441549/200000000000000 : ℚ), (-17/10 : ℚ), (-13724942888417/200000000000000 : ℚ)]
            slope := ![(-456788743414569/200000000000000 : ℚ), (339973180460829/200000000000000 : ℚ), (27/10 : ℚ), (-71566531689627/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-73789299805297/305000000000000 : ℚ), (-63754497027047/195000000000000 : ℚ), (-1992272114743/2000000000000 : ℚ)]
            pairSlope := ![(-68861292593093/76250000000000 : ℚ), (-4935474624383/4875000000000 : ℚ), (3992272114743/2000000000000 : ℚ)]
            pairLower := ![(-5/7 : ℚ), (-7/10 : ℚ), (2/3 : ℚ)]
            pairUpper := ![(-7/22 : ℚ), (-17/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201837395417/5000000000000 : ℚ),(80734958167/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(6295799638163/10000000000000 : ℚ),(1573949909541/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(828316339/6250000000 : ℚ),(1325306142401/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(763474794417/2000000000000 : ℚ),(1908686986043/5000000000000 : ℚ)⟩, ⟨(1673106571047/5000000000000 : ℚ),(669242628419/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(454175256169/10000000000000 : ℚ),(45417525617/1000000000000 : ℚ)⟩, ⟨(928315655373/10000000000000 : ℚ),(464157827687/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-8520506619/128000000000 : ℚ)]
            slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (-5494835029321/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-147063246618761/610000000000000 : ℚ), (-23908092388469/73125000000000 : ℚ), (-10162827380441/10000000000000 : ℚ)]
            pairSlope := ![(-136106314457113/152500000000000 : ℚ), (-117323957298059/117000000000000 : ℚ), (20162827380441/10000000000000 : ℚ)]
            pairLower := ![(-5/7 : ℚ), (-7/10 : ℚ), (2/3 : ℚ)]
            pairUpper := ![(-7/22 : ℚ), (-17/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15215190391/400000000000 : ℚ),(11886867493/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1248826143027/10000000000000 : ℚ),(312206535757/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(468737417597/1250000000000 : ℚ),(3749899340777/10000000000000 : ℚ)⟩, ⟨(819764384963/2500000000000 : ℚ),(3279057539853/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21445058837/500000000000 : ℚ),(428901176741/10000000000000 : ℚ)⟩, ⟨(888339406677/10000000000000 : ℚ),(444169703339/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-3134422173701/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-5648395258773/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-48173726475359/572500000000000 : ℚ), (-145509783966527/1116562500000000 : ℚ), (-1915434284263/1812500000000 : ℚ)]
            pairSlope := ![(-1186068355549/2290000000000 : ℚ), (-3308105158429/5582812500000 : ℚ), (3727934284263/1812500000000 : ℚ)]
            pairLower := ![(-31/56 : ℚ), (-173/320 : ℚ), (67/96 : ℚ)]
            pairUpper := ![(-2/11 : ℚ), (-11/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4609444373/500000000000 : ℚ),(92188887461/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(522999560997/10000000000000 : ℚ),(261499780499/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(25320886903/125000000000 : ℚ),(2025670952241/10000000000000 : ℚ)⟩, ⟨(1900288486211/10000000000000 : ℚ),(475072121553/2500000000000 : ℚ)⟩, ⟨(1893388096447/5000000000000 : ℚ),(757355238579/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(20047062023/2000000000000 : ℚ),(25058827529/2500000000000 : ℚ)⟩, ⟨(286578652831/10000000000000 : ℚ),(8955582901/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-236671229947/16000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-10549524076333/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-94438769361039/1145000000000000 : ℚ), (-4583162173276301/35730000000000000 : ℚ), (-1955927160577/1812500000000 : ℚ)]
            pairSlope := ![(-18043090337811/35781250000000 : ℚ), (-1613768271709/2791406250000 : ℚ), (3768427160577/1812500000000 : ℚ)]
            pairLower := ![(-31/56 : ℚ), (-173/320 : ℚ), (67/96 : ℚ)]
            pairUpper := ![(-2/11 : ℚ), (-11/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16905087853/2000000000000 : ℚ),(42262719633/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(479523821651/10000000000000 : ℚ),(119880955413/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1966652297393/10000000000000 : ℚ),(983326148697/5000000000000 : ℚ)⟩, ⟨(921370594311/5000000000000 : ℚ),(1842741188623/10000000000000 : ℚ)⟩, ⟨(464911008213/1250000000000 : ℚ),(743857613141/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(92045509049/10000000000000 : ℚ),(1840910181/200000000000 : ℚ)⟩, ⟨(134166559331/5000000000000 : ℚ),(268333118663/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (15/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (15/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (-13/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-11486897162591/200000000000000 : ℚ), (-17/10 : ℚ), (-7483272090863/40000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (63978592415409/200000000000000 : ℚ), (27/10 : ℚ), (-134569234570761/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-608795670433367/1089062500000000 : ℚ), (-1245255349060541/3865000000000000 : ℚ), (-860444327132733/2330000000000000 : ℚ)]
          pairSlope := ![(-193532519380123/136132812500000 : ℚ), (-61324063334611/60390625000000 : ℚ), (534037397321/455078125000 : ℚ)]
          pairLower := ![(-6/7 : ℚ), (-5/7 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(-709/1408 : ℚ), (-141/352 : ℚ), (425/512 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1100481189831/10000000000000 : ℚ),(137560148729/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1184788748433/10000000000000 : ℚ),(592394374217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2492022862421/10000000000000 : ℚ),(1246011431211/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1319087678547/2000000000000 : ℚ),(206107449773/312500000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1568619707537/10000000000000 : ℚ),(784309853769/5000000000000 : ℚ)⟩, ⟨(845719633233/10000000000000 : ℚ),(422859816617/5000000000000 : ℚ)⟩, ⟨(1512032844937/2500000000000 : ℚ),(6048131379749/10000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-4442280689879/80000000000000 : ℚ), (-7/4 : ℚ), (-2957959239219/16000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (979214279659/3200000000000 : ℚ), (11/4 : ℚ), (-52629135133817/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-9838505257961323/17425000000000000 : ℚ), (-2490683830754053/7730000000000000 : ℚ), (-216019236227789/582500000000000 : ℚ)]
          pairSlope := ![(-387238868244459/272265625000000 : ℚ), (-243029343215659/241562500000000 : ℚ), (5318188651233/4550781250000 : ℚ)]
          pairLower := ![(-6/7 : ℚ), (-5/7 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(-709/1408 : ℚ), (-141/352 : ℚ), (425/512 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(211282802801/2000000000000 : ℚ),(528207007003/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(278185874903/2500000000000 : ℚ),(1112743499613/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2392233415173/10000000000000 : ℚ),(1196116707587/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6544799229361/10000000000000 : ℚ),(3272399614681/5000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(757861509197/5000000000000 : ℚ),(303144603679/2000000000000 : ℚ)⟩, ⟨(807904887111/10000000000000 : ℚ),(100988110889/1250000000000 : ℚ)⟩, ⟨(1498018489123/2500000000000 : ℚ),(5992073956493/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-163051373441549/200000000000000 : ℚ), (-17/10 : ℚ), (-23227095256959/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (339973180460829/200000000000000 : ℚ), (27/10 : ℚ), (-99671384395989/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-28075364726857/75920000000000 : ℚ), (-1245255349060541/3865000000000000 : ℚ), (-809723999331/781250000000 : ℚ)]
          pairSlope := ![(-336397828019561/296562500000000 : ℚ), (-61324063334611/60390625000000 : ℚ), (1590973999331/781250000000 : ℚ)]
          pairLower := ![(-11/14 : ℚ), (-5/7 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(-141/352 : ℚ), (-141/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(683149860497/10000000000000 : ℚ),(341574930249/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(6295799638163/10000000000000 : ℚ),(1573949909541/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1845766377703/10000000000000 : ℚ),(230720797213/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(845719633233/10000000000000 : ℚ),(422859816617/5000000000000 : ℚ)⟩, ⟨(845719633233/10000000000000 : ℚ),(422859816617/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-9100410489027/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (-38638154447101/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3520942756511897/9490000000000000 : ℚ), (-2490683830754053/7730000000000000 : ℚ), (-3306383066899/3125000000000 : ℚ)]
          pairSlope := ![(-66899417642827/59312500000000 : ℚ), (-243029343215659/241562500000000 : ℚ), (6431383066899/3125000000000 : ℚ)]
          pairLower := ![(-11/14 : ℚ), (-5/7 : ℚ), (11/16 : ℚ)]
          pairUpper := ![(-141/352 : ℚ), (-141/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(650029320643/10000000000000 : ℚ),(162507330161/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(351255949519/2000000000000 : ℚ),(439069936899/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(807904887111/10000000000000 : ℚ),(100988110889/1250000000000 : ℚ)⟩, ⟨(807904887111/10000000000000 : ℚ),(100988110889/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (1/2 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-12036665565769/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-65889823106007/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14970220691/50781250000 : ℚ), (-2281239694906423/19810000000000000 : ℚ), (-3361905642011/5500000000000 : ℚ)]
            pairSlope := ![(-3878317331063/4062500000000 : ℚ), (-135898884357687/247625000000000 : ℚ), (2220004600211/1503906250000 : ℚ)]
            pairLower := ![(-153/224 : ℚ), (-89/172 : ℚ), (35/64 : ℚ)]
            pairUpper := ![(-11/28 : ℚ), (-45/176 : ℚ), (217/256 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(177009787731/5000000000000 : ℚ),(354019575463/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122018190937/1000000000000 : ℚ),(1220181909371/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(893176365027/2500000000000 : ℚ),(3572705460109/10000000000000 : ℚ)⟩, ⟨(105513062521/625000000000 : ℚ),(1688209000337/10000000000000 : ℚ)⟩, ⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(802478795063/10000000000000 : ℚ),(100309849383/1250000000000 : ℚ)⟩, ⟨(251645740741/10000000000000 : ℚ),(125822870371/5000000000000 : ℚ)⟩, ⟨(6400197488441/10000000000000 : ℚ),(3200098744221/5000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-4658922084317/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-25233494425931/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-95643398882169/325000000000000 : ℚ), (-2240337442551763/19810000000000000 : ℚ), (-67990970506197/110000000000000 : ℚ)]
            pairSlope := ![(-4793950577073/5078125000000 : ℚ), (-330731725756487/619062500000000 : ℚ), (158771585729/107421875000 : ℚ)]
            pairLower := ![(-153/224 : ℚ), (-89/172 : ℚ), (35/64 : ℚ)]
            pairUpper := ![(-11/28 : ℚ), (-45/176 : ℚ), (217/256 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(166390074439/5000000000000 : ℚ),(332780148879/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7168606371/62500000000 : ℚ),(1146977019361/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3505253118281/10000000000000 : ℚ),(1752626559141/5000000000000 : ℚ)⟩, ⟨(204187570743/1250000000000 : ℚ),(326700113189/2000000000000 : ℚ)⟩, ⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(117528875453/5000000000000 : ℚ),(235057750907/10000000000000 : ℚ)⟩, ⟨(1586881043331/2500000000000 : ℚ),(253900966933/400000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-6590947082513/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-45095524495947/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-31556876814433/162800000000000 : ℚ), (-2281239694906423/19810000000000000 : ℚ), (-171058064423/141601562500 : ℚ)]
            pairSlope := ![(-12005138771451/15898437500000 : ℚ), (-135898884357687/247625000000000 : ℚ), (312659626923/141601562500 : ℚ)]
            pairLower := ![(-277/448 : ℚ), (-89/172 : ℚ), (99/128 : ℚ)]
            pairUpper := ![(-53/168 : ℚ), (-45/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96925692389/5000000000000 : ℚ),(193851384779/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20877557637/250000000000 : ℚ),(835102305481/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(682629020379/2500000000000 : ℚ),(2730516081517/10000000000000 : ℚ)⟩, ⟨(105513062521/625000000000 : ℚ),(1688209000337/10000000000000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(27738936387/625000000000 : ℚ),(443822982193/10000000000000 : ℚ)⟩, ⟨(251645740741/10000000000000 : ℚ),(125822870371/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-2522803382873/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-3415692926789/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-391047922326203/2035000000000000 : ℚ), (-2240337442551763/19810000000000000 : ℚ), (-2800713278353/2265625000000 : ℚ)]
            pairSlope := ![(-23590500900771/31796875000000 : ℚ), (-330731725756487/619062500000000 : ℚ), (5066338278353/2265625000000 : ℚ)]
            pairLower := ![(-277/448 : ℚ), (-89/172 : ℚ), (99/128 : ℚ)]
            pairUpper := ![(-53/168 : ℚ), (-45/176 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5631257551/312500000000 : ℚ),(180200241633/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(776293846997/10000000000000 : ℚ),(388146923499/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2665660437507/10000000000000 : ℚ),(666415109377/2500000000000 : ℚ)⟩, ⟨(204187570743/1250000000000 : ℚ),(326700113189/2000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(83789213201/2000000000000 : ℚ),(209473033003/5000000000000 : ℚ)⟩, ⟨(117528875453/5000000000000 : ℚ),(235057750907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-2865425197479/40000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-73527811575039/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4673119947683917/19190000000000000 : ℚ), (-8260627890603/50000000000000 : ℚ), (-129201461756023/310000000000000 : ℚ)]
            pairSlope := ![(-259656508439053/299843750000000 : ℚ), (-129760966293/195312500000 : ℚ), (182062755117/151367187500 : ℚ)]
            pairLower := ![(-915/1376 : ℚ), (-31/56 : ℚ), (111/256 : ℚ)]
            pairUpper := ![(-245/704 : ℚ), (-53/168 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(421386058451/10000000000000 : ℚ),(105346514613/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(680813070139/5000000000000 : ℚ),(1361626140279/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1661640950913/5000000000000 : ℚ),(3323281901827/10000000000000 : ℚ)⟩, ⟨(25320886903/125000000000 : ℚ),(2025670952241/10000000000000 : ℚ)⟩, ⟨(523713948191/5000000000000 : ℚ),(1047427896383/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(578498514521/10000000000000 : ℚ),(289249257261/5000000000000 : ℚ)⟩, ⟨(27738936387/625000000000 : ℚ),(443822982193/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-5563387529501/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-5649911836283/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-930289796563713/3838000000000000 : ℚ), (-16317646905831/100000000000000 : ℚ), (-129853550646511/310000000000000 : ℚ)]
            pairSlope := ![(-1280606113594049/1499218750000000 : ℚ), (-8125457714787/12500000000000 : ℚ), (4351218463709/3632812500000 : ℚ)]
            pairLower := ![(-915/1376 : ℚ), (-31/56 : ℚ), (111/256 : ℚ)]
            pairUpper := ![(-245/704 : ℚ), (-53/168 : ℚ), (51/64 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198692411767/5000000000000 : ℚ),(79476964707/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(642035435941/5000000000000 : ℚ),(1284070871883/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1628085917533/5000000000000 : ℚ),(3256171835067/10000000000000 : ℚ)⟩, ⟨(1966652297393/10000000000000 : ℚ),(983326148697/5000000000000 : ℚ)⟩, ⟨(1004565564861/10000000000000 : ℚ),(502282782431/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(548759332753/10000000000000 : ℚ),(274379666377/5000000000000 : ℚ)⟩, ⟨(83789213201/2000000000000 : ℚ),(209473033003/5000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-7096797200919/200000000000000 : ℚ)]
            slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-9448953745869/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7110966449718193/50785000000000000 : ℚ), (-8260627890603/50000000000000 : ℚ), (-24785619031/22656250000 : ℚ)]
            pairSlope := ![(-256329007735669/396757812500000 : ℚ), (-129760966293/195312500000 : ℚ), (47441869031/22656250000 : ℚ)]
            pairLower := ![(-1627/2752 : ℚ), (-31/56 : ℚ), (367/512 : ℚ)]
            pairUpper := ![(-45/176 : ℚ), (-53/168 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(208729329437/10000000000000 : ℚ),(104364664719/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(874903124617/10000000000000 : ℚ),(437451562309/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2419332909753/10000000000000 : ℚ),(1209666454877/5000000000000 : ℚ)⟩, ⟨(25320886903/125000000000 : ℚ),(2025670952241/10000000000000 : ℚ)⟩, ⟨(1017441592781/2500000000000 : ℚ),(32558130969/80000000000 : ℚ)⟩]
            upperPowers := ![⟨(251645740741/10000000000000 : ℚ),(125822870371/5000000000000 : ℚ)⟩, ⟨(27738936387/625000000000 : ℚ),(443822982193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-2720148970683/80000000000000 : ℚ)]
            slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-17916939363543/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2004731071973783/14510000000000000 : ℚ), (-16317646905831/100000000000000 : ℚ), (-3165395542017/2832031250000 : ℚ)]
            pairSlope := ![(-8959652275673/14169921875000 : ℚ), (-8125457714787/12500000000000 : ℚ), (5997426792017/2832031250000 : ℚ)]
            pairLower := ![(-1627/2752 : ℚ), (-31/56 : ℚ), (367/512 : ℚ)]
            pairUpper := ![(-45/176 : ℚ), (-53/168 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(194296355047/10000000000000 : ℚ),(24287044381/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(407203167353/5000000000000 : ℚ),(814406334707/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1178291089909/5000000000000 : ℚ),(2356582179819/10000000000000 : ℚ)⟩, ⟨(1966652297393/10000000000000 : ℚ),(983326148697/5000000000000 : ℚ)⟩, ⟨(2001286603991/5000000000000 : ℚ),(4002573207983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(117528875453/5000000000000 : ℚ),(235057750907/10000000000000 : ℚ)⟩, ⟨(83789213201/2000000000000 : ℚ),(209473033003/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 2 (-13/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-11486897162591/200000000000000 : ℚ), (-17/10 : ℚ), (-10666817114439/40000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (63978592415409/200000000000000 : ℚ), (27/10 : ℚ), (-33643645541541/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17192896027333/26250000000000 : ℚ), (-180377779194499/430000000000000 : ℚ), (-542617956787/1300000000000 : ℚ)]
          pairSlope := ![(-5045864463431/3281250000000 : ℚ), (-31141112307701/26875000000000 : ℚ), (2459358617779/2031250000000 : ℚ)]
          pairLower := ![(-19/22 : ℚ), (-8/11 : ℚ), (3/7 : ℚ)]
          pairUpper := ![(-199/352 : ℚ), (-85/176 : ℚ), (361/448 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1568649575651/10000000000000 : ℚ),(392162393913/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(1184788748433/10000000000000 : ℚ),(592394374217/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3115152364957/10000000000000 : ℚ),(1557576182479/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6731215339223/10000000000000 : ℚ),(841401917403/1250000000000 : ℚ)⟩, ⟨(2116180554171/5000000000000 : ℚ),(4232361108343/10000000000000 : ℚ)⟩, ⟨(1014992141347/10000000000000 : ℚ),(253748035337/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2144065827013/10000000000000 : ℚ),(1072032913507/5000000000000 : ℚ)⟩, ⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(1395593107877/2500000000000 : ℚ),(5582372431509/10000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-4442280689879/80000000000000 : ℚ), (-7/4 : ℚ), (-21220533792777/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (979214279659/3200000000000 : ℚ), (11/4 : ℚ), (-66222306992039/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-11604286585097/17500000000000 : ℚ), (-181105270148173/430000000000000 : ℚ), (-177273325831899/422500000000000 : ℚ)]
          pairSlope := ![(-843015482089/546875000000 : ℚ), (-30956574011/26875000000 : ℚ), (31846782608963/26406250000000 : ℚ)]
          pairLower := ![(-19/22 : ℚ), (-8/11 : ℚ), (3/7 : ℚ)]
          pairUpper := ![(-199/352 : ℚ), (-85/176 : ℚ), (361/448 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(189469051721/1250000000000 : ℚ),(1515752413769/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(278185874903/2500000000000 : ℚ),(1112743499613/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1505052431637/5000000000000 : ℚ),(120404194531/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6682054759427/10000000000000 : ℚ),(1670513689857/2500000000000 : ℚ)⟩, ⟨(520688029011/1250000000000 : ℚ),(4165504232089/10000000000000 : ℚ)⟩, ⟨(972890226227/10000000000000 : ℚ),(243222556557/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2083788493487/10000000000000 : ℚ),(130236780843/625000000000 : ℚ)⟩, ⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(690303824867/1250000000000 : ℚ),(5522430598937/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-163051373441549/200000000000000 : ℚ), (-17/10 : ℚ), (-7483272090863/40000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (339973180460829/200000000000000 : ℚ), (27/10 : ℚ), (-134569234570761/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-13101880178931/27500000000000 : ℚ), (-180377779194499/430000000000000 : ℚ), (-10890151586479/10000000000000 : ℚ)]
          pairSlope := ![(-997387949997/781250000000 : ℚ), (-31141112307701/26875000000000 : ℚ), (20890151586479/10000000000000 : ℚ)]
          pairLower := ![(-35/44 : ℚ), (-8/11 : ℚ), (5/7 : ℚ)]
          pairUpper := ![(-85/176 : ℚ), (-85/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(599453578829/1250000000000 : ℚ),(4795628630633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1100481189831/10000000000000 : ℚ),(137560148729/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(6295799638163/10000000000000 : ℚ),(1573949909541/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2492022862421/10000000000000 : ℚ),(1246011431211/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5390902698539/10000000000000 : ℚ),(269545134927/500000000000 : ℚ)⟩, ⟨(2116180554171/5000000000000 : ℚ),(4232361108343/10000000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(1401350898551/10000000000000 : ℚ),(175168862319/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-66231304998457/80000000000000 : ℚ), (-7/4 : ℚ), (-2957959239219/16000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (136635424817287/80000000000000 : ℚ), (11/4 : ℚ), (-52629135133817/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-13191785623473/27500000000000 : ℚ), (-181105270148173/430000000000000 : ℚ), (-22251089134247/20000000000000 : ℚ)]
          pairSlope := ![(-3978300884463/3125000000000 : ℚ), (-30956574011/26875000000 : ℚ), (42251089134247/20000000000000 : ℚ)]
          pairLower := ![(-35/44 : ℚ), (-8/11 : ℚ), (5/7 : ℚ)]
          pairUpper := ![(-85/176 : ℚ), (-85/176 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(295675468743/625000000000 : ℚ),(4730807499889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(211282802801/2000000000000 : ℚ),(528207007003/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(3105350564029/5000000000000 : ℚ),(6210701128059/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2392233415173/10000000000000 : ℚ),(1196116707587/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5329571115551/10000000000000 : ℚ),(166549097361/312500000000 : ℚ)⟩, ⟨(520688029011/1250000000000 : ℚ),(4165504232089/10000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(84454389443/625000000000 : ℚ),(1351270231089/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-20858682620227/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-93145469051133/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-310174241637923/1005000000000000 : ℚ), (-74674345359853/415000000000000 : ℚ), (-386268808062447/770000000000000 : ℚ)]
          pairSlope := ![(-30738528048019/31406250000000 : ℚ), (-4523074997463/6484375000000 : ℚ), (4571147018371/3437500000000 : ℚ)]
          pairLower := ![(-485/704 : ℚ), (-199/352 : ℚ), (27/56 : ℚ)]
          pairUpper := ![(-71/176 : ℚ), (-29/88 : ℚ), (185/224 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(613490665299/10000000000000 : ℚ),(6134906653/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1724916093539/10000000000000 : ℚ),(86245804677/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1828211846959/5000000000000 : ℚ),(3656423693919/10000000000000 : ℚ)⟩, ⟨(2144065827013/10000000000000 : ℚ),(1072032913507/5000000000000 : ℚ)⟩, ⟨(174375113509/1250000000000 : ℚ),(1395000908073/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(862012053189/10000000000000 : ℚ),(86201205319/1000000000000 : ℚ)⟩, ⟨(499311282481/10000000000000 : ℚ),(249655641241/5000000000000 : ℚ)⟩, ⟨(5966147926443/10000000000000 : ℚ),(1491536981611/2500000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-8156202390039/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-36036504166179/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-77466568238707/251250000000000 : ℚ), (-14772111698903/83000000000000 : ℚ), (-38937922098553/77000000000000 : ℚ)]
          pairSlope := ![(-6083373972577/6281250000000 : ℚ), (-8862892415663/12968750000000 : ℚ), (4564322615267/3437500000000 : ℚ)]
          pairLower := ![(-485/704 : ℚ), (-199/352 : ℚ), (27/56 : ℚ)]
          pairUpper := ![(-71/176 : ℚ), (-29/88 : ℚ), (185/224 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(582585885001/10000000000000 : ℚ),(291292942501/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(409505729161/2500000000000 : ℚ),(327604583329/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1794464920509/5000000000000 : ℚ),(3588929841019/10000000000000 : ℚ)⟩, ⟨(2083788493487/10000000000000 : ℚ),(130236780843/625000000000 : ℚ)⟩, ⟨(1345034044977/10000000000000 : ℚ),(672517022489/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(823759853483/10000000000000 : ℚ),(205939963371/2500000000000 : ℚ)⟩, ⟨(472353508821/10000000000000 : ℚ),(236176754411/5000000000000 : ℚ)⟩, ⟨(1477339165061/2500000000000 : ℚ),(1181871332049/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-13150511575949/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-69665710682223/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-437749277529189/2095000000000000 : ℚ), (-74674345359853/415000000000000 : ℚ), (-2070618952349/1812500000000 : ℚ)]
          pairSlope := ![(-12857553670907/16367187500000 : ℚ), (-4523074997463/6484375000000 : ℚ), (3883118952349/1812500000000 : ℚ)]
          pairLower := ![(-883/1408 : ℚ), (-199/352 : ℚ), (83/112 : ℚ)]
          pairUpper := ![(-29/88 : ℚ), (-29/88 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48347469029/1250000000000 : ℚ),(386779752233/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(645052876687/5000000000000 : ℚ),(10320846027/80000000000 : ℚ)⟩]
          lowerPowers := ![⟨(567409662711/2000000000000 : ℚ),(709262078389/2500000000000 : ℚ)⟩, ⟨(2144065827013/10000000000000 : ℚ),(1072032913507/5000000000000 : ℚ)⟩, ⟨(4452687210929/10000000000000 : ℚ),(445268721093/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(499311282481/10000000000000 : ℚ),(249655641241/5000000000000 : ℚ)⟩, ⟨(499311282481/10000000000000 : ℚ),(249655641241/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-5098397440917/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-5344657866383/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-86894633768939/419000000000000 : ℚ), (-14772111698903/83000000000000 : ℚ), (-4233941600979/3625000000000 : ℚ)]
          pairSlope := ![(-25291997924017/32734375000000 : ℚ), (-8862892415663/12968750000000 : ℚ), (7858941600979/3625000000000 : ℚ)]
          pairLower := ![(-883/1408 : ℚ), (-199/352 : ℚ), (83/112 : ℚ)]
          pairUpper := ![(-29/88 : ℚ), (-29/88 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182085622889/5000000000000 : ℚ),(364171245779/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37959217801/312500000000 : ℚ),(1214694969633/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(346453255921/1250000000000 : ℚ),(2771626047369/10000000000000 : ℚ)⟩, ⟨(2083788493487/10000000000000 : ℚ),(130236780843/625000000000 : ℚ)⟩, ⟨(2193235142507/5000000000000 : ℚ),(877294057003/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(472353508821/10000000000000 : ℚ),(236176754411/5000000000000 : ℚ)⟩, ⟨(472353508821/10000000000000 : ℚ),(236176754411/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-1,0] : Fin 4 → ℝ) i) ((![1,1,-5/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![3/4,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,-5/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,-5/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart009
end

section
namespace HlawkaHalfFarEta12CoverPart021
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 1 (1/2 : ℚ)) 1 (1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (3/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/8 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 2 (5/16 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 0 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-23858115102703/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (279249483038463/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-23159190521453/592500000000000 : ℚ), (-1110909653713931/1592500000000000 : ℚ), (-1528660690250509/1370000000000000 : ℚ)]
          pairSlope := ![(25318651644449/74062500000000 : ℚ), (12343325018607/7962500000000 : ℚ), (44700338234943/21406250000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (109/165 : ℚ), (843/1088 : ℚ)]
          pairUpper := ![(329/736 : ℚ), (25/32 : ℚ), (181/192 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3508546338631/10000000000000 : ℚ),(438568292329/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2585643361467/5000000000000 : ℚ),(1034257344587/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(3264712146627/10000000000000 : ℚ),(816178036657/2500000000000 : ℚ)⟩, ⟨(5021534305623/10000000000000 : ℚ),(627691788203/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(568628771147/5000000000000 : ℚ),(227451508459/2000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(1705488637359/2000000000000 : ℚ),(2131860796699/2500000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-48176104743603/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (892663373393/640000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-29897452065457/790000000000000 : ℚ), (-4500221369229533/6370000000000000 : ℚ), (-6246970632089161/5480000000000000 : ℚ)]
          pairSlope := ![(8123101461729/24687500000000 : ℚ), (61848286505247/39812500000000 : ℚ), (180766487302551/85625000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (109/165 : ℚ), (843/1088 : ℚ)]
          pairUpper := ![(329/736 : ℚ), (25/32 : ℚ), (181/192 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3441150338827/10000000000000 : ℚ),(860287584707/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5071950985187/10000000000000 : ℚ),(1267987746297/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1598865851903/5000000000000 : ℚ),(3197731703807/10000000000000 : ℚ)⟩, ⟨(15493387737/31250000000 : ℚ),(4957884075841/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1092382489489/10000000000000 : ℚ),(109238248949/1000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(8502325003341/10000000000000 : ℚ),(4251162501671/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-105673052910293/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (258730418372139/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4156697218913/111250000000000 : ℚ), (-65253249905037/107500000000000 : ℚ), (-8197437361148043/7475000000000000 : ℚ)]
          pairSlope := ![(4562165657619/13906250000000 : ℚ), (19115454626999/13437500000000 : ℚ), (30170762271501/14599609375000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (103/166 : ℚ), (393/512 : ℚ)]
          pairUpper := ![(125/288 : ℚ), (3/4 : ℚ), (511/544 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(777007741987/2500000000000 : ℚ),(3108030967949/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(598913005491/1250000000000 : ℚ),(4791304043929/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2756567737971/10000000000000 : ℚ),(689141934493/2500000000000 : ℚ)⟩, ⟨(4895882557259/10000000000000 : ℚ),(244794127863/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1050261191813/10000000000000 : ℚ),(525130595907/5000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1689076800193/2000000000000 : ℚ),(4222692000483/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-8516182291237/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (103152080572563/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6431611913299/178000000000000 : ℚ), (-52733671020423/86000000000000 : ℚ), (-16744526673495813/14950000000000000 : ℚ)]
          pairSlope := ![(8770372127541/27812500000000 : ℚ), (76433676132833/53750000000000 : ℚ), (60986525727841/29199218750000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (103/166 : ℚ), (393/512 : ℚ)]
          pairUpper := ![(125/288 : ℚ), (3/4 : ℚ), (511/544 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38018670943/125000000000 : ℚ),(3041493675441/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1172182733779/2500000000000 : ℚ),(4688730935117/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1345783285689/5000000000000 : ℚ),(2691566571379/10000000000000 : ℚ)⟩, ⟨(4831557148859/10000000000000 : ℚ),(241577857443/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1007333308169/10000000000000 : ℚ),(100733330817/1000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(2104749959683/2500000000000 : ℚ),(8418999838733/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (1/16 : ℚ)
      (.split 0 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-150460159588919/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (323198049301317/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-22339016952421/186480000000000 : ℚ), (-2844658800912473/3990000000000000 : ℚ), (-1713609875579/1152343750000 : ℚ)]
            pairSlope := ![(423526158920513/728437500000000 : ℚ), (97869781016293/62343750000000 : ℚ), (2865953625579/1152343750000 : ℚ)]
            pairLower := ![(43/176 : ℚ), (229/341 : ℚ), (3939/4352 : ℚ)]
            pairUpper := ![(95/172 : ℚ), (25/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4425298811437/10000000000000 : ℚ),(2212649405719/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1197029812227/2000000000000 : ℚ),(374071816321/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111288587761/5000000000000 : ℚ),(222577175523/10000000000000 : ℚ)⟩, ⟨(426607996773/1250000000000 : ℚ),(682572794837/2000000000000 : ℚ)⟩, ⟨(7639802896581/10000000000000 : ℚ),(3819901448291/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(503346364621/2500000000000 : ℚ),(402677091697/2000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-61025875441031/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (25940063151211/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-343350979623647/2913750000000000 : ℚ), (-2881956784334941/3990000000000000 : ℚ), (-24636418035177/16132812500000 : ℚ)]
            pairSlope := ![(826364714323247/1456875000000000 : ℚ), (39245229949739/24937500000000 : ℚ), (40769230535177/16132812500000 : ℚ)]
            pairLower := ![(43/176 : ℚ), (229/341 : ℚ), (3939/4352 : ℚ)]
            pairUpper := ![(95/172 : ℚ), (25/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4358991102929/10000000000000 : ℚ),(435899110293/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2947734449001/5000000000000 : ℚ),(5895468898003/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(51858317821/2500000000000 : ℚ),(41486654257/2000000000000 : ℚ)⟩, ⟨(167279622039/500000000000 : ℚ),(3345592440781/10000000000000 : ℚ)⟩, ⟨(3800904984259/5000000000000 : ℚ),(7601809968519/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1954504548923/10000000000000 : ℚ),(488626137231/2500000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-134025677036693/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (300497058820269/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-114437776177743/1070000000000000 : ℚ), (-1165116322921/1875000000000 : ℚ), (-1464829894183/991210937500 : ℚ)]
            pairSlope := ![(6786311812619/12539062500000 : ℚ), (8109731188681/5625000000000 : ℚ), (2456040831683/991210937500 : ℚ)]
            pairLower := ![(15/64 : ℚ), (12/19 : ℚ), (1845/2048 : ℚ)]
            pairUpper := ![(9/17 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(985482919387/2500000000000 : ℚ),(3941931677549/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5564760348523/10000000000000 : ℚ),(1391190087131/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19895757079/1000000000000 : ℚ),(198957570791/10000000000000 : ℚ)⟩, ⟨(2891709366799/10000000000000 : ℚ),(7229273417/25000000000 : ℚ)⟩, ⟨(1885989792079/2500000000000 : ℚ),(7543959168317/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(897868410409/5000000000000 : ℚ),(1795736820819/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-54243819199091/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (24066463335057/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-56166652691481/535000000000000 : ℚ), (-39247900753/62500000000 : ℚ), (-752050458361/495605468750 : ℚ)]
            pairSlope := ![(6606607418753/12539062500000 : ℚ), (10813006020361/7500000000000 : ℚ), (1247655927111/495605468750 : ℚ)]
            pairLower := ![(15/64 : ℚ), (12/19 : ℚ), (1845/2048 : ℚ)]
            pairUpper := ![(9/17 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3874558514219/10000000000000 : ℚ),(193727925711/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5469650757967/10000000000000 : ℚ),(341853172373/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(185035915813/10000000000000 : ℚ),(92517957907/5000000000000 : ℚ)⟩, ⟨(2826025159823/10000000000000 : ℚ),(176626572489/625000000000 : ℚ)⟩, ⟨(7504688145777/10000000000000 : ℚ),(3752344072889/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1739531779049/10000000000000 : ℚ),(34790635581/200000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 0 (5/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-147394824642051/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (319036441950711/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-200069528273029/1414000000000000 : ℚ), (-311375672822429/452500000000000 : ℚ), (-27724221868703/19140625000000 : ℚ)]
            pairSlope := ![(283331277671783/441875000000000 : ℚ), (69497378972901/45250000000000 : ℚ), (46864846868703/19140625000000 : ℚ)]
            pairLower := ![(787/2992 : ℚ), (109/165 : ℚ), (1931/2176 : ℚ)]
            pairUpper := ![(107/184 : ℚ), (263/340 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(867028380247/2000000000000 : ℚ),(1083785475309/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2954041129173/5000000000000 : ℚ),(5908082258347/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(271666124033/10000000000000 : ℚ),(135833062017/5000000000000 : ℚ)⟩, ⟨(3264712146627/10000000000000 : ℚ),(816178036657/2500000000000 : ℚ)⟩, ⟨(90540553773/125000000000 : ℚ),(7243244301841/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1156906022703/5000000000000 : ℚ),(2313812045407/10000000000000 : ℚ)⟩, ⟨(4999049589801/10000000000000 : ℚ),(2499524794901/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-59759807879363/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (127981457984721/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-956031681121787/6849062500000000 : ℚ), (-1765427778244659/2534000000000000 : ℚ), (-14228728383409/9570312500000 : ℚ)]
            pairSlope := ![(8592620814775173/13698125000000000 : ℚ), (974761338711567/633500000000000 : ℚ), (23799040883409/9570312500000 : ℚ)]
            pairLower := ![(787/2992 : ℚ), (109/165 : ℚ), (1931/2176 : ℚ)]
            pairUpper := ![(107/184 : ℚ), (263/340 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4268557705667/10000000000000 : ℚ),(1067139426417/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1163467799861/2000000000000 : ℚ),(2908669499653/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(15882401151/625000000000 : ℚ),(254118418417/10000000000000 : ℚ)⟩, ⟨(1598865851903/5000000000000 : ℚ),(3197731703807/10000000000000 : ℚ)⟩, ⟨(1440022567449/2000000000000 : ℚ),(3600056418623/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2251937719689/10000000000000 : ℚ),(225193771969/1000000000000 : ℚ)⟩, ⟨(4935274197053/10000000000000 : ℚ),(2467637098527/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-131422683987089/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (11872364861079/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1105766891348887/8870000000000000 : ℚ), (-3737656563951173/6250000000000000 : ℚ), (-239160921151/166015625000 : ℚ)]
            pairSlope := ![(410621926338009/692968750000000 : ℚ), (4400217924419853/3125000000000000 : ℚ), (405176546151/166015625000 : ℚ)]
            pairLower := ![(405/1616 : ℚ), (103/166 : ℚ), (905/1024 : ℚ)]
            pairUpper := ![(5/9 : ℚ), (23/31 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1932686529221/5000000000000 : ℚ),(3865373058443/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2748232606731/5000000000000 : ℚ),(5496465213463/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(119208412533/5000000000000 : ℚ),(238416825067/10000000000000 : ℚ)⟩, ⟨(2756567737971/10000000000000 : ℚ),(689141934493/2500000000000 : ℚ)⟩, ⟨(3581882088471/5000000000000 : ℚ),(7163764176943/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(204533399267/1000000000000 : ℚ),(2045333992671/10000000000000 : ℚ)⟩, ⟨(1116679626333/2500000000000 : ℚ),(4466718505333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-53171002361747/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (118812343214719/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-136042544978239/1108750000000000 : ℚ), (-3774552751329923/6250000000000000 : ℚ), (-214779939418/145263671875 : ℚ)]
            pairSlope := ![(1603130079283713/2771875000000000 : ℚ), (2198606282770239/1562500000000000 : ℚ), (360043611293/145263671875 : ℚ)]
            pairLower := ![(405/1616 : ℚ), (103/166 : ℚ), (905/1024 : ℚ)]
            pairUpper := ![(5/9 : ℚ), (23/31 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3797928740123/10000000000000 : ℚ),(949482185031/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2700280527607/5000000000000 : ℚ),(1080112211043/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(111239131121/5000000000000 : ℚ),(222478262243/10000000000000 : ℚ)⟩, ⟨(1345783285689/5000000000000 : ℚ),(2691566571379/10000000000000 : ℚ)⟩, ⟨(1423930221931/2000000000000 : ℚ),(889956388707/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1986097711399/10000000000000 : ℚ),(9930488557/50000000000 : ℚ)⟩, ⟨(550068662733/1250000000000 : ℚ),(880109860373/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 3 (1/2 : ℚ)
private def cell001RightLower : Fin 4 → ℚ := Function.update cell00RightLower 3 (1/2 : ℚ)

private def cell0010Data : CertificateTree :=
  (.split 0 (5/16 : ℚ)
    (.split 1 (1/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-152595745388551/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (326078853382359/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-196955711865767/1357500000000000 : ℚ), (-4310407413733277/5030000000000000 : ℚ), (-8311535267229691/6505000000000000 : ℚ)]
            pairSlope := ![(51136463424649/84843750000000 : ℚ), (69046253899249/39296875000000 : ℚ), (57466986209517/25410156250000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (23/31 : ℚ), (3703/4352 : ℚ)]
            pairUpper := ![(1403/2752 : ℚ), (571/704 : ℚ), (365/384 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(897622031697/2000000000000 : ℚ),(2244055079243/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3019248642429/5000000000000 : ℚ),(6038497284859/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1116679626333/2500000000000 : ℚ),(4466718505333/10000000000000 : ℚ)⟩, ⟨(6465989997823/10000000000000 : ℚ),(25257773429/39062500000 : ℚ)⟩]
            upperPowers := ![⟨(810914294913/5000000000000 : ℚ),(1621828589827/10000000000000 : ℚ)⟩, ⟨(2840804301633/5000000000000 : ℚ),(5681608603267/10000000000000 : ℚ)⟩, ⟨(8719597300157/10000000000000 : ℚ),(4359798650079/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-12381642802009/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (130890548554139/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-25863776201071/181000000000000 : ℚ), (-4381451023146929/5030000000000000 : ℚ), (-17022929405545153/13010000000000000 : ℚ)]
            pairSlope := ![(1039112290343/1767578125000 : ℚ), (2170120870643/1228027343750 : ℚ), (11645909097117/5082031250000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (23/31 : ℚ), (3703/4352 : ℚ)]
            pairUpper := ![(1403/2752 : ℚ), (571/704 : ℚ), (365/384 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(442201528643/1000000000000 : ℚ),(4422015286431/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(743696298603/1250000000000 : ℚ),(237982815553/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(550068662733/1250000000000 : ℚ),(880109860373/2000000000000 : ℚ)⟩, ⟨(801748733847/1250000000000 : ℚ),(6413989870777/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1568105990897/10000000000000 : ℚ),(784052995449/5000000000000 : ℚ)⟩, ⟨(140560888497/250000000000 : ℚ),(5622435539881/10000000000000 : ℚ)⟩, ⟨(4348750729223/5000000000000 : ℚ),(8697501458447/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-174329369980419/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (354595273791687/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-618032727788111/2490000000000000 : ℚ), (-833212289696623/870000000000000 : ℚ), (-15167823910738211/11375000000000000 : ℚ)]
            pairSlope := ![(12873529246483/15562500000000 : ℚ), (409718337374291/217500000000000 : ℚ), (6447354785433/2777099609375 : ℚ)]
            pairLower := ![(13/32 : ℚ), (265/341 : ℚ), (7583/8704 : ℚ)]
            pairUpper := ![(101/172 : ℚ), (37/44 : ℚ), (23/24 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5127334411187/10000000000000 : ℚ),(1281833602797/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(656657914429/1000000000000 : ℚ),(6566579144291/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(101241141221/200000000000 : ℚ),(5062057061051/10000000000000 : ℚ)⟩, ⟨(6891755615821/10000000000000 : ℚ),(3445877807911/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7423195941/31250000000 : ℚ),(2375422701121/10000000000000 : ℚ)⟩, ⟨(6263577112001/10000000000000 : ℚ),(3131788556001/5000000000000 : ℚ)⟩, ⟨(8914455156349/10000000000000 : ℚ),(178289103127/200000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-14180034842223/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (142688668993321/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-614414005035457/2490000000000000 : ℚ), (-848682455965841/870000000000000 : ℚ), (-2391488866242779/1750000000000000 : ℚ)]
            pairSlope := ![(63348234599977/77812500000000 : ℚ), (412920080486881/217500000000000 : ℚ), (4023304010073/1708984375000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (265/341 : ℚ), (7583/8704 : ℚ)]
            pairUpper := ![(101/172 : ℚ), (37/44 : ℚ), (23/24 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1012859631587/2000000000000 : ℚ),(316518634871/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1297169718121/2000000000000 : ℚ),(3242924295303/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1249659283309/2500000000000 : ℚ),(4998637133237/10000000000000 : ℚ)⟩, ⟨(1711102343751/2500000000000 : ℚ),(1368881875001/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1156513091447/5000000000000 : ℚ),(462605236579/2000000000000 : ℚ)⟩, ⟨(6209546460177/10000000000000 : ℚ),(3104773230089/5000000000000 : ℚ)⟩, ⟨(4447752768501/5000000000000 : ℚ),(8895505537003/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-145058905249487/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (315843558501807/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-58028932528253/386250000000000 : ℚ), (-1209657228321163/1450000000000000 : ℚ), (-3608166719893699/3005000000000000 : ℚ)]
            pairSlope := ![(7473843623411/12070312500000 : ℚ), (62633715832803/36250000000000 : ℚ), (6388640243607/2934570312500 : ℚ)]
            pairLower := ![(5/16 : ℚ), (11/15 : ℚ), (1791/2176 : ℚ)]
            pairUpper := ![(769/1472 : ℚ), (547/680 : ℚ), (1441/1536 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4266438389689/10000000000000 : ℚ),(426643838969/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(584895478707/1000000000000 : ℚ),(5848954787071/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1082066269151/2500000000000 : ℚ),(865653015321/2000000000000 : ℚ)⟩, ⟨(5911246583577/10000000000000 : ℚ),(2955623291789/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1732407401211/10000000000000 : ℚ),(433101850303/2500000000000 : ℚ)⟩, ⟨(5556377151757/10000000000000 : ℚ),(2778188575879/5000000000000 : ℚ)⟩, ⟨(8416595698717/10000000000000 : ℚ),(4208297849359/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-11759067154077/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (126663156251247/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-15252386700571/103000000000000 : ℚ), (-1228988025629971/1450000000000000 : ℚ), (-36908115962412493/30050000000000000 : ℚ)]
            pairSlope := ![(9728251804043/16093750000000 : ℚ), (15740871318609/9062500000000 : ℚ), (8082847543689/3668212890625 : ℚ)]
            pairLower := ![(5/16 : ℚ), (11/15 : ℚ), (1791/2176 : ℚ)]
            pairUpper := ![(769/1472 : ℚ), (547/680 : ℚ), (1441/1536 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(209983342037/500000000000 : ℚ),(4199666840741/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2878708096619/5000000000000 : ℚ),(5757416193239/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1065415303023/2500000000000 : ℚ),(4261661212093/10000000000000 : ℚ)⟩, ⟨(2926987819191/5000000000000 : ℚ),(5853975638383/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(209633637409/1250000000000 : ℚ),(1677069099273/10000000000000 : ℚ)⟩, ⟨(687029919341/1250000000000 : ℚ),(5496239354729/10000000000000 : ℚ)⟩, ⟨(4194885473103/5000000000000 : ℚ),(8389770946207/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-167311941949801/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (345539794452543/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-71783585575463/282000000000000 : ℚ), (-1723893319997943/1840000000000000 : ℚ), (-8321364190729849/6575000000000000 : ℚ)]
            pairSlope := ![(37137425074867/44062500000000 : ℚ), (683766650590617/368000000000000 : ℚ), (57742535525379/25683593750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (127/165 : ℚ), (3687/4352 : ℚ)]
            pairUpper := ![(55/92 : ℚ), (71/85 : ℚ), (91/96 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(492093946911/1000000000000 : ℚ),(4920939469111/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3199442541227/5000000000000 : ℚ),(1279777016491/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(4932458014669/10000000000000 : ℚ),(493245801467/1000000000000 : ℚ)⟩, ⟨(1278166624731/2000000000000 : ℚ),(798854140457/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(311646418893/1250000000000 : ℚ),(498634270229/2000000000000 : ℚ)⟩, ⟨(3075646699483/5000000000000 : ℚ),(6151293398967/10000000000000 : ℚ)⟩, ⟨(8655246281513/10000000000000 : ℚ),(4327623140757/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-13598883082209/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (138939002694349/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-44626309490501/176250000000000 : ℚ), (-109699433423393/115000000000000 : ℚ), (-17040089751950721/13150000000000000 : ℚ)]
            pairSlope := ![(9142767054127/11015625000000 : ℚ), (43052046353283/23000000000000 : ℚ), (58498639715433/25683593750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (127/165 : ℚ), (3687/4352 : ℚ)]
            pairUpper := ![(55/92 : ℚ), (71/85 : ℚ), (91/96 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(485674395793/1000000000000 : ℚ),(4856743957931/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6315409213379/10000000000000 : ℚ),(315770460669/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(973664602843/2000000000000 : ℚ),(608540376777/1250000000000 : ℚ)⟩, ⟨(3169032509023/5000000000000 : ℚ),(6338065018047/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2429857868951/10000000000000 : ℚ),(303732233619/1250000000000 : ℚ)⟩, ⟨(6096188863863/10000000000000 : ℚ),(762023607983/1250000000000 : ℚ)⟩, ⟨(2158032330153/2500000000000 : ℚ),(8632129320613/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-5433771784933/8000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (303057959962689/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-229222172930853/1573750000000000 : ℚ), (-4565962527454679/6010000000000000 : ℚ), (-3418078340105609/2833750000000000 : ℚ)]
          pairSlope := ![(14865196861053/24589843750000 : ℚ), (61236829725841/37562500000000 : ℚ), (48383376777079/22138671875000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (233/332 : ℚ), (837/1024 : ℚ)]
          pairUpper := ![(3239/6336 : ℚ), (69/88 : ℚ), (1031/1088 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(249713776881/625000000000 : ℚ),(3995420430097/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5612184443753/10000000000000 : ℚ),(2806092221877/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(96101058109/250000000000 : ℚ),(3844042324361/10000000000000 : ℚ)⟩, ⟨(362600894397/625000000000 : ℚ),(5801614310353/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1633836539359/10000000000000 : ℚ),(10211478371/62500000000 : ℚ)⟩, ⟨(2074193751/4000000000 : ℚ),(5185484377501/10000000000000 : ℚ)⟩, ⟨(8647695297239/10000000000000 : ℚ),(216192382431/250000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-54993587175433/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (121388108438201/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1444970749401/10072000000000 : ℚ), (-4630996156119967/6010000000000000 : ℚ), (-27974069916480583/22670000000000000 : ℚ)]
          pairSlope := ![(11600476497621/19671875000000 : ℚ), (122909866714701/75125000000000 : ℚ), (48977765402577/22138671875000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (233/332 : ℚ), (837/1024 : ℚ)]
          pairUpper := ![(3239/6336 : ℚ), (69/88 : ℚ), (1031/1088 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(491014171209/1250000000000 : ℚ),(3928113369673/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1103528258529/2000000000000 : ℚ),(2758820646323/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(944145790813/2500000000000 : ℚ),(3776583163253/10000000000000 : ℚ)⟩, ⟨(5743414082697/10000000000000 : ℚ),(2871707041349/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1579931992839/10000000000000 : ℚ),(39498299821/250000000000 : ℚ)⟩, ⟨(2561401476011/5000000000000 : ℚ),(5122802952023/10000000000000 : ℚ)⟩, ⟨(4312229553189/5000000000000 : ℚ),(8624459106379/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-158672448469147/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (334195490985021/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1436182166775997/5770000000000000 : ℚ), (-1200052187073939/1382500000000000 : ℚ), (-502410146489317/395500000000000 : ℚ)]
          pairSlope := ![(149467466784933/180312500000000 : ℚ), (306203949559563/172812500000000 : ℚ), (435496035773/193115234375 : ℚ)]
          pairLower := ![(13/32 : ℚ), (493/664 : ℚ), (1725/2048 : ℚ)]
          pairUpper := ![(233/396 : ℚ), (9/11 : ℚ), (65/68 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4666836719679/10000000000000 : ℚ),(14583864749/31250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6188805388611/10000000000000 : ℚ),(1547201347153/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(4475410410311/10000000000000 : ℚ),(559426301289/1250000000000 : ℚ)⟩, ⟨(6291289891759/10000000000000 : ℚ),(78641123647/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(1194136543741/5000000000000 : ℚ),(2388273087483/10000000000000 : ℚ)⟩, ⟨(1163387842903/2000000000000 : ℚ),(1454234803629/2500000000000 : ℚ)⟩, ⟨(8853031278659/10000000000000 : ℚ),(442651563933/500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-64420105395111/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (134245672875853/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-178482408412261/721250000000000 : ℚ), (-97610577449643/110600000000000 : ℚ), (-5144510320750403/3955000000000000 : ℚ)]
          pairSlope := ![(1471100353371/1803125000000 : ℚ), (1232180596994457/691250000000000 : ℚ), (44124367978027/19311523437500 : ℚ)]
          pairLower := ![(13/32 : ℚ), (493/664 : ℚ), (1725/2048 : ℚ)]
          pairUpper := ![(233/396 : ℚ), (9/11 : ℚ), (65/68 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4601436099649/10000000000000 : ℚ),(92028721993/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6102076039811/10000000000000 : ℚ),(1525519009953/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(551158897531/1250000000000 : ℚ),(4409271180249/10000000000000 : ℚ)⟩, ⟨(3118765051149/5000000000000 : ℚ),(6237530102299/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(465154275531/2000000000000 : ℚ),(290721422207/1250000000000 : ℚ)⟩, ⟨(5758866576737/10000000000000 : ℚ),(2879433288369/5000000000000 : ℚ)⟩, ⟨(8833081159829/10000000000000 : ℚ),(883308115983/1000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0010Data) reserveBounds (by decide +kernel)

private def cell0011Data : CertificateTree :=
  (.split 1 (1/16 : ℚ)
    (.split 0 (5/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-177645655641459/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (358827608761767/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-752256629514709/2850000000000000 : ℚ), (-4310407413733277/5030000000000000 : ℚ), (-19417663677319/12675781250000 : ℚ)]
            pairSlope := ![(77125332907213/89062500000000 : ℚ), (69046253899249/39296875000000 : ℚ), (32093444927319/12675781250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (23/31 : ℚ), (8055/8704 : ℚ)]
            pairUpper := ![(211/344 : ℚ), (571/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5224872224747/10000000000000 : ℚ),(1306218056187/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(664495571781/1000000000000 : ℚ),(6644955717811/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1116679626333/2500000000000 : ℚ),(4466718505333/10000000000000 : ℚ)⟩, ⟨(1014018787299/1250000000000 : ℚ),(8112150298393/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1336056544453/5000000000000 : ℚ),(2672113088907/10000000000000 : ℚ)⟩, ⟨(2840804301633/5000000000000 : ℚ),(5681608603267/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-72274132734927/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (144442152294187/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-374423883855589/1425000000000000 : ℚ), (-4381451023146929/5030000000000000 : ℚ), (-4987736652099/3168945312500 : ℚ)]
            pairSlope := ![(38007462452563/44531250000000 : ℚ), (2170120870643/1228027343750 : ℚ), (8156681964599/3168945312500 : ℚ)]
            pairLower := ![(13/32 : ℚ), (23/31 : ℚ), (8055/8704 : ℚ)]
            pairUpper := ![(211/344 : ℚ), (571/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5162438052493/10000000000000 : ℚ),(2581219026247/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(410347023563/625000000000 : ℚ),(6565552377009/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(550068662733/1250000000000 : ℚ),(880109860373/2000000000000 : ℚ)⟩, ⟨(8080780714211/10000000000000 : ℚ),(2020195178553/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2607600376037/10000000000000 : ℚ),(1303800188019/5000000000000 : ℚ)⟩, ⟨(140560888497/250000000000 : ℚ),(5622435539881/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-197374216661871/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (383426816310981/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-21621424521302827/56670000000000000 : ℚ), (-833212289696623/870000000000000 : ℚ), (-17016905197093/10947265625000 : ℚ)]
            pairSlope := ![(954193731112061/885468750000000 : ℚ), (409718337374291/217500000000000 : ℚ), (27964170822093/10947265625000 : ℚ)]
            pairLower := ![(343/704 : ℚ), (265/341 : ℚ), (16287/17408 : ℚ)]
            pairUpper := ![(29/43 : ℚ), (37/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1161024803893/2000000000000 : ℚ),(2902562009733/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7100496598351/10000000000000 : ℚ),(443781037397/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1434986926497/10000000000000 : ℚ),(717493463249/5000000000000 : ℚ)⟩, ⟨(101241141221/200000000000 : ℚ),(5062057061051/10000000000000 : ℚ)⟩, ⟨(835504877517/1000000000000 : ℚ),(8355048775171/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1726154912627/5000000000000 : ℚ),(690461965051/2000000000000 : ℚ)⟩, ⟨(6263577112001/10000000000000 : ℚ),(3131788556001/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-80457341240931/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (154645591295283/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5415742367599513/14167500000000000 : ℚ), (-848682455965841/870000000000000 : ℚ), (-17488833338563/10947265625000 : ℚ)]
            pairSlope := ![(59144775518411/55341796875000 : ℚ), (412920080486881/217500000000000 : ℚ), (28436098963563/10947265625000 : ℚ)]
            pairLower := ![(343/704 : ℚ), (265/341 : ℚ), (16287/17408 : ℚ)]
            pairUpper := ![(29/43 : ℚ), (37/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5746952945779/10000000000000 : ℚ),(287347647289/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1757336264719/2500000000000 : ℚ),(7029345058877/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1384312107907/10000000000000 : ℚ),(346078026977/2500000000000 : ℚ)⟩, ⟨(1249659283309/2500000000000 : ℚ),(4998637133237/10000000000000 : ℚ)⟩, ⟨(416364414813/500000000000 : ℚ),(8327288296261/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3384981047219/10000000000000 : ℚ),(169249052361/500000000000 : ℚ)⟩, ⟨(6209546460177/10000000000000 : ℚ),(3104773230089/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-162559395034279/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (339326939723967/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1913376709376833/7785000000000000 : ℚ), (-316659496249807/410000000000000 : ℚ), (-10793797399/7080078125 : ℚ)]
            pairSlope := ![(301453706117377/364921875000000 : ℚ), (21093869250003/12812500000000 : ℚ), (17873875524/7080078125 : ℚ)]
            pairLower := ![(51/128 : ℚ), (27/38 : ℚ), (3777/4096 : ℚ)]
            pairUpper := ![(111/187 : ℚ), (69/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4781158677477/10000000000000 : ℚ),(2390579338739/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(628383221711/1000000000000 : ℚ),(6283832217111/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(496794141087/1250000000000 : ℚ),(3974353128697/10000000000000 : ℚ)⟩, ⟨(8033873692359/10000000000000 : ℚ),(200846842309/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2445680411269/10000000000000 : ℚ),(244568041127/1000000000000 : ℚ)⟩, ⟨(2074193751/4000000000 : ℚ),(5185484377501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-66027768791331/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (27273613759909/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-951037851018379/3892500000000000 : ℚ), (-160631455818967/205000000000000 : ℚ), (-1219821446601/778808593750 : ℚ)]
            pairSlope := ![(148345429122649/182460937500000 : ℚ), (84699654483763/51250000000000 : ℚ), (1998630040351/778808593750 : ℚ)]
            pairLower := ![(51/128 : ℚ), (27/38 : ℚ), (3777/4096 : ℚ)]
            pairUpper := ![(111/187 : ℚ), (69/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4716269199379/10000000000000 : ℚ),(235813459969/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6198548581797/10000000000000 : ℚ),(3099274290899/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(3907018437901/10000000000000 : ℚ),(1953509218951/5000000000000 : ℚ)⟩, ⟨(250042811239/312500000000 : ℚ),(8001369959649/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2382724188803/10000000000000 : ℚ),(595681047201/2500000000000 : ℚ)⟩, ⟨(2561401476011/5000000000000 : ℚ),(5122802952023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-36708836396329/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (366283872204651/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1808903504463/5000000000000 : ℚ), (-2199519251931/2500000000000 : ℚ), (-208248895341/134521484375 : ℚ)]
            pairSlope := ![(4999768350863/4804687500000 : ℚ), (111642485031/62500000000 : ℚ), (342770379716/134521484375 : ℚ)]
            pairLower := ![(123/256 : ℚ), (3/4 : ℚ), (7641/8192 : ℚ)]
            pairUpper := ![(123/187 : ℚ), (9/11 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(674794786697/1250000000000 : ℚ),(5398358293577/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(847879333807/1250000000000 : ℚ),(6783034670457/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(8286148101419/10000000000000 : ℚ),(414307405071/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3226795653217/10000000000000 : ℚ),(1613397826609/5000000000000 : ℚ)⟩, ⟨(1163387842903/2000000000000 : ℚ),(1454234803629/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-74719098736489/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (147532805526557/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-249852233206337/690000000000000 : ℚ), (-4473714772773/5000000000000 : ℚ), (-214008474019/134521484375 : ℚ)]
            pairSlope := ![(68355218215669/66304687500000 : ℚ), (4493590481809/2500000000000 : ℚ), (348529958394/134521484375 : ℚ)]
            pairLower := ![(123/256 : ℚ), (3/4 : ℚ), (7641/8192 : ℚ)]
            pairUpper := ![(123/187 : ℚ), (9/11 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(667134810147/1250000000000 : ℚ),(5337078481177/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6706036614843/10000000000000 : ℚ),(1676509153711/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(8257350208029/10000000000000 : ℚ),(825735020803/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1579954727833/5000000000000 : ℚ),(3159909455667/10000000000000 : ℚ)⟩, ⟨(5758866576737/10000000000000 : ℚ),(2879433288369/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (5/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-174850845214339/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (355262757871617/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4977935855689/17018750000000 : ℚ), (-1209657228321163/1450000000000000 : ℚ), (-22576520077581/15039062500000 : ℚ)]
            pairSlope := ![(786744628709871/850937500000000 : ℚ), (62633715832803/36250000000000 : ℚ), (37615582577581/15039062500000 : ℚ)]
            pairLower := ![(229/544 : ℚ), (11/15 : ℚ), (3967/4352 : ℚ)]
            pairUpper := ![(235/368 : ℚ), (547/680 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5142671918067/10000000000000 : ℚ),(1285667979517/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1315787992117/2000000000000 : ℚ),(3289469980293/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(120878423181/1250000000000 : ℚ),(967027385449/10000000000000 : ℚ)⟩, ⟨(1082066269151/2500000000000 : ℚ),(865653015321/2000000000000 : ℚ)⟩, ⟨(3893659335953/5000000000000 : ℚ),(7787318671907/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2979161985729/10000000000000 : ℚ),(297916198573/1000000000000 : ℚ)⟩, ⟨(5556377151757/10000000000000 : ℚ),(2778188575879/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-71116192924879/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (142965171197651/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3971936556531147/13615000000000000 : ℚ), (-1228988025629971/1450000000000000 : ℚ), (-11594105151323/7519531250000 : ℚ)]
            pairSlope := ![(776922354642949/850937500000000 : ℚ), (15740871318609/9062500000000 : ℚ), (19113636401323/7519531250000 : ℚ)]
            pairLower := ![(229/544 : ℚ), (11/15 : ℚ), (3967/4352 : ℚ)]
            pairUpper := ![(235/368 : ℚ), (547/680 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5079728066061/10000000000000 : ℚ),(2539864033031/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(324920843631/500000000000 : ℚ),(6498416872621/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(57880279497/625000000000 : ℚ),(926084471953/10000000000000 : ℚ)⟩, ⟨(1065415303023/2500000000000 : ℚ),(4261661212093/10000000000000 : ℚ)⟩, ⟨(7751336893961/10000000000000 : ℚ),(3875668446981/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2913098166691/10000000000000 : ℚ),(728274541673/2500000000000 : ℚ)⟩, ⟨(687029919341/1250000000000 : ℚ),(5496239354729/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-194822567806031/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (608477229657/320000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2774852650302519/6734875000000000 : ℚ), (-1723893319997943/1840000000000000 : ℚ), (-37299861049/24414062500 : ℚ)]
            pairSlope := ![(9528681193087793/8418593750000000 : ℚ), (683766650590617/368000000000000 : ℚ), (61713923549/24414062500 : ℚ)]
            pairLower := ![(5983/11968 : ℚ), (127/165 : ℚ), (8039/8704 : ℚ)]
            pairUpper := ![(16/23 : ℚ), (71/85 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1146015104741/2000000000000 : ℚ),(2865037761853/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7042560528437/10000000000000 : ℚ),(3521280264219/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(769118122461/5000000000000 : ℚ),(1538236244923/10000000000000 : ℚ)⟩, ⟨(4932458014669/10000000000000 : ℚ),(493245801467/1000000000000 : ℚ)⟩, ⟨(1613743443199/2000000000000 : ℚ),(2017179303999/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(750738678563/2000000000000 : ℚ),(234605837051/625000000000 : ℚ)⟩, ⟨(3075646699483/5000000000000 : ℚ),(6151293398967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-15879611217629/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (153346813887113/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1272776573171039/3078800000000000 : ℚ), (-109699433423393/115000000000000 : ℚ), (-36406316198/23193359375 : ℚ)]
            pairSlope := ![(1351970178907821/1202656250000000 : ℚ), (43052046353283/23000000000000 : ℚ), (59599675573/23193359375 : ℚ)]
            pairLower := ![(5983/11968 : ℚ), (127/165 : ℚ), (8039/8704 : ℚ)]
            pairUpper := ![(16/23 : ℚ), (71/85 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(283564486029/500000000000 : ℚ),(5671289720581/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6970309722141/10000000000000 : ℚ),(3485154861071/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1485825855361/10000000000000 : ℚ),(742912927681/5000000000000 : ℚ)⟩, ⟨(973664602843/2000000000000 : ℚ),(608540376777/1250000000000 : ℚ)⟩, ⟨(8036716569359/10000000000000 : ℚ),(100458957117/125000000000 : ℚ)⟩]
            upperPowers := ![⟨(460774478501/1250000000000 : ℚ),(3686195828009/10000000000000 : ℚ)⟩, ⟨(6096188863863/10000000000000 : ℚ),(762023607983/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-160145609991221/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (336145741541613/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-176950438709714577/655810000000000000 : ℚ), (-63996775974404323/85270000000000000 : ℚ), (-68250558126/45654296875 : ℚ)]
            pairSlope := ![(3594333129110163/4098812500000000 : ℚ), (3447347109253707/2131750000000000 : ℚ), (113904855001/45654296875 : ℚ)]
            pairLower := ![(1329/3232 : ℚ), (233/332 : ℚ), (1861/2048 : ℚ)]
            pairUpper := ![(61/99 : ℚ), (265/341 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(235508249987/500000000000 : ℚ),(4710164999741/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6224921139659/10000000000000 : ℚ),(311246056983/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(907705146617/10000000000000 : ℚ),(453852573309/5000000000000 : ℚ)⟩, ⟨(96101058109/250000000000 : ℚ),(3844042324361/10000000000000 : ℚ)⟩, ⟨(7721902899979/10000000000000 : ℚ),(386095144999/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1352525722901/5000000000000 : ℚ),(2705051445803/10000000000000 : ℚ)⟩, ⟨(101241141221/200000000000 : ℚ),(5062057061051/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-13005865716401/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (135052195299571/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-176214215687924169/655810000000000000 : ℚ), (-64892929444080421/85270000000000000 : ℚ), (-700945658081/456542968750 : ℚ)]
            pairSlope := ![(4429774717636059/5123515625000000 : ℚ), (540434273632143/333085937500000 : ℚ), (1157488626831/456542968750 : ℚ)]
            pairLower := ![(1329/3232 : ℚ), (233/332 : ℚ), (1861/2048 : ℚ)]
            pairUpper := ![(61/99 : ℚ), (265/341 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(464495204157/1000000000000 : ℚ),(4644952041571/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(306936807499/500000000000 : ℚ),(6138736149981/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(434127686287/5000000000000 : ℚ),(34730214903/400000000000 : ℚ)⟩, ⟨(944145790813/2500000000000 : ℚ),(3776583163253/10000000000000 : ℚ)⟩, ⟨(7685022746337/10000000000000 : ℚ),(3842511373169/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1320171234169/5000000000000 : ℚ),(2640342468339/10000000000000 : ℚ)⟩, ⟨(1249659283309/2500000000000 : ℚ),(4998637133237/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-181318013574147/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (363480374915811/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-57470289972316303/148206250000000000 : ℚ), (-135937793163752213/158150000000000000 : ℚ), (-1200503571507/788574218750 : ℚ)]
            pairSlope := ![(20154309962670477/18525781250000000 : ℚ), (34802154017516083/19768750000000000 : ℚ), (1989077790257/788574218750 : ℚ)]
            pairLower := ![(3177/6464 : ℚ), (493/664 : ℚ), (3773/4096 : ℚ)]
            pairUpper := ![(67/99 : ℚ), (277/341 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5332882752179/10000000000000 : ℚ),(266644137609/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1682779513499/2500000000000 : ℚ),(6731118053997/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(367310082529/2500000000000 : ℚ),(1469240330117/10000000000000 : ℚ)⟩, ⟨(4475410410311/10000000000000 : ℚ),(559426301289/1250000000000 : ℚ)⟩, ⟨(4005461104871/5000000000000 : ℚ),(8010922209743/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3484872889639/10000000000000 : ℚ),(87121822241/250000000000 : ℚ)⟩, ⟨(1426259538393/2500000000000 : ℚ),(5705038153573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-73796168282519/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (29274104944623/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-46077529785776471/118565000000000000 : ℚ), (-69093099415523883/79075000000000000 : ℚ), (-616668568861/394287109375 : ℚ)]
            pairSlope := ![(999663994972863/926289062500000 : ℚ), (35004588785750331/19768750000000000 : ℚ), (1010955678236/394287109375 : ℚ)]
            pairLower := ![(3177/6464 : ℚ), (493/664 : ℚ), (3773/4096 : ℚ)]
            pairUpper := ![(67/99 : ℚ), (277/341 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5271154877321/10000000000000 : ℚ),(2635577438661/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(415825354327/625000000000 : ℚ),(6653205669233/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1417975197373/10000000000000 : ℚ),(708987598687/5000000000000 : ℚ)⟩, ⟨(551158897531/1250000000000 : ℚ),(4409271180249/10000000000000 : ℚ)⟩, ⟨(7978088643527/10000000000000 : ℚ),(997261080441/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(3417503140113/10000000000000 : ℚ),(1708751570057/5000000000000 : ℚ)⟩, ⟨(225842053493/400000000000 : ℚ),(2823025668663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell001RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0011Data) reserveBounds (by decide +kernel)

private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  covered_rational_split 3 cell0010Proof cell0011Proof

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 2 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (5/16 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (5/16 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 0 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-103963703214457/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (256087352515491/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1271219413861/30000000000000 : ℚ), (-1500257854364033/2325000000000000 : ℚ), (-2153962301561643/2285000000000000 : ℚ)]
          pairSlope := ![(1380559217557/3750000000000 : ℚ), (429475562040833/290625000000000 : ℚ), (67465265059619/35703125000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (7/11 : ℚ), (383/544 : ℚ)]
          pairUpper := ![(49/104 : ℚ), (251/328 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1528877988447/5000000000000 : ℚ),(611551195379/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1185589594979/2500000000000 : ℚ),(4742358379917/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2951239521517/10000000000000 : ℚ),(1475619760759/5000000000000 : ℚ)⟩, ⟨(3877213002733/10000000000000 : ℚ),(1938606501367/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1310808955899/10000000000000 : ℚ),(13108089559/100000000000 : ℚ)⟩, ⟨(4855787468483/10000000000000 : ℚ),(1213946867121/2500000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-41879480144541/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (102067499182759/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4933897510607/120000000000000 : ℚ), (-126435028813193/193750000000000 : ℚ), (-877634381891131/914000000000000 : ℚ)]
          pairSlope := ![(5328067705259/15000000000000 : ℚ), (143265222120537/96875000000000 : ℚ), (68013764162421/35703125000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (7/11 : ℚ), (383/544 : ℚ)]
          pairUpper := ![(49/104 : ℚ), (251/328 : ℚ), (117/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1495695719447/5000000000000 : ℚ),(598278287779/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2319715890517/5000000000000 : ℚ),(927886356207/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(2885291696151/10000000000000 : ℚ),(360661462019/1250000000000 : ℚ)⟩, ⟨(952444466343/2500000000000 : ℚ),(3809777865373/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1262401602049/10000000000000 : ℚ),(25248032041/200000000000 : ℚ)⟩, ⟨(4791259174473/10000000000000 : ℚ),(2395629587237/5000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-92682096572859/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (238220150700231/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-2672032477153/66250000000000 : ℚ), (-597294156538697/1070000000000000 : ℚ), (-1228411182100321/1320000000000000 : ℚ)]
          pairSlope := ![(582698242063/1656250000000 : ℚ), (36150631354617/26750000000000 : ℚ), (1933840846759/1031250000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (31/52 : ℚ), (179/256 : ℚ)]
          pairUpper := ![(73/160 : ℚ), (11/15 : ℚ), (3967/4352 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2725944016847/10000000000000 : ℚ),(170371501053/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2205742136113/5000000000000 : ℚ),(4411484272227/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1237193272799/5000000000000 : ℚ),(2474386545599/10000000000000 : ℚ)⟩, ⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1201843085357/10000000000000 : ℚ),(600921542679/5000000000000 : ℚ)⟩, ⟨(1082066269151/2500000000000 : ℚ),(865653015321/2000000000000 : ℚ)⟩, ⟨(3893659335953/5000000000000 : ℚ),(7787318671907/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-37255601361087/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (18948900772417/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-20714151530787/530000000000000 : ℚ), (-602458987808213/1070000000000000 : ℚ), (-125101140241069/132000000000000 : ℚ)]
          pairSlope := ![(44910139781/132500000000 : ℚ), (72167504829693/53500000000000 : ℚ), (4872850243387/2578125000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (31/52 : ℚ), (179/256 : ℚ)]
          pairUpper := ![(73/160 : ℚ), (11/15 : ℚ), (3967/4352 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2661114382933/10000000000000 : ℚ),(1330557191467/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4306568357367/10000000000000 : ℚ),(538321044671/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(482242474061/2000000000000 : ℚ),(1205606185153/5000000000000 : ℚ)⟩, ⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(231120202149/2000000000000 : ℚ),(577800505373/5000000000000 : ℚ)⟩, ⟨(1065415303023/2500000000000 : ℚ),(4261661212093/10000000000000 : ℚ)⟩, ⟨(7751336893961/10000000000000 : ℚ),(3875668446981/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (5/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-142871043717767/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (312835734983889/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-12369811184926829/72100000000000000 : ℚ), (-1500257854364033/2325000000000000 : ℚ), (-34520718743139/25156250000000 : ℚ)]
          pairSlope := ![(3280916091771747/4506250000000000 : ℚ), (429475562040833/290625000000000 : ℚ), (59676968743139/25156250000000 : ℚ)]
          pairLower := ![(443/1584 : ℚ), (7/11 : ℚ), (927/1088 : ℚ)]
          pairUpper := ![(131/208 : ℚ), (251/328 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4202089521109/10000000000000 : ℚ),(420208952111/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5793254351553/10000000000000 : ℚ),(2896627175777/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(160295409957/5000000000000 : ℚ),(64118163983/2000000000000 : ℚ)⟩, ⟨(2951239521517/10000000000000 : ℚ),(1475619760759/5000000000000 : ℚ)⟩, ⟨(1622397518483/2500000000000 : ℚ),(6489590073933/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(573973034499/2000000000000 : ℚ),(179366573281/625000000000 : ℚ)⟩, ⟨(4855787468483/10000000000000 : ℚ),(1213946867121/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-57892255644591/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (125421621884009/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-109363763882333/643750000000000 : ℚ), (-126435028813193/193750000000000 : ℚ), (-252861170123/179687500000 : ℚ)]
          pairSlope := ![(115070642770941/160937500000000 : ℚ), (143265222120537/96875000000000 : ℚ), (432548670123/179687500000 : ℚ)]
          pairLower := ![(443/1584 : ℚ), (7/11 : ℚ), (927/1088 : ℚ)]
          pairUpper := ![(131/208 : ℚ), (251/328 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4135161117469/10000000000000 : ℚ),(413516111747/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5700982812909/10000000000000 : ℚ),(570098281291/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(300803932533/10000000000000 : ℚ),(150401966267/5000000000000 : ℚ)⟩, ⟨(2885291696151/10000000000000 : ℚ),(360661462019/1250000000000 : ℚ)⟩, ⟨(6437834481339/10000000000000 : ℚ),(321891724067/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2804283340137/10000000000000 : ℚ),(1402141670069/5000000000000 : ℚ)⟩, ⟨(4791259174473/10000000000000 : ℚ),(2395629587237/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-25515651754873/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (58262485472181/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-177076440626559/1182500000000000 : ℚ), (-597294156538697/1070000000000000 : ℚ), (-102800067021/75195312500 : ℚ)]
          pairSlope := ![(118699369821497/177375000000000 : ℚ), (36150631354617/26750000000000 : ℚ), (177995379521/75195312500 : ℚ)]
          pairLower := ![(225/848 : ℚ), (31/52 : ℚ), (435/512 : ℚ)]
          pairUpper := ![(3/5 : ℚ), (11/15 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234518858041/625000000000 : ℚ),(3752301728657/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5394674580757/10000000000000 : ℚ),(2697337290379/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(139057367071/5000000000000 : ℚ),(278114734143/10000000000000 : ℚ)⟩, ⟨(1237193272799/5000000000000 : ℚ),(2474386545599/10000000000000 : ℚ)⟩, ⟨(6440092409579/10000000000000 : ℚ),(322004620479/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2517725485491/10000000000000 : ℚ),(629431371373/2500000000000 : ℚ)⟩, ⟨(1082066269151/2500000000000 : ℚ),(865653015321/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-51587254388471/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (116547928281917/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-349817102837583/2365000000000000 : ℚ), (-602458987808213/1070000000000000 : ℚ), (-1054133976503/751953125000 : ℚ)]
          pairSlope := ![(58140212750243/88687500000000 : ℚ), (72167504829693/53500000000000 : ℚ), (1806087101503/751953125000 : ℚ)]
          pairLower := ![(225/848 : ℚ), (31/52 : ℚ), (435/512 : ℚ)]
          pairUpper := ![(3/5 : ℚ), (11/15 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3684803884889/10000000000000 : ℚ),(368480388489/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5297633103723/10000000000000 : ℚ),(1324408275931/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(260263539107/10000000000000 : ℚ),(65065884777/2500000000000 : ℚ)⟩, ⟨(482242474061/2000000000000 : ℚ),(1205606185153/5000000000000 : ℚ)⟩, ⟨(6387825796993/10000000000000 : ℚ),(3193912898497/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2454233831569/10000000000000 : ℚ),(245423383157/1000000000000 : ℚ)⟩, ⟨(1065415303023/2500000000000 : ℚ),(4261661212093/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 3 (1/2 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 0 (5/16 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-134200353880683/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (300743587778697/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-19067987904517/120000000000000 : ℚ), (-505265629728999/635000000000000 : ℚ), (-3702148213238053/3445000000000000 : ℚ)]
          pairSlope := ![(970371601069/1500000000000 : ℚ), (8326265869719/4960937500000 : ℚ), (3428056502653/1682128906250 : ℚ)]
          pairLower := ![(5/16 : ℚ), (5/7 : ℚ), (835/1088 : ℚ)]
          pairUpper := ![(113/208 : ℚ), (523/656 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3947069231783/10000000000000 : ℚ),(493383653973/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1113865139921/2000000000000 : ℚ),(2784662849803/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(978780846097/2000000000000 : ℚ),(2446952115243/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1925487896443/10000000000000 : ℚ),(481371974111/2500000000000 : ℚ)⟩, ⟨(5423931469181/10000000000000 : ℚ),(2711965734591/5000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-54315825707889/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (120433942564529/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-15054662328809/96000000000000 : ℚ), (-3077404282008541/3810000000000000 : ℚ), (-7559127624425253/6890000000000000 : ℚ)]
          pairSlope := ![(18973062553289/30000000000000 : ℚ), (50178382834237/29765625000000 : ℚ), (55411349527237/26914062500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (5/7 : ℚ), (835/1088 : ℚ)]
          pairUpper := ![(113/208 : ℚ), (523/656 : ℚ), (237/256 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(969925459069/2500000000000 : ℚ),(3879701836277/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5474270116569/10000000000000 : ℚ),(547427011657/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(2414784333891/5000000000000 : ℚ),(4829568667783/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(933816520151/5000000000000 : ℚ),(1867633040303/10000000000000 : ℚ)⟩, ⟨(2681415345243/5000000000000 : ℚ),(5362830690487/10000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-157123745725789/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (66427597982709/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-15380178062081/58000000000000 : ℚ), (-1081558217856343/1200000000000000 : ℚ), (-3472261710744321/3010000000000000 : ℚ)]
          pairSlope := ![(7875185422013/9062500000000 : ℚ), (4354257324951919/2400000000000000 : ℚ), (50007608298401/23515625000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (58/77 : ℚ), (1739/2176 : ℚ)]
          pairUpper := ![(8/13 : ℚ), (34/41 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288830414937/625000000000 : ℚ),(4621286638993/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6150703516917/10000000000000 : ℚ),(3075351758459/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(93059479759/200000000000 : ℚ),(4652973987951/10000000000000 : ℚ)⟩, ⟨(1091842163309/2000000000000 : ℚ),(2729605408273/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1347925588859/5000000000000 : ℚ),(2695851177719/10000000000000 : ℚ)⟩, ⟨(6032212925217/10000000000000 : ℚ),(3016106462609/5000000000000 : ℚ)⟩, ⟨(4200417417049/5000000000000 : ℚ),(8400834834099/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-63779755226261/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (133394947265811/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-45936089094731/174000000000000 : ℚ), (-1100420524301921/1200000000000000 : ℚ), (-3549329575890353/3010000000000000 : ℚ)]
          pairSlope := ![(23288003032879/27187500000000 : ℚ), (4383483381768953/2400000000000000 : ℚ), (50581952013099/23515625000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (58/77 : ℚ), (1739/2176 : ℚ)]
          pairUpper := ![(8/13 : ℚ), (34/41 : ℚ), (15/16 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2277848400937/5000000000000 : ℚ),(7289114883/16000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60634066939/100000000000 : ℚ),(6063406693901/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2293757451301/5000000000000 : ℚ),(4587514902603/10000000000000 : ℚ)⟩, ⟨(5398360711479/10000000000000 : ℚ),(134959017787/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1315598136719/5000000000000 : ℚ),(2631196273439/10000000000000 : ℚ)⟩, ⟨(5976011380831/10000000000000 : ℚ),(186750355651/312500000000 : ℚ)⟩, ⟨(4186884826713/5000000000000 : ℚ),(8373769653427/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-123236760370787/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (285030707419989/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-73598675881267/479375000000000 : ℚ), (-213189621213617/298600000000000 : ℚ), (-4937741285159117/4640000000000000 : ℚ)]
          pairSlope := ![(7546947707057/11984375000000 : ℚ), (117082706481741/74650000000000 : ℚ), (18358955497883/9062500000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (71/104 : ℚ), (391/512 : ℚ)]
          pairUpper := ![(1867/3520 : ℚ), (127/165 : ℚ), (8039/8704 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3624610599139/10000000000000 : ℚ),(181230529957/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5278346433703/10000000000000 : ℚ),(659793304213/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(445982213253/1250000000000 : ℚ),(142714308241/400000000000 : ℚ)⟩, ⟨(2414450769949/5000000000000 : ℚ),(4828901539899/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1804780820557/10000000000000 : ℚ),(902390410279/5000000000000 : ℚ)⟩, ⟨(4932458014669/10000000000000 : ℚ),(493245801467/1000000000000 : ℚ)⟩, ⟨(1613743443199/2000000000000 : ℚ),(2017179303999/2500000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-9959959229953/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (113961654298789/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-23225073804503/153400000000000 : ℚ), (-84367216650887/116640625000000 : ℚ), (-3024064893267887/2784000000000000 : ℚ)]
          pairSlope := ![(2948635082987/4793750000000 : ℚ), (586835167047987/373250000000000 : ℚ), (11126418132233/5437500000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (71/104 : ℚ), (391/512 : ℚ)]
          pairUpper := ![(1867/3520 : ℚ), (127/165 : ℚ), (8039/8704 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(355712829641/1000000000000 : ℚ),(3557128296411/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5180075195399/10000000000000 : ℚ),(25900375977/50000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(2382120324057/5000000000000 : ℚ),(952848129623/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(874227682067/5000000000000 : ℚ),(349691072827/2000000000000 : ℚ)⟩, ⟨(973664602843/2000000000000 : ℚ),(608540376777/1250000000000 : ℚ)⟩, ⟨(8036716569359/10000000000000 : ℚ),(100458957117/125000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-146733697555817/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (63626937001047/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-451254122832533/1745000000000000 : ℚ), (-22689657159180367/27490000000000000 : ℚ), (-43498449187649/38015625000000 : ℚ)]
          pairSlope := ![(1860161520723/2181250000000 : ℚ), (590042778291681/343625000000000 : ℚ), (25137941748923/11879882812500 : ℚ)]
          pairLower := ![(13/32 : ℚ), (151/208 : ℚ), (815/1024 : ℚ)]
          pairUpper := ![(133/220 : ℚ), (133/165 : ℚ), (509/544 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2157848493467/5000000000000 : ℚ),(863139397387/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1472845763913/2500000000000 : ℚ),(5891383055653/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(4211790428431/10000000000000 : ℚ),(263236901777/625000000000 : ℚ)⟩, ⟨(5399029005609/10000000000000 : ℚ),(539902900561/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(513911324729/2000000000000 : ℚ),(1284778311823/5000000000000 : ℚ)⟩, ⟨(279359076001/500000000000 : ℚ),(5587181520021/10000000000000 : ℚ)⟩, ⟨(8356433917247/10000000000000 : ℚ),(130569279957/156250000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-59486807799479/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (127609094303911/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-898018484784431/3490000000000000 : ℚ), (-2881000153318993/3436250000000000 : ℚ), (-28452726093367007/24330000000000000 : ℚ)]
          pairSlope := ![(3664962067767/4362500000000 : ℚ), (296523015616971/171812500000000 : ℚ), (50845989244957/23759765625000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (151/208 : ℚ), (815/1024 : ℚ)]
          pairUpper := ![(133/220 : ℚ), (133/165 : ℚ), (509/544 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4249057699961/10000000000000 : ℚ),(2124528849981/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116008267549/200000000000 : ℚ),(5800413377451/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(4144884507273/10000000000000 : ℚ),(2072442253637/5000000000000 : ℚ)⟩, ⟨(1067550771991/2000000000000 : ℚ),(1334438464989/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(125285163687/500000000000 : ℚ),(2505703273741/10000000000000 : ℚ)⟩, ⟨(5527276188471/10000000000000 : ℚ),(690909523559/1250000000000 : ℚ)⟩, ⟨(130135850059/156250000000 : ℚ),(8328694403777/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 0 (5/16 : ℚ)
    (.split 1 (3/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-173324550135451/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (14132280936177/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1458938975149127/4570000000000000 : ℚ), (-534507930743661/625000000000000 : ℚ), (-8717816819395331/6190000000000000 : ℚ)]
            pairSlope := ![(27920280093237/28562500000000 : ℚ), (1099187375922389/625000000000000 : ℚ), (29030861427561/12089843750000 : ℚ)]
            pairLower := ![(125/288 : ℚ), (21/29 : ℚ), (7813/8704 : ℚ)]
            pairUpper := ![(37/56 : ℚ), (34/41 : ℚ), (31/32 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1019556177267/2000000000000 : ℚ),(79652826349/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6542722655637/10000000000000 : ℚ),(3271361327819/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1050261191813/10000000000000 : ℚ),(525130595907/5000000000000 : ℚ)⟩, ⟨(836657092723/2000000000000 : ℚ),(65363835369/156250000000 : ℚ)⟩, ⟨(7470800570541/10000000000000 : ℚ),(3735400285271/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(6032212925217/10000000000000 : ℚ),(3016106462609/5000000000000 : ℚ)⟩, ⟨(4589249150787/5000000000000 : ℚ),(367139932063/400000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-70483965991779/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (142155060513983/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-145750802876581/457000000000000 : ℚ), (-271664884803067/312500000000000 : ℚ), (-8943299479054869/6190000000000000 : ℚ)]
            pairSlope := ![(34521468310791/35703125000000 : ℚ), (1105589697565691/625000000000000 : ℚ), (14733647264281/6044921875000 : ℚ)]
            pairLower := ![(125/288 : ℚ), (21/29 : ℚ), (7813/8704 : ℚ)]
            pairUpper := ![(37/56 : ℚ), (34/41 : ℚ), (31/32 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5034568999411/10000000000000 : ℚ),(1258642249853/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3230796829863/5000000000000 : ℚ),(6461593659727/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1007333308169/10000000000000 : ℚ),(100733330817/1000000000000 : ℚ)⟩, ⟨(4116314664993/10000000000000 : ℚ),(2058157332497/5000000000000 : ℚ)⟩, ⟨(743056932507/1000000000000 : ℚ),(7430569325071/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(5976011380831/10000000000000 : ℚ),(186750355651/312500000000 : ℚ)⟩, ⟨(286373112233/312500000000 : ℚ),(9163939591457/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-190967174624359/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (375542266177449/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-124468202083203/295000000000000 : ℚ), (-534507930743661/625000000000000 : ℚ), (-13782155994281/8701171875000 : ℚ)]
            pairSlope := ![(5324245221813/4609375000000 : ℚ), (1099187375922389/625000000000000 : ℚ), (22483327869281/8701171875000 : ℚ)]
            pairLower := ![(95/192 : ℚ), (21/29 : ℚ), (16517/17408 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (34/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5616681606597/10000000000000 : ℚ),(2808340803299/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6954486410693/10000000000000 : ℚ),(3477243205347/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(59841215739/400000000000 : ℚ),(374007598369/2500000000000 : ℚ)⟩, ⟨(836657092723/2000000000000 : ℚ),(65363835369/156250000000 : ℚ)⟩, ⟨(4338725650903/5000000000000 : ℚ),(8677451301807/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(6032212925217/10000000000000 : ℚ),(3016106462609/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-77798026160257/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (30274604369449/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-49984214590047/118000000000000 : ℚ), (-271664884803067/312500000000000 : ℚ), (-7084585820359/4350585937500 : ℚ)]
            pairSlope := ![(26458072279149/23046875000000 : ℚ), (1105589697565691/625000000000000 : ℚ), (11435171757859/4350585937500 : ℚ)]
            pairLower := ![(95/192 : ℚ), (21/29 : ℚ), (16517/17408 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (34/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1389250467147/2500000000000 : ℚ),(5557001868589/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6880591902147/10000000000000 : ℚ),(1720147975537/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(72215685807/500000000000 : ℚ),(1444313716141/10000000000000 : ℚ)⟩, ⟨(4116314664993/10000000000000 : ℚ),(2058157332497/5000000000000 : ℚ)⟩, ⟨(1730937135109/2000000000000 : ℚ),(4327342837773/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(5976011380831/10000000000000 : ℚ),(186750355651/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-169506546971073/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (348386632353873/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1015663774882111/2995000000000000 : ℚ), (-24923972489123/30000000000000 : ℚ), (-3566727807498493/2605000000000000 : ℚ)]
            pairSlope := ![(189808000028023/187187500000000 : ℚ), (259126897904987/150000000000000 : ℚ), (19210303721643/8140625000000 : ℚ)]
            pairLower := ![(271/608 : ℚ), (5/7 : ℚ), (1923/2176 : ℚ)]
            pairUpper := ![(35/52 : ℚ), (65/79 : ℚ), (185/192 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2492743337809/5000000000000 : ℚ),(4985486675619/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6451604302849/10000000000000 : ℚ),(129032086057/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(564218634657/5000000000000 : ℚ),(225687453863/2000000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(3581253518609/5000000000000 : ℚ),(7162507037219/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3433797593541/10000000000000 : ℚ),(1716898796771/5000000000000 : ℚ)⟩, ⟨(5905720869721/10000000000000 : ℚ),(2952860434861/5000000000000 : ℚ)⟩, ⟨(9045870147183/10000000000000 : ℚ),(565366884199/625000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-68902913714093/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (140117505033627/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6094589413012907/17970000000000000 : ℚ), (-33762643441033/40000000000000 : ℚ), (-7314206033340507/5210000000000000 : ℚ)]
            pairSlope := ![(563836941382637/561562500000000 : ℚ), (347334147550243/200000000000000 : ℚ), (48723084143601/20351562500000 : ℚ)]
            pairLower := ![(271/608 : ℚ), (5/7 : ℚ), (1923/2176 : ℚ)]
            pairUpper := ![(35/52 : ℚ), (65/79 : ℚ), (185/192 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2460818346931/5000000000000 : ℚ),(4921636693863/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(796122187691/1250000000000 : ℚ),(6368977501529/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1083753983757/10000000000000 : ℚ),(541876991879/5000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(711837857621/1000000000000 : ℚ),(7118378576211/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(420811829641/1250000000000 : ℚ),(3366494637129/10000000000000 : ℚ)⟩, ⟨(5848402171871/10000000000000 : ℚ),(182762567871/312500000000 : ℚ)⟩, ⟨(1128635969789/1250000000000 : ℚ),(9029087758313/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-189607974421387/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (373857100527303/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15737758046355817/34530000000000000 : ℚ), (-24923972489123/30000000000000 : ℚ), (-1409109205449/898437500000 : ℚ)]
            pairSlope := ![(130609727684917/107906250000000 : ℚ), (259126897904987/150000000000000 : ℚ), (2307546705449/898437500000 : ℚ)]
            pairLower := ![(623/1216 : ℚ), (5/7 : ℚ), (4099/4352 : ℚ)]
            pairUpper := ![(19/26 : ℚ), (65/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5576705130039/10000000000000 : ℚ),(139417628251/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3461639819697/5000000000000 : ℚ),(1384655927879/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(65744142459/400000000000 : ℚ),(410900890369/2500000000000 : ℚ)⟩, ⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(2126720385883/2500000000000 : ℚ),(8506881543533/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(428752517453/1000000000000 : ℚ),(4287525174531/10000000000000 : ℚ)⟩, ⟨(5905720869721/10000000000000 : ℚ),(2952860434861/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-77234085345673/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (150673835914481/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-988864039270273/2158125000000000 : ℚ), (-33762643441033/40000000000000 : ℚ), (-15932626872111/9882812500000 : ℚ)]
            pairSlope := ![(324960208497301/269765625000000 : ℚ), (347334147550243/200000000000000 : ℚ), (25815439372111/9882812500000 : ℚ)]
            pairLower := ![(623/1216 : ℚ), (5/7 : ℚ), (4099/4352 : ℚ)]
            pairUpper := ![(19/26 : ℚ), (65/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(689590047729/1250000000000 : ℚ),(5516720381833/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1369762144677/2000000000000 : ℚ),(3424405361693/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1589552210121/10000000000000 : ℚ),(794776105061/5000000000000 : ℚ)⟩, ⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(265045148213/312500000000 : ℚ),(8481444742817/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4220808959087/10000000000000 : ℚ),(263800559943/625000000000 : ℚ)⟩, ⟨(5848402171871/10000000000000 : ℚ),(182762567871/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-157754516769367/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (332976891935133/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5831293317259017/19925000000000000 : ℚ), (-14914753558513199/20495000000000000 : ℚ), (-153496519849/104736328125 : ℚ)]
            pairSlope := ![(1150250166988571/1245312500000000 : ℚ), (1625563516862439/1024750000000000 : ℚ), (258232847974/104736328125 : ℚ)]
            pairLower := ![(717/1696 : ℚ), (223/322 : ℚ), (3667/4096 : ℚ)]
            pairUpper := ![(7/11 : ℚ), (127/165 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4639838728509/10000000000000 : ℚ),(463983872851/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6166238739539/10000000000000 : ℚ),(308311936977/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6114091703/62500000000 : ℚ),(978254672481/10000000000000 : ℚ)⟩, ⟨(3708619492657/10000000000000 : ℚ),(1854309746329/5000000000000 : ℚ)⟩, ⟨(7417671520259/10000000000000 : ℚ),(370883576013/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2951239521517/10000000000000 : ℚ),(1475619760759/5000000000000 : ℚ)⟩, ⟨(4932458014669/10000000000000 : ℚ),(493245801467/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-64040549363459/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (133741793762863/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1453974502562397/4981250000000000 : ℚ), (-15115037604694313/20495000000000000 : ℚ), (-525295119249/349121093750 : ℚ)]
            pairSlope := ![(283958167105261/311328125000000 : ℚ), (1304028292184079/819800000000000 : ℚ), (874416212999/349121093750 : ℚ)]
            pairLower := ![(717/1696 : ℚ), (223/322 : ℚ), (3667/4096 : ℚ)]
            pairUpper := ![(7/11 : ℚ), (127/165 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4574324954531/10000000000000 : ℚ),(1143581238633/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3039586221883/5000000000000 : ℚ),(6079172443767/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(937036690283/10000000000000 : ℚ),(234259172571/2500000000000 : ℚ)⟩, ⟨(36411177703/100000000000 : ℚ),(3641117770301/10000000000000 : ℚ)⟩, ⟨(3688375680501/5000000000000 : ℚ),(7376751361003/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2885291696151/10000000000000 : ℚ),(360661462019/1250000000000 : ℚ)⟩, ⟨(973664602843/2000000000000 : ℚ),(608540376777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-179108922442767/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (360685753137387/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2701197500745373/6554375000000000 : ℚ), (-63770689199915781/76070000000000000 : ℚ), (-1353934826519/904541015625 : ℚ)]
            pairSlope := ![(1853495358302159/1638593750000000 : ℚ), (3296041830591741/1901750000000000 : ℚ), (2258475842144/904541015625 : ℚ)]
            pairLower := ![(1701/3392 : ℚ), (473/644 : ℚ), (7451/8192 : ℚ)]
            pairUpper := ![(145/209 : ℚ), (133/165 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5267909483609/10000000000000 : ℚ),(526790948361/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(166984144971/250000000000 : ℚ),(6679365798841/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(193901372013/1250000000000 : ℚ),(310242195221/2000000000000 : ℚ)⟩, ⟨(2173217744653/5000000000000 : ℚ),(4346435489307/10000000000000 : ℚ)⟩, ⟨(1548304831571/2000000000000 : ℚ),(241922629933/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(149059144679/400000000000 : ℚ),(232904913561/625000000000 : ℚ)⟩, ⟨(279359076001/500000000000 : ℚ),(5587181520021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-72880525176967/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (145212185934849/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-112746416641292141/272662000000000000 : ℚ), (-16198910694573759/19017500000000000 : ℚ), (-278109320678/180908203125 : ℚ)]
            pairSlope := ![(2991324105037037/2662714843750000 : ℚ), (1325478902463177/760700000000000 : ℚ), (459017523803/180908203125 : ℚ)]
            pairLower := ![(1701/3392 : ℚ), (473/644 : ℚ), (7451/8192 : ℚ)]
            pairUpper := ![(145/209 : ℚ), (133/165 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5205751798353/10000000000000 : ℚ),(2602875899177/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6600553906129/10000000000000 : ℚ),(660055390613/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(374647898829/2500000000000 : ℚ),(1498591595317/10000000000000 : ℚ)⟩, ⟨(2139942017413/5000000000000 : ℚ),(4279884034827/10000000000000 : ℚ)⟩, ⟨(963114047623/1250000000000 : ℚ),(1540982476197/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(914744333791/2500000000000 : ℚ),(731795467033/2000000000000 : ℚ)⟩, ⟨(5527276188471/10000000000000 : ℚ),(690909523559/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-156901905519013/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (331842654343233/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-11495609153661703/36392500000000000 : ℚ), (-14554873739137329/19355000000000000 : ℚ), (-4803923106411829/3522500000000000 : ℚ)]
            pairSlope := ![(55175250697303/56863281250000 : ℚ), (7858760852927699/4838750000000000 : ℚ), (16195637521989/6879882812500 : ℚ)]
            pairLower := ![(513/1184 : ℚ), (71/104 : ℚ), (903/1024 : ℚ)]
            pairUpper := ![(289/440 : ℚ), (255/319 : ℚ), (2095/2176 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1153690481757/2500000000000 : ℚ),(4614761927029/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6145234339689/10000000000000 : ℚ),(614523433969/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1045363396963/10000000000000 : ℚ),(261340849241/2500000000000 : ℚ)⟩, ⟨(445982213253/1250000000000 : ℚ),(142714308241/400000000000 : ℚ)⟩, ⟨(7121099318001/10000000000000 : ℚ),(3560549659001/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3214415021427/10000000000000 : ℚ),(803603755357/2500000000000 : ℚ)⟩, ⟨(5462904933641/10000000000000 : ℚ),(2731452466821/5000000000000 : ℚ)⟩, ⟨(1805293687647/2000000000000 : ℚ),(2256617109559/2500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-63688039346733/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (133272846038321/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-574092773522979/1819625000000000 : ℚ), (-3690112075571813/4838750000000000 : ℚ), (-3940234294553367/2818000000000000 : ℚ)]
            pairSlope := ![(873020070040921/909812500000000 : ℚ), (7886235655221781/4838750000000000 : ℚ), (16429630263391/6879882812500 : ℚ)]
            pairLower := ![(513/1184 : ℚ), (71/104 : ℚ), (903/1024 : ℚ)]
            pairUpper := ![(289/440 : ℚ), (255/319 : ℚ), (2095/2176 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2274572833811/5000000000000 : ℚ),(4549145667623/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1211571327621/2000000000000 : ℚ),(3028928319053/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(250637229431/2500000000000 : ℚ),(40101956709/400000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(3538233067039/5000000000000 : ℚ),(7076466134079/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3147561374827/10000000000000 : ℚ),(786890343707/2500000000000 : ℚ)⟩, ⟨(1080416264627/2000000000000 : ℚ),(42203760337/78125000000 : ℚ)⟩, ⟨(2252340953031/2500000000000 : ℚ),(72074910497/80000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-175281726974537/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (355813726920021/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-116825595112659739/280570000000000000 : ℚ), (-14554873739137329/19355000000000000 : ℚ), (-925392646971/590820312500 : ℚ)]
            pairSlope := ![(1003603848988961/876781250000000 : ℚ), (7858760852927699/4838750000000000 : ℚ), (1516212959471/590820312500 : ℚ)]
            pairLower := ![(1169/2368 : ℚ), (71/104 : ℚ), (1927/2048 : ℚ)]
            pairUpper := ![(39/55 : ℚ), (255/319 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2577672455507/5000000000000 : ℚ),(1031068982203/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6589143091111/10000000000000 : ℚ),(823642886389/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1486854923877/10000000000000 : ℚ),(743427461939/5000000000000 : ℚ)⟩, ⟨(445982213253/1250000000000 : ℚ),(142714308241/400000000000 : ℚ)⟩, ⟨(530236690033/625000000000 : ℚ),(8483787040529/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(39527120467/100000000000 : ℚ),(3952712046701/10000000000000 : ℚ)⟩, ⟨(5462904933641/10000000000000 : ℚ),(2731452466821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-14258938542581/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (143193419100171/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3664267895379777/8767812500000000 : ℚ), (-3690112075571813/4838750000000000 : ℚ), (-951186198931/590820312500 : ℚ)]
            pairSlope := ![(997174103405689/876781250000000 : ℚ), (7886235655221781/4838750000000000 : ℚ), (1542006511431/590820312500 : ℚ)]
            pairLower := ![(1169/2368 : ℚ), (71/104 : ℚ), (1927/2048 : ℚ)]
            pairUpper := ![(39/55 : ℚ), (255/319 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127311951273/250000000000 : ℚ),(5092478050921/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(635624197/976562500 : ℚ),(6508791777281/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(89705744187/625000000000 : ℚ),(1435291906993/10000000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(1057249186071/1250000000000 : ℚ),(8457993488569/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3885351129119/10000000000000 : ℚ),(24283444557/62500000000 : ℚ)⟩, ⟨(1080416264627/2000000000000 : ℚ),(42203760337/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (5/16 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 1 (1/8 : ℚ)
      (.split 0 (7/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-93078110709497/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (238860527197581/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-45314444370657/1262500000000000 : ℚ), (-966631855000993/1842500000000000 : ℚ), (-55104098763139/51250000000000 : ℚ)]
            pairSlope := ![(49915827776197/157812500000000 : ℚ), (299480997279803/230312500000000 : ℚ), (327070148221/160156250000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (97/167 : ℚ), (243/320 : ℚ)]
            pairUpper := ![(717/1696 : ℚ), (23/32 : ℚ), (479/512 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1368795745727/5000000000000 : ℚ),(547518298291/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4423343096251/10000000000000 : ℚ),(1105835774063/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2306477436571/10000000000000 : ℚ),(576619359143/2500000000000 : ℚ)⟩, ⟨(4755892147231/10000000000000 : ℚ),(148621629601/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(6114091703/62500000000 : ℚ),(978254672481/10000000000000 : ℚ)⟩, ⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(4176831888831/5000000000000 : ℚ),(8353663777663/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-37417742233449/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (95006694509397/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-175100109209751/5050000000000000 : ℚ), (-389553764397681/737000000000000 : ℚ), (-495084502255503/451000000000000 : ℚ)]
            pairSlope := ![(47922026225339/157812500000000 : ℚ), (149295455727779/115156250000000 : ℚ), (363499705963/176171875000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (97/167 : ℚ), (243/320 : ℚ)]
            pairUpper := ![(717/1696 : ℚ), (23/32 : ℚ), (479/512 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(334086984227/1250000000000 : ℚ),(2672695873817/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4318486114063/10000000000000 : ℚ),(269905382129/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(2244667267477/10000000000000 : ℚ),(1122333633739/5000000000000 : ℚ)⟩, ⟨(4690885280189/10000000000000 : ℚ),(469088528019/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(937036690283/10000000000000 : ℚ),(234259172571/2500000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(8325882339819/10000000000000 : ℚ),(416294116991/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-81472647030477/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (219649032943857/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-90106915323727/2602500000000000 : ℚ), (-4500344998807/10000000000000 : ℚ), (-76200721208289/72500000000000 : ℚ)]
            pairSlope := ![(19918428658871/65062500000000 : ℚ), (739677181953/625000000000 : ℚ), (1825727081321/906250000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (13/24 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(1493/3616 : ℚ), (11/16 : ℚ), (149/160 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(299531790553/1250000000000 : ℚ),(95850172977/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(813514936829/2000000000000 : ℚ),(2033787342073/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(458896501033/5000000000000 : ℚ),(917793002067/10000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩, ⟨(8250475358637/10000000000000 : ℚ),(4125237679319/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-1306865235761/3200000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (87150139219737/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-115950950838577/3470000000000000 : ℚ), (-31650824127791/70000000000000 : ℚ), (-311069406288291/290000000000000 : ℚ)]
            pairSlope := ![(3979657467727/13554687500000 : ℚ), (2574142848159/2187500000000 : ℚ), (3687802678207/1812500000000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (13/24 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(1493/3616 : ℚ), (11/16 : ℚ), (149/160 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2333687921/10000000000 : ℚ),(2333687921001/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3961369964533/10000000000000 : ℚ),(1980684982267/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(219521125129/2500000000000 : ℚ),(878084500517/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(8221144578087/10000000000000 : ℚ),(1027643072261/1250000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (7/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-82204007276899/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (220888441158561/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5684138260249/147500000000000 : ℚ), (-4561852360773223/9497500000000000 : ℚ), (-403710999233529/440200000000000 : ℚ)]
            pairSlope := ![(6221725628421/18437500000000 : ℚ), (11702261276254281/9497500000000000 : ℚ), (1997928976063/1074707031250 : ℚ)]
            pairLower := ![(1/8 : ℚ), (44/79 : ℚ), (111/160 : ℚ)]
            pairUpper := ![(411/928 : ℚ), (233/332 : ℚ), (1861/2048 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2417764919907/10000000000000 : ℚ),(604441229977/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4090526688121/10000000000000 : ℚ),(2045263344061/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(2059344859627/10000000000000 : ℚ),(514836214907/2500000000000 : ℚ)⟩, ⟨(3726044947853/10000000000000 : ℚ),(1863022473927/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(277289479119/2500000000000 : ℚ),(1109157916477/10000000000000 : ℚ)⟩, ⟨(96101058109/250000000000 : ℚ),(3844042324361/10000000000000 : ℚ)⟩, ⟨(7721902899979/10000000000000 : ℚ),(386095144999/500000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-32970372188149/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (87656404632599/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-110027857086929/2950000000000000 : ℚ), (-18355143689925223/37990000000000000 : ℚ), (-20551653052008367/22010000000000000 : ℚ)]
            pairSlope := ![(29929468593031/92187500000000 : ℚ), (1164934677918987/949750000000000 : ℚ), (4026479109801/2149414062500 : ℚ)]
            pairLower := ![(1/8 : ℚ), (44/79 : ℚ), (111/160 : ℚ)]
            pairUpper := ![(411/928 : ℚ), (233/332 : ℚ), (1861/2048 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1177513292433/5000000000000 : ℚ),(2355026584867/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1992191014377/5000000000000 : ℚ),(796876405751/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(999977811671/5000000000000 : ℚ),(1999955623343/10000000000000 : ℚ)⟩, ⟨(457317954567/1250000000000 : ℚ),(3658543636537/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1064898157359/10000000000000 : ℚ),(13311226967/125000000000 : ℚ)⟩, ⟨(944145790813/2500000000000 : ℚ),(3776583163253/10000000000000 : ℚ)⟩, ⟨(7685022746337/10000000000000 : ℚ),(3842511373169/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-14500965055669/40000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (204099412965561/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-18380185286327/497500000000000 : ℚ), (-16675919346459499/40590000000000000 : ℚ), (-629039466889249/697500000000000 : ℚ)]
            pairSlope := ![(20193403697619/62187500000000 : ℚ), (56807792599417/50737500000000 : ℚ), (802416110069/435937500000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (83/160 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(841/1952 : ℚ), (112/167 : ℚ), (1159/1280 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1066247430563/5000000000000 : ℚ),(2132494861127/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3779618758621/10000000000000 : ℚ),(1889809379311/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(257391203967/2500000000000 : ℚ),(1029564815869/10000000000000 : ℚ)⟩, ⟨(1700294670119/5000000000000 : ℚ),(3400589340239/10000000000000 : ℚ)⟩, ⟨(382409227651/500000000000 : ℚ),(7648184553021/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-29012692086179/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (16161165291887/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-71077423201281/1990000000000000 : ℚ), (-5575699908784967/13530000000000000 : ℚ), (-2561040910775941/2790000000000000 : ℚ)]
            pairSlope := ![(3880703946463/12437500000000 : ℚ), (93990669029641/84562500000000 : ℚ), (4041687539899/2179687500000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (83/160 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(841/1952 : ℚ), (112/167 : ℚ), (1159/1280 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2072335149011/10000000000000 : ℚ),(518083787253/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(229562006987/625000000000 : ℚ),(3672992111793/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(197423795693/2000000000000 : ℚ),(493559489233/5000000000000 : ℚ)⟩, ⟨(41666716691/125000000000 : ℚ),(3333337335281/10000000000000 : ℚ)⟩, ⟨(7610304472999/10000000000000 : ℚ),(7610304473/10000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (1/8 : ℚ)
      (.split 0 (7/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-117674923259861/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (276862144732497/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1748377320517887/16925000000000000 : ℚ), (-966631855000993/1842500000000000 : ℚ), (-430630460681/300781250000 : ℚ)]
            pairSlope := ![(1135958281261791/2115625000000000 : ℚ), (299480997279803/230312500000000 : ℚ), (731411710681/300781250000 : ℚ)]
            pairLower := ![(47/208 : ℚ), (97/167 : ℚ), (563/640 : ℚ)]
            pairUpper := ![(113/212 : ℚ), (23/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34610271547/100000000000 : ℚ),(3461027154701/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1025415350861/2000000000000 : ℚ),(2563538377153/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(90128722711/5000000000000 : ℚ),(180257445423/10000000000000 : ℚ)⟩, ⟨(2306477436571/10000000000000 : ℚ),(576619359143/2500000000000 : ℚ)⟩, ⟨(282974126291/400000000000 : ℚ),(1768588289319/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1828963223741/10000000000000 : ℚ),(914481611871/5000000000000 : ℚ)⟩, ⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-47511615952469/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (110601052356157/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-343156983815699/3385000000000000 : ℚ), (-389553764397681/737000000000000 : ℚ), (-20087720407/13671875000 : ℚ)]
            pairSlope := ![(110583239914771/211562500000000 : ℚ), (149295455727779/115156250000000 : ℚ), (33759595407/13671875000 : ℚ)]
            pairLower := ![(47/208 : ℚ), (97/167 : ℚ), (563/640 : ℚ)]
            pairUpper := ![(113/212 : ℚ), (23/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1696843426873/5000000000000 : ℚ),(3393686853747/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5027320561643/10000000000000 : ℚ),(1256830140411/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167338140299/10000000000000 : ℚ),(1673381403/100000000000 : ℚ)⟩, ⟨(2244667267477/10000000000000 : ℚ),(1122333633739/5000000000000 : ℚ)⟩, ⟨(7029155604183/10000000000000 : ℚ),(878644450523/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1772319851689/10000000000000 : ℚ),(177231985169/1000000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-103751267512843/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (10230310212669/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-333342510431289/3550000000000000 : ℚ), (-4500344998807/10000000000000 : ℚ), (-1776966636423/1250000000000 : ℚ)]
            pairSlope := ![(55995460143647/110937500000000 : ℚ), (739677181953/625000000000 : ℚ), (3026966636423/1250000000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (13/24 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(58/113 : ℚ), (11/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3051507868023/10000000000000 : ℚ),(381438483503/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4736254728087/10000000000000 : ℚ),(592031841011/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(412936995811/2500000000000 : ℚ),(330349596649/2000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-41792322044617/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (20386454414997/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-326535151491411/3550000000000000 : ℚ), (-31650824127791/70000000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
            pairSlope := ![(13602531555737/27734375000000 : ℚ), (2574142848159/2187500000000 : ℚ), (1536683753763/625000000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (13/24 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(58/113 : ℚ), (11/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(373145732541/1250000000000 : ℚ),(2985165860329/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4633285094317/10000000000000 : ℚ),(2316642547159/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(798787512791/5000000000000 : ℚ),(1597575025583/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 0 (7/16 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-113359241144513/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (54084968168643/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-22171753940094181/168050000000000000 : ℚ), (-4561852360773223/9497500000000000 : ℚ), (-416893359157/306250000000 : ℚ)]
            pairSlope := ![(50750484718383/82055664062500 : ℚ), (11702261276254281/9497500000000000 : ℚ), (723143359157/306250000000 : ℚ)]
            pairLower := ![(457/1808 : ℚ), (44/79 : ℚ), (271/320 : ℚ)]
            pairUpper := ![(133/232 : ℚ), (233/332 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1667047663889/5000000000000 : ℚ),(3334095327779/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2503933711511/5000000000000 : ℚ),(5007867423023/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(24397087827/1000000000000 : ℚ),(243970878271/10000000000000 : ℚ)⟩, ⟨(2059344859627/10000000000000 : ℚ),(514836214907/2500000000000 : ℚ)⟩, ⟨(3192141602107/5000000000000 : ℚ),(1276856640843/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1113145348191/5000000000000 : ℚ),(2226290696383/10000000000000 : ℚ)⟩, ⟨(96101058109/250000000000 : ℚ),(3844042324361/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-45737487953273/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (107954751805857/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2731197049967623/21006250000000000 : ℚ), (-18355143689925223/37990000000000000 : ℚ), (-2137301050223/1531250000000 : ℚ)]
            pairSlope := ![(6349030285476051/10503125000000000 : ℚ), (1164934677918987/949750000000000 : ℚ), (3668551050223/1531250000000 : ℚ)]
            pairLower := ![(457/1808 : ℚ), (44/79 : ℚ), (271/320 : ℚ)]
            pairUpper := ![(133/232 : ℚ), (233/332 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(204185214077/625000000000 : ℚ),(3266963425233/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4907034172993/10000000000000 : ℚ),(2453517086497/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22775812471/1000000000000 : ℚ),(227758124711/10000000000000 : ℚ)⟩, ⟨(999977811671/5000000000000 : ℚ),(1999955623343/10000000000000 : ℚ)⟩, ⟨(395715559361/625000000000 : ℚ),(6331448949777/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2165210149573/10000000000000 : ℚ),(1082605074787/5000000000000 : ℚ)⟩, ⟨(944145790813/2500000000000 : ℚ),(3776583163253/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-100181590454771/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (50036276172843/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2638398689587109/22510000000000000 : ℚ), (-16675919346459499/40590000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
            pairSlope := ![(323262818448387/562750000000000 : ℚ), (56807792599417/50737500000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
            pairLower := ![(29/120 : ℚ), (83/160 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(67/122 : ℚ), (112/167 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(589303473263/2000000000000 : ℚ),(736629341579/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2316494267261/5000000000000 : ℚ),(4632988534523/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(216115158631/10000000000000 : ℚ),(27014394829/1250000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(99128932371/500000000000 : ℚ),(1982578647421/10000000000000 : ℚ)⟩, ⟨(1700294670119/5000000000000 : ℚ),(3400589340239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-40328254928889/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (19929035964629/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2594412761610943/22510000000000000 : ℚ), (-5575699908784967/13530000000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
            pairSlope := ![(78815727251829/140687500000000 : ℚ), (93990669029641/84562500000000 : ℚ), (3732592816247/1562500000000 : ℚ)]
            pairLower := ![(29/120 : ℚ), (83/160 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(67/122 : ℚ), (112/167 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180036852361/625000000000 : ℚ),(2880589637777/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4529326355597/10000000000000 : ℚ),(2264663177799/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(100650531347/5000000000000 : ℚ),(40260212539/2000000000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(962024599673/5000000000000 : ℚ),(1924049199347/10000000000000 : ℚ)⟩, ⟨(41666716691/125000000000 : ℚ),(3333337335281/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (1/8 : ℚ)

private def cell110LeftUpper : Fin 4 → ℚ := Function.update cell11LeftUpper 3 (1/2 : ℚ)
private def cell110RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/2 : ℚ)

private def cell1100Data : CertificateTree :=
  (.split 0 (7/16 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-123625165406841/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (285595993384551/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-227104139712079/1602500000000000 : ℚ), (-69280186584579523/101630000000000000 : ℚ), (-4056822455802083/3415000000000000 : ℚ)]
          pairSlope := ![(59285930693813/100156250000000 : ℚ), (241927215405337/158796875000000 : ℚ), (2888330667161/1333984375000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (112/167 : ℚ), (519/640 : ℚ)]
          pairUpper := ![(1701/3392 : ℚ), (533/704 : ℚ), (967/1024 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(363603427667/1000000000000 : ℚ),(3636034276671/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2644407346153/5000000000000 : ℚ),(5288814692307/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1700294670119/5000000000000 : ℚ),(3400589340239/10000000000000 : ℚ)⟩, ⟨(5678922428181/10000000000000 : ℚ),(2839461214091/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(193901372013/1250000000000 : ℚ),(310242195221/2000000000000 : ℚ)⟩, ⟨(294847399703/625000000000 : ℚ),(4717558395249/10000000000000 : ℚ)⟩, ⟨(4283626547671/5000000000000 : ℚ),(8567253095343/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-49959661275801/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (114194322526713/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-89421555126097/641000000000000 : ℚ), (-70127026872028541/101630000000000000 : ℚ), (-2074532738393311/1707500000000000 : ℚ)]
          pairSlope := ![(57792519979151/100156250000000 : ℚ), (2423078071031211/1587968750000000 : ℚ), (2923026316041/1333984375000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (112/167 : ℚ), (519/640 : ℚ)]
          pairUpper := ![(1701/3392 : ℚ), (533/704 : ℚ), (967/1024 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55758550531/156250000000 : ℚ),(713709446797/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5190651023941/10000000000000 : ℚ),(2595325511971/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(41666716691/125000000000 : ℚ),(3333337335281/10000000000000 : ℚ)⟩, ⟨(1123945625367/2000000000000 : ℚ),(1404932031709/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(374647898829/2500000000000 : ℚ),(1498591595317/10000000000000 : ℚ)⟩, ⟨(4652378201383/10000000000000 : ℚ),(581547275173/1250000000000 : ℚ)⟩, ⟨(2135688610719/2500000000000 : ℚ),(8542754442877/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-147103698171891/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (318639539412927/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-719923811758569/2950000000000000 : ℚ), (-116686379468231/146750000000000 : ℚ), (-467185986366897/372500000000000 : ℚ)]
          pairSlope := ![(75313962845753/92187500000000 : ℚ), (615364754932103/366875000000000 : ℚ), (32557346383/14550781250 : ℚ)]
          pairLower := ![(13/32 : ℚ), (239/334 : ℚ), (1071/1280 : ℚ)]
          pairUpper := ![(123/212 : ℚ), (35/44 : ℚ), (61/64 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(865315871599/2000000000000 : ℚ),(1081644839499/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(118014644227/200000000000 : ℚ),(5900732211351/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(4050968556063/10000000000000 : ℚ),(126592767377/312500000000 : ℚ)⟩, ⟨(6179661024347/10000000000000 : ℚ),(1544915256087/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(287439857827/1250000000000 : ℚ),(2299518862617/10000000000000 : ℚ)⟩, ⟨(5390902698539/10000000000000 : ℚ),(269545134927/500000000000 : ℚ)⟩, ⟨(8784248734987/10000000000000 : ℚ),(2196062183747/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-11927917968349/16000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (127817560678929/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-357724529096997/1475000000000000 : ℚ), (-1184475023298899/1467500000000000 : ℚ), (-19130885758973/14900000000000 : ℚ)]
          pairSlope := ![(37045901096039/46093750000000 : ℚ), (618071012273363/366875000000000 : ℚ), (2638363569397/1164062500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (239/334 : ℚ), (1071/1280 : ℚ)]
          pairUpper := ![(123/212 : ℚ), (35/44 : ℚ), (61/64 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212998535149/500000000000 : ℚ),(4259970702981/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5809889121769/10000000000000 : ℚ),(580988912177/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(796748839431/2000000000000 : ℚ),(995936049289/2500000000000 : ℚ)⟩, ⟨(3062412103781/5000000000000 : ℚ),(6124824207563/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2237769956681/10000000000000 : ℚ),(1118884978341/5000000000000 : ℚ)⟩, ⟨(5329571115551/10000000000000 : ℚ),(166549097361/312500000000 : ℚ)⟩, ⟨(8763187776959/10000000000000 : ℚ),(27384961803/31250000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-112122176652231/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (268562975278347/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-18048719825899/130500000000000 : ℚ), (-4064251831376129/6670000000000000 : ℚ), (-716737497339721/614000000000000 : ℚ)]
          pairSlope := ![(118471304419001/203906250000000 : ℚ), (18503940266889/13027343750000 : ℚ), (5137891282797/2398437500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (215/336 : ℚ), (45/56 : ℚ)]
          pairUpper := ![(3565/7232 : ℚ), (257/352 : ℚ), (301/320 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(659542215601/2000000000000 : ℚ),(1648855539003/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124334710777/250000000000 : ℚ),(4973388431081/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(748872359843/2500000000000 : ℚ),(2995489439373/10000000000000 : ℚ)⟩, ⟨(86573732181/156250000000 : ℚ),(1108143771917/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(18512839167/125000000000 : ℚ),(1481027133361/10000000000000 : ℚ)⟩, ⟨(1069286909919/2500000000000 : ℚ),(4277147639677/10000000000000 : ℚ)⟩, ⟨(2119164183867/2500000000000 : ℚ),(8476656735469/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-45229173326733/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (107189704033467/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-177569643207217/1305000000000000 : ℚ), (-2052727295833371/3335000000000000 : ℚ), (-183200900168999/153500000000000 : ℚ)]
          pairSlope := ![(115417698129371/203906250000000 : ℚ), (36990143142183/26054687500000 : ℚ), (20792024117823/9593750000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (215/336 : ℚ), (45/56 : ℚ)]
          pairUpper := ![(3565/7232 : ℚ), (257/352 : ℚ), (301/320 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1615327618811/5000000000000 : ℚ),(3230655237623/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(609032409281/1250000000000 : ℚ),(4872259274249/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2929360033133/10000000000000 : ℚ),(1464680016567/5000000000000 : ℚ)⟩, ⟨(5480464117459/10000000000000 : ℚ),(274023205873/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(357390562179/2500000000000 : ℚ),(1429562248717/10000000000000 : ℚ)⟩, ⟨(4210403951477/10000000000000 : ℚ),(2105201975739/5000000000000 : ℚ)⟩, ⟨(2112688319287/2500000000000 : ℚ),(8450753277149/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-136080892305191/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (303390190806309/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-723028220205527/3015000000000000 : ℚ), (-2248954097932667/3095000000000000 : ℚ), (-103511253045337/83750000000000 : ℚ)]
          pairSlope := ![(75992013843377/94218750000000 : ℚ), (61338455603733/38687500000000 : ℚ), (3714313502179/1675000000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (463/672 : ℚ), (93/112 : ℚ)]
          pairUpper := ![(259/452 : ℚ), (17/22 : ℚ), (19/20 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(800475837089/2000000000000 : ℚ),(2001189592723/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5618336866783/10000000000000 : ℚ),(175573027087/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1828696538559/5000000000000 : ℚ),(3657393077119/10000000000000 : ℚ)⟩, ⟨(3026811004293/5000000000000 : ℚ),(6053622008587/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2223492091173/10000000000000 : ℚ),(1111746045587/5000000000000 : ℚ)⟩, ⟨(4985065276333/10000000000000 : ℚ),(2492532638167/5000000000000 : ℚ)⟩, ⟨(8706703081571/10000000000000 : ℚ),(2176675770393/2500000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-55091143866343/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (121525097699467/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-478844027982979/2010000000000000 : ℚ), (-4558234929134571/6190000000000000 : ℚ), (-847515989357069/670000000000000 : ℚ)]
          pairSlope := ![(9963786528599/12562500000000 : ℚ), (76883385529797/48359375000000 : ℚ), (18807512076339/8375000000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (463/672 : ℚ), (93/112 : ℚ)]
          pairUpper := ![(259/452 : ℚ), (17/22 : ℚ), (19/20 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3935081704737/10000000000000 : ℚ),(1967540852369/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86310438707/156250000000 : ℚ),(5523868077249/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1794949476473/5000000000000 : ℚ),(3589898952947/10000000000000 : ℚ)⟩, ⟨(5997614477607/10000000000000 : ℚ),(749701809701/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(21624379551/100000000000 : ℚ),(2162437955101/10000000000000 : ℚ)⟩, ⟨(2460606494047/5000000000000 : ℚ),(984242597619/2000000000000 : ℚ)⟩, ⟨(2171100479271/2500000000000 : ℚ),(1736880383417/2000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell110LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1100Data) reserveBounds (by decide +kernel)

private def cell1101Data : CertificateTree :=
  (.split 0 (7/16 : ℚ)
    (.split 1 (1/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-148306267489839/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (64055433914667/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-17942911597293613/77690000000000000 : ℚ), (-16283975021077771/23483750000000000 : ℚ), (-618928317619/408203125000 : ℚ)]
            pairSlope := ![(1924743720738059/2427812500000000 : ℚ), (4517647780753877/2935468750000000 : ℚ), (1027131442619/408203125000 : ℚ)]
            pairLower := ![(163/416 : ℚ), (233/343 : ℚ), (2351/2560 : ℚ)]
            pairUpper := ![(233/404 : ℚ), (533/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4361949043817/10000000000000 : ℚ),(2180974521909/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2965529347901/5000000000000 : ℚ),(5931058695803/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(796809565783/10000000000000 : ℚ),(99601195723/1250000000000 : ℚ)⟩, ⟨(3520196142199/10000000000000 : ℚ),(17600980711/50000000000 : ℚ)⟩, ⟨(7945737114761/10000000000000 : ℚ),(3972868557381/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1131361264513/5000000000000 : ℚ),(2262722529027/10000000000000 : ℚ)⟩, ⟨(294847399703/625000000000 : ℚ),(4717558395249/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-60136208338133/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (128493843854409/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17815449368917859/77690000000000000 : ℚ), (-65951797486370987/93935000000000000 : ℚ), (-254324044533/163281250000 : ℚ)]
            pairSlope := ![(945991260349369/1213906250000000 : ℚ), (2263026328952697/1467734375000000 : ℚ), (417605294533/163281250000 : ℚ)]
            pairLower := ![(163/416 : ℚ), (233/343 : ℚ), (2351/2560 : ℚ)]
            pairUpper := ![(233/404 : ℚ), (533/704 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2147721726361/5000000000000 : ℚ),(4295443452723/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5840629266109/10000000000000 : ℚ),(584062926611/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76034247629/1000000000000 : ℚ),(760342476291/10000000000000 : ℚ)⟩, ⟨(690557662121/2000000000000 : ℚ),(1726394155303/5000000000000 : ℚ)⟩, ⟨(3955986763667/5000000000000 : ℚ),(1582394705467/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(550326007629/2500000000000 : ℚ),(2201304030517/10000000000000 : ℚ)⟩, ⟨(4652378201383/10000000000000 : ℚ),(581547275173/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-34068139520753/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (69893021220741/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9801729238286739/28370000000000000 : ℚ), (-176239843743493/218600000000000 : ℚ), (-135803429452/88134765625 : ℚ)]
            pairSlope := ![(2237618718890191/2216406250000000 : ℚ), (2310667674335251/1366250000000000 : ℚ), (223938195077/88134765625 : ℚ)]
            pairLower := ![(395/832 : ℚ), (248/343 : ℚ), (4759/5120 : ℚ)]
            pairUpper := ![(65/101 : ℚ), (35/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1252505129439/2500000000000 : ℚ),(5010020517757/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6471576038957/10000000000000 : ℚ),(3235788019479/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1338071058121/10000000000000 : ℚ),(669035529061/5000000000000 : ℚ)⟩, ⟨(833211796073/2000000000000 : ℚ),(2083029490183/5000000000000 : ℚ)⟩, ⟨(8208494439383/10000000000000 : ℚ),(1026061804923/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(380284274391/1250000000000 : ℚ),(3042274195129/10000000000000 : ℚ)⟩, ⟨(5390902698539/10000000000000 : ℚ),(269545134927/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-69248283451379/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (140564033725093/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-196036089949917/567400000000000 : ℚ), (-8947176117034479/10930000000000000 : ℚ), (-558190811109/352539062500 : ℚ)]
            pairSlope := ![(2214791586386483/2216406250000000 : ℚ), (4642753451704599/2732500000000000 : ℚ), (910729873609/352539062500 : ℚ)]
            pairLower := ![(395/832 : ℚ), (248/343 : ℚ), (4759/5120 : ℚ)]
            pairUpper := ![(65/101 : ℚ), (35/44 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4946305960811/10000000000000 : ℚ),(1236576490203/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6389274260231/10000000000000 : ℚ),(798659282529/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(644574128373/5000000000000 : ℚ),(1289148256747/10000000000000 : ℚ)⟩, ⟨(1024762680047/2500000000000 : ℚ),(4099050720189/10000000000000 : ℚ)⟩, ⟨(8178540252781/10000000000000 : ℚ),(4089270126391/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2975965915837/10000000000000 : ℚ),(1487982957919/5000000000000 : ℚ)⟩, ⟨(5329571115551/10000000000000 : ℚ),(166549097361/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-146244350075823/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (317466260733897/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-179187700736055751/713630000000000000 : ℚ), (-356666236346469/530000000000000 : ℚ), (-1406502946979/945312500000 : ℚ)]
            pairSlope := ![(1865489784124911/2230093750000000 : ℚ), (200138119911419/132500000000000 : ℚ), (2351815446979/945312500000 : ℚ)]
            pairLower := ![(2797/6944 : ℚ), (112/167 : ℚ), (1159/1280 : ℚ)]
            pairUpper := ![(253/424 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4301304413993/10000000000000 : ℚ),(2150652206997/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1175800965681/2000000000000 : ℚ),(2939502414203/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(214616666523/2500000000000 : ℚ),(858466666093/10000000000000 : ℚ)⟩, ⟨(1700294670119/5000000000000 : ℚ),(3400589340239/10000000000000 : ℚ)⟩, ⟨(382409227651/500000000000 : ℚ),(7648184553021/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1240245325101/5000000000000 : ℚ),(2480490650203/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-59284755562407/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (127333101019003/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-89097740213414069/356815000000000000 : ℚ), (-360935166170907/530000000000000 : ℚ), (-1444383027/945312500 : ℚ)]
            pairSlope := ![(18366656929404819/22300937500000000 : ℚ), (1002003811441/662500000000 : ℚ), (2389695527/945312500 : ℚ)]
            pairLower := ![(2797/6944 : ℚ), (112/167 : ℚ), (1159/1280 : ℚ)]
            pairUpper := ![(253/424 : ℚ), (3/4 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4234625397313/10000000000000 : ℚ),(2117312698657/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(723483528517/1250000000000 : ℚ),(5787868228137/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(410154592203/5000000000000 : ℚ),(820309184407/10000000000000 : ℚ)⟩, ⟨(41666716691/125000000000 : ℚ),(3333337335281/10000000000000 : ℚ)⟩, ⟨(7610304472999/10000000000000 : ℚ),(7610304473/10000000000 : ℚ)⟩]
            upperPowers := ![⟨(96690836829/400000000000 : ℚ),(1208635460363/5000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-168418514080629/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (346976955297153/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47649721286593213/129655000000000000 : ℚ), (-922735746035583/1172500000000000 : ℚ), (-618928317619/408203125000 : ℚ)]
            pairSlope := ![(21280160596559431/20258593750000000 : ℚ), (976643816494111/586250000000000 : ℚ), (1027131442619/408203125000 : ℚ)]
            pairLower := ![(6725/13888 : ℚ), (239/334 : ℚ), (2351/2560 : ℚ)]
            pairUpper := ![(35/53 : ℚ), (15/19 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1238371427063/2500000000000 : ℚ),(4953485708253/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6425499172169/10000000000000 : ℚ),(642549917217/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(705686765319/5000000000000 : ℚ),(1411373530639/10000000000000 : ℚ)⟩, ⟨(4050968556063/10000000000000 : ℚ),(126592767377/312500000000 : ℚ)⟩, ⟨(7945737114761/10000000000000 : ℚ),(3972868557381/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3261661383569/10000000000000 : ℚ),(326166138357/1000000000000 : ℚ)⟩, ⟨(5282161517291/10000000000000 : ℚ),(1320540379323/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-13690494898911/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (139533907034203/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11926407738807439/32413750000000000 : ℚ), (-27954487459909/35000000000000 : ℚ), (-254324044533/163281250000 : ℚ)]
            pairSlope := ![(4217586730220451/4051718750000000 : ℚ), (5855144677023/3500000000000 : ℚ), (417605294533/163281250000 : ℚ)]
            pairLower := ![(6725/13888 : ℚ), (239/334 : ℚ), (2351/2560 : ℚ)]
            pairUpper := ![(35/53 : ℚ), (15/19 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977892492779/2000000000000 : ℚ),(611182807987/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(792806289967/1250000000000 : ℚ),(6342450319737/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(340278575443/2500000000000 : ℚ),(1361114301773/10000000000000 : ℚ)⟩, ⟨(796748839431/2000000000000 : ℚ),(995936049289/2500000000000 : ℚ)⟩, ⟨(3955986763667/5000000000000 : ℚ),(1582394705467/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3194688221527/10000000000000 : ℚ),(399336027691/1250000000000 : ℚ)⟩, ⟨(208803873573/400000000000 : ℚ),(2610048419663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-133995746816939/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (300454805071989/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3726670720925481/16325000000000000 : ℚ), (-4064251831376129/6670000000000000 : ℚ), (-63585273597/42968750000 : ℚ)]
          pairSlope := ![(100696729846797/127539062500000 : ℚ), (18503940266889/13027343750000 : ℚ), (106554023597/42968750000 : ℚ)]
          pairLower := ![(173/448 : ℚ), (215/336 : ℚ), (101/112 : ℚ)]
          pairUpper := ![(131/226 : ℚ), (257/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3941051376967/10000000000000 : ℚ),(492631422121/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5563977871703/10000000000000 : ℚ),(695497233963/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(766079499497/10000000000000 : ℚ),(383039749749/5000000000000 : ℚ)⟩, ⟨(748872359843/2500000000000 : ℚ),(2995489439373/10000000000000 : ℚ)⟩, ⟨(7564479460639/10000000000000 : ℚ),(47277996629/62500000000 : ℚ)⟩]
          upperPowers := ![⟨(2293716361901/10000000000000 : ℚ),(1146858180951/5000000000000 : ℚ)⟩, ⟨(1069286909919/2500000000000 : ℚ),(4277147639677/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-10846296265831/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (120314898786137/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2774792233503253/12243750000000000 : ℚ), (-2052727295833371/3335000000000000 : ℚ), (-10446638826849/6875000000000 : ℚ)]
          pairSlope := ![(296928002626549/382617187500000 : ℚ), (36990143142183/26054687500000 : ℚ), (17321638826849/6875000000000 : ℚ)]
          pairLower := ![(173/448 : ℚ), (215/336 : ℚ), (101/112 : ℚ)]
          pairUpper := ![(131/226 : ℚ), (257/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(774735447559/2000000000000 : ℚ),(968419309449/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5468859035733/10000000000000 : ℚ),(2734429517867/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(146097317119/2000000000000 : ℚ),(182621646399/2500000000000 : ℚ)⟩, ⟨(2929360033133/10000000000000 : ℚ),(1464680016567/5000000000000 : ℚ)⟩, ⟨(940685020949/1250000000000 : ℚ),(7525480167593/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2232018836551/10000000000000 : ℚ),(279002354569/1250000000000 : ℚ)⟩, ⟨(4210403951477/10000000000000 : ℚ),(2105201975739/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-156930830006969/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (66376234047789/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4074564381605137/11890000000000000 : ℚ), (-2248954097932667/3095000000000000 : ℚ), (-471628949457/312500000000 : ℚ)]
          pairSlope := ![(93471469395283/92890625000000 : ℚ), (61338455603733/38687500000000 : ℚ), (784128949457/312500000000 : ℚ)]
          pairLower := ![(421/896 : ℚ), (463/672 : ℚ), (205/224 : ℚ)]
          pairUpper := ![(73/113 : ℚ), (17/22 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2307806323631/5000000000000 : ℚ),(4615612647263/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6145947597017/10000000000000 : ℚ),(3072973798509/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1301157989207/10000000000000 : ℚ),(162644748651/1250000000000 : ℚ)⟩, ⟨(1828696538559/5000000000000 : ℚ),(3657393077119/10000000000000 : ℚ)⟩, ⟨(787164999433/1000000000000 : ℚ),(7871649994331/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1536844507201/5000000000000 : ℚ),(3073689014403/10000000000000 : ℚ)⟩, ⟨(4985065276333/10000000000000 : ℚ),(2492532638167/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-63699997524671/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (133288769567723/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6111275532386513/17835000000000000 : ℚ), (-4558234929134571/6190000000000000 : ℚ), (-368184358643/237500000000 : ℚ)]
          pairSlope := ![(277535405163121/278671875000000 : ℚ), (76883385529797/48359375000000 : ℚ), (605684358643/237500000000 : ℚ)]
          pairLower := ![(421/896 : ℚ), (463/672 : ℚ), (205/224 : ℚ)]
          pairUpper := ![(73/113 : ℚ), (17/22 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4549999823189/10000000000000 : ℚ),(454999982319/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(378661277181/625000000000 : ℚ),(6058580434897/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(125293556491/1000000000000 : ℚ),(1252935564911/10000000000000 : ℚ)⟩, ⟨(1794949476473/5000000000000 : ℚ),(3589898952947/10000000000000 : ℚ)⟩, ⟨(3918420788137/5000000000000 : ℚ),(313473663051/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(601453617613/2000000000000 : ℚ),(1503634044033/5000000000000 : ℚ)⟩, ⟨(2460606494047/5000000000000 : ℚ),(984242597619/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell110RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1101Data) reserveBounds (by decide +kernel)

private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  covered_rational_split 3 cell1100Proof cell1101Proof

private def cell111Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 0 (7/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-112854883371617/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (53933332304133/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-142452556690717/957500000000000 : ℚ), (-30364915290754027/47510000000000000 : ℚ), (-1089561151512233/1035312500000000 : ℚ)]
            pairSlope := ![(36774964308167/59843750000000 : ℚ), (8691866090186909/5938750000000000 : ℚ), (3255030062511/1617675781250 : ℚ)]
            pairLower := ![(5/16 : ℚ), (103/158 : ℚ), (243/320 : ℚ)]
            pairUpper := ![(963/1856 : ℚ), (493/664 : ℚ), (3773/4096 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1659630637817/5000000000000 : ℚ),(663852255127/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4993827065197/10000000000000 : ℚ),(2496913532599/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1574912305187/5000000000000 : ℚ),(25198596883/80000000000 : ℚ)⟩, ⟨(4755892147231/10000000000000 : ℚ),(148621629601/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(850355363853/5000000000000 : ℚ),(1700710727707/10000000000000 : ℚ)⟩, ⟨(4475410410311/10000000000000 : ℚ),(559426301289/1250000000000 : ℚ)⟩, ⟨(4005461104871/5000000000000 : ℚ),(8010922209743/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-9106046581903/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (4305727769057/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-56151224538377/383000000000000 : ℚ), (-30699793916377047/47510000000000000 : ℚ), (-17790841886681553/16565000000000000 : ℚ)]
            pairSlope := ![(17946002191823/29921875000000 : ℚ), (4347671427363513/2969375000000000 : ℚ), (1643601681669/808837890625 : ℚ)]
            pairLower := ![(5/16 : ℚ), (103/158 : ℚ), (243/320 : ℚ)]
            pairUpper := ![(963/1856 : ℚ), (493/664 : ℚ), (3773/4096 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(650431898707/2000000000000 : ℚ),(101629984173/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4892872464837/10000000000000 : ℚ),(2446436232419/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(308315514323/1000000000000 : ℚ),(3083155143231/10000000000000 : ℚ)⟩, ⟨(4690885280189/10000000000000 : ℚ),(469088528019/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1645822013623/10000000000000 : ℚ),(205727751703/1250000000000 : ℚ)⟩, ⟨(551158897531/1250000000000 : ℚ),(4409271180249/10000000000000 : ℚ)⟩, ⟨(7978088643527/10000000000000 : ℚ),(997261080441/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-136787188300781/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (304380702593721/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-13822457677333/54687500000000 : ℚ), (-637929591257013/845000000000000 : ℚ), (-2052013798262347/1810000000000000 : ℚ)]
            pairSlope := ![(11462620527403/13671875000000 : ℚ), (356786615989887/219700000000000 : ℚ), (743832474653/353515625000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (221/316 : ℚ), (507/640 : ℚ)]
            pairUpper := ![(69/116 : ℚ), (65/83 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100578814927/250000000000 : ℚ),(4023152597081/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5636679677661/10000000000000 : ℚ),(2818339838831/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(380806204607/1000000000000 : ℚ),(3808062046071/10000000000000 : ℚ)⟩, ⟨(133283248471/250000000000 : ℚ),(5331329938841/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2459551802943/10000000000000 : ℚ),(38430496921/156250000000 : ℚ)⟩, ⟨(1033677847669/2000000000000 : ℚ),(2584194619173/5000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-55382390658431/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (24386708627193/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-439900632212089/1750000000000000 : ℚ), (-258776777304209/338000000000000 : ℚ), (-32764094550597/28281250000000 : ℚ)]
            pairSlope := ![(45143663964953/54687500000000 : ℚ), (1790086450936487/1098500000000000 : ℚ), (3008578041691/1414062500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (221/316 : ℚ), (507/640 : ℚ)]
            pairUpper := ![(69/116 : ℚ), (65/83 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3955885047029/10000000000000 : ℚ),(395588504703/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5542433778907/10000000000000 : ℚ),(1385608444727/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(3740582824839/10000000000000 : ℚ),(93514570621/250000000000 : ℚ)⟩, ⟨(1053918323797/2000000000000 : ℚ),(2634795809493/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(74890296641/312500000000 : ℚ),(2396489492513/10000000000000 : ℚ)⟩, ⟨(2552801116147/5000000000000 : ℚ),(1021120446459/2000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-103041600011021/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (254654878610169/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3252067262741/22500000000000 : ℚ), (-297650797035137/521562500000000 : ℚ), (-15258863742377719/14685000000000000 : ℚ)]
            pairSlope := ![(845087282131/1406250000000 : ℚ), (7112301172091/5215625000000 : ℚ), (2863375020779/1434082031250 : ℚ)]
            pairLower := ![(5/16 : ℚ), (199/320 : ℚ), (169/224 : ℚ)]
            pairUpper := ![(1985/3904 : ℚ), (239/334 : ℚ), (2351/2560 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75765882361/250000000000 : ℚ),(3030635294441/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4715831085373/10000000000000 : ℚ),(2357915542687/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(2773309662873/10000000000000 : ℚ),(1386654831437/5000000000000 : ℚ)⟩, ⟨(934661703917/2000000000000 : ℚ),(2336654259793/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(805094574609/5000000000000 : ℚ),(1610189149219/10000000000000 : ℚ)⟩, ⟨(4050968556063/10000000000000 : ℚ),(126592767377/312500000000 : ℚ)⟩, ⟨(7945737114761/10000000000000 : ℚ),(3972868557381/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-41501183725733/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (20295964245777/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-36296512110131/255000000000000 : ℚ), (-7207384638955897/12517500000000000 : ℚ), (-1037902942802937/979000000000000 : ℚ)]
            pairSlope := ![(23352381353203/39843750000000 : ℚ), (6656655612917/4889648437500 : ℚ), (1541884433117/764843750000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (199/320 : ℚ), (169/224 : ℚ)]
            pairUpper := ![(1985/3904 : ℚ), (239/334 : ℚ), (2351/2560 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1482185133061/5000000000000 : ℚ),(2964370266123/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4612719146767/10000000000000 : ℚ),(288294946673/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(2708217373123/10000000000000 : ℚ),(677054343281/2500000000000 : ℚ)⟩, ⟨(4607935456369/10000000000000 : ℚ),(460793545637/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(778322230759/5000000000000 : ℚ),(1556644461519/10000000000000 : ℚ)⟩, ⟨(796748839431/2000000000000 : ℚ),(995936049289/2500000000000 : ℚ)⟩, ⟨(3955986763667/5000000000000 : ℚ),(1582394705467/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-127276219088551/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (290877995090691/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6683196776089/27000000000000 : ℚ), (-2138577067915157/3101000000000000 : ℚ), (-900239485158241/802500000000000 : ℚ)]
            pairSlope := ![(45275743272611/54843750000000 : ℚ), (9295065516483/6056640625000 : ℚ), (20971008492469/10031250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (431/640 : ℚ), (353/448 : ℚ)]
            pairUpper := ![(143/244 : ℚ), (127/167 : ℚ), (149/160 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(748683641697/2000000000000 : ℚ),(1871709104243/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1346657384679/2500000000000 : ℚ),(5386629538717/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3438766598413/10000000000000 : ℚ),(1719383299207/5000000000000 : ℚ)⟩, ⟨(525461700257/1000000000000 : ℚ),(5254617002571/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2362951294817/10000000000000 : ℚ),(1181475647409/5000000000000 : ℚ)⟩, ⟨(4774584397189/10000000000000 : ℚ),(477458439719/1000000000000 : ℚ)⟩, ⟨(8250475358637/10000000000000 : ℚ),(4125237679319/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-10292572666451/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (116369013088603/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2768197412873/11250000000000 : ℚ), (-2706479528400841/3876250000000000 : ℚ), (-1839514822060409/1605000000000000 : ℚ)]
            pairSlope := ![(571228502419/703125000000 : ℚ), (37246778338109/24226562500000 : ℚ), (21201399509017/10031250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (431/640 : ℚ), (353/448 : ℚ)]
            pairUpper := ![(143/244 : ℚ), (127/167 : ℚ), (149/160 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(735183761889/2000000000000 : ℚ),(1837959404723/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(661187574367/1250000000000 : ℚ),(5289500594937/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(3371456530229/10000000000000 : ℚ),(337145653023/1000000000000 : ℚ)⟩, ⟨(649046652457/1250000000000 : ℚ),(5192373219657/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2300658086679/10000000000000 : ℚ),(57516452167/250000000000 : ℚ)⟩, ⟨(4709664135191/10000000000000 : ℚ),(588708016899/1250000000000 : ℚ)⟩, ⟨(8221144578087/10000000000000 : ℚ),(1027643072261/1250000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (7/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-143185471807121/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (62653809608379/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-64367220369487609/229210000000000000 : ℚ), (-30364915290754027/47510000000000000 : ℚ), (-430630460681/300781250000 : ℚ)]
            pairSlope := ![(1615982380441189/1790703125000000 : ℚ), (8691866090186909/5938750000000000 : ℚ), (731411710681/300781250000 : ℚ)]
            pairLower := ![(1493/3616 : ℚ), (103/158 : ℚ), (563/640 : ℚ)]
            pairUpper := ![(293/464 : ℚ), (493/664 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(421133740609/1000000000000 : ℚ),(4211337406091/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2900639333721/5000000000000 : ℚ),(5801278667443/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(458896501033/5000000000000 : ℚ),(917793002067/10000000000000 : ℚ)⟩, ⟨(1574912305187/5000000000000 : ℚ),(25198596883/80000000000 : ℚ)⟩, ⟨(282974126291/400000000000 : ℚ),(1768588289319/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1445153675547/5000000000000 : ℚ),(578061470219/2000000000000 : ℚ)⟩, ⟨(4475410410311/10000000000000 : ℚ),(559426301289/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-11604405192203/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (125600458236121/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-12830597868030523/45842000000000000 : ℚ), (-30699793916377047/47510000000000000 : ℚ), (-20087720407/13671875000 : ℚ)]
            pairSlope := ![(1594707091752313/1790703125000000 : ℚ), (4347671427363513/2969375000000000 : ℚ), (33759595407/13671875000 : ℚ)]
            pairLower := ![(1493/3616 : ℚ), (103/158 : ℚ), (563/640 : ℚ)]
            pairUpper := ![(293/464 : ℚ), (493/664 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(828886085157/2000000000000 : ℚ),(2072215212893/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1141822347601/2000000000000 : ℚ),(2854555869003/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(219521125129/2500000000000 : ℚ),(878084500517/10000000000000 : ℚ)⟩, ⟨(308315514323/1000000000000 : ℚ),(3083155143231/10000000000000 : ℚ)⟩, ⟨(7029155604183/10000000000000 : ℚ),(878644450523/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(353078702899/1250000000000 : ℚ),(2824629623193/10000000000000 : ℚ)⟩, ⟨(551158897531/1250000000000 : ℚ),(4409271180249/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-165560940705367/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (343258466851539/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-32978617652169687/82510000000000000 : ℚ), (-637929591257013/845000000000000 : ℚ), (-381170469443/259765625000 : ℚ)]
            pairSlope := ![(3581654064401849/3223046875000000 : ℚ), (356786615989887/219700000000000 : ℚ), (640936094443/259765625000 : ℚ)]
            pairLower := ![(3565/7232 : ℚ), (221/316 : ℚ), (1147/1280 : ℚ)]
            pairUpper := ![(20/29 : ℚ), (65/83 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4869439432509/10000000000000 : ℚ),(486943943251/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1589159568757/2500000000000 : ℚ),(6356638275029/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18512839167/125000000000 : ℚ),(1481027133361/10000000000000 : ℚ)⟩, ⟨(380806204607/1000000000000 : ℚ),(3808062046071/10000000000000 : ℚ)⟩, ⟨(7436255622227/10000000000000 : ℚ),(1859063905557/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1833480934517/5000000000000 : ℚ),(733392373807/2000000000000 : ℚ)⟩, ⟨(1033677847669/2000000000000 : ℚ),(2584194619173/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-13453942683011/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (137994810012257/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1033492741721441/2578437500000000 : ℚ), (-258776777304209/338000000000000 : ℚ), (-1565361869843/1039062500000 : ℚ)]
            pairSlope := ![(7110772371620279/6446093750000000 : ℚ), (1790086450936487/1098500000000000 : ℚ), (2604424369843/1039062500000 : ℚ)]
            pairLower := ![(3565/7232 : ℚ), (221/316 : ℚ), (1147/1280 : ℚ)]
            pairUpper := ![(20/29 : ℚ), (65/83 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(960995905929/2000000000000 : ℚ),(2402489764823/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6272491364193/10000000000000 : ℚ),(3136245682097/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(357390562179/2500000000000 : ℚ),(1429562248717/10000000000000 : ℚ)⟩, ⟨(3740582824839/10000000000000 : ℚ),(93514570621/250000000000 : ℚ)⟩, ⟨(1848893907539/2500000000000 : ℚ),(7395575630157/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3599465322143/10000000000000 : ℚ),(112483291317/312500000000 : ℚ)⟩, ⟨(2552801116147/5000000000000 : ℚ),(1021120446459/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-130547431577673/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (295562994535071/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-492314164118531/1889375000000000 : ℚ), (-297650797035137/521562500000000 : ℚ), (-12258087193509/8593750000000 : ℚ)]
            pairSlope := ![(81155590101399/94468750000000 : ℚ), (7112301172091/5215625000000 : ℚ), (20851837193509/8593750000000 : ℚ)]
            pairLower := ![(97/240 : ℚ), (199/320 : ℚ), (393/448 : ℚ)]
            pairUpper := ![(149/244 : ℚ), (239/334 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1919815170259/5000000000000 : ℚ),(3839630340519/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2736694393843/5000000000000 : ℚ),(5473388787687/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(173277959679/2000000000000 : ℚ),(216597449599/2500000000000 : ℚ)⟩, ⟨(2773309662873/10000000000000 : ℚ),(1386654831437/5000000000000 : ℚ)⟩, ⟨(1755291528803/2500000000000 : ℚ),(7021166115213/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2640282478207/10000000000000 : ℚ),(20627206861/78125000000 : ℚ)⟩, ⟨(4050968556063/10000000000000 : ℚ),(126592767377/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-52810357358273/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (23659776103733/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-391974307930673/1511500000000000 : ℚ), (-7207384638955897/12517500000000000 : ℚ), (-12578915680229/8593750000000 : ℚ)]
            pairSlope := ![(63974806143447/75575000000000 : ℚ), (6656655612917/4889648437500 : ℚ), (21172665680229/8593750000000 : ℚ)]
            pairLower := ![(97/240 : ℚ), (199/320 : ℚ), (393/448 : ℚ)]
            pairUpper := ![(149/244 : ℚ), (239/334 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(943042095683/2500000000000 : ℚ),(3772168382733/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5377221841757/10000000000000 : ℚ),(2688610920879/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(414010503017/5000000000000 : ℚ),(165604201207/2000000000000 : ℚ)⟩, ⟨(2708217373123/10000000000000 : ℚ),(677054343281/2500000000000 : ℚ)⟩, ⟨(1743833368563/2500000000000 : ℚ),(6975333474253/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2575966529079/10000000000000 : ℚ),(64399163227/250000000000 : ℚ)⟩, ⟨(796748839431/2000000000000 : ℚ),(995936049289/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-153674051960603/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (327527761214277/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-10329891178626827/27335000000000000 : ℚ), (-2138577067915157/3101000000000000 : ℚ), (-10856256312399/7421875000000 : ℚ)]
            pairSlope := ![(183005660043417/170843750000000 : ℚ), (9295065516483/6056640625000 : ℚ), (18278131312399/7421875000000 : ℚ)]
            pairLower := ![(233/480 : ℚ), (431/640 : ℚ), (801/896 : ℚ)]
            pairUpper := ![(41/61 : ℚ), (127/167 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4519825057663/10000000000000 : ℚ),(35311133263/78125000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48522631291/80000000000 : ℚ),(379083056961/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1420723767359/10000000000000 : ℚ),(4439761773/31250000000 : ℚ)⟩, ⟨(3438766598413/10000000000000 : ℚ),(1719383299207/5000000000000 : ℚ)⟩, ⟨(3694419191971/5000000000000 : ℚ),(7388838383943/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3420785625757/10000000000000 : ℚ),(1710392812879/5000000000000 : ℚ)⟩, ⟨(4774584397189/10000000000000 : ℚ),(477458439719/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-62353814214591/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (131489296280177/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-20695836073018531/54670000000000000 : ℚ), (-2706479528400841/3876250000000000 : ℚ), (-11145293648133/7421875000000 : ℚ)]
            pairSlope := ![(362926112227431/341687500000000 : ℚ), (37246778338109/24226562500000 : ℚ), (18567168648133/7421875000000 : ℚ)]
            pairLower := ![(233/480 : ℚ), (431/640 : ℚ), (801/896 : ℚ)]
            pairUpper := ![(41/61 : ℚ), (127/167 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4453843872469/10000000000000 : ℚ),(445384387247/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5976786194553/10000000000000 : ℚ),(2988393097277/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1370299123829/10000000000000 : ℚ),(137029912383/1000000000000 : ℚ)⟩, ⟨(3371456530229/10000000000000 : ℚ),(337145653023/1000000000000 : ℚ)⟩, ⟨(367377366799/500000000000 : ℚ),(7347547335981/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1676750961443/5000000000000 : ℚ),(3353501922887/10000000000000 : ℚ)⟩, ⟨(4709664135191/10000000000000 : ℚ),(588708016899/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,0,1/8,0] : Fin 4 → ℝ) i) ((![1/2,1/4,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![1/4,0,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,1/4,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/4,0,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,1/4,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart021
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-1,0] : Fin 4 → ℝ) i) ((![1,1,-5/8,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p))
      ∧ (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/4,0,1/8,0] : Fin 4 → ℝ) i) ((![1/2,1/4,1/2,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 3/25
      let c : ℝ := 13/500
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p)) := by
  exact ⟨HlawkaHalfFarEta12CoverPart009.checkedPacket, HlawkaHalfFarEta12CoverPart021.checkedPacket⟩

#print axioms solution
