-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p025
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T02:59:33.523542+00:00
-- url     : https://prove2.me/submissions/9e81cbae-8234-4168-a22c-31528b3666db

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
open Set HlawkaDualHalfFar HlawkaDualHalfFarRational

namespace HlawkaDualHalfClosedTree

def CoveredRange (p₀ p₁ e c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ p ∈ Icc p₀ p₁, ∀ u : Fin 4 → ℝ, (∀ i, u i ∈ Icc (lo i) (hi i)) → 0≤cubeGap p e c u

theorem covered_closed_range {p₀ p₁ e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hp₀ : (27/10:ℝ)≤p₀) (hp₁ : p₀<p₁)
    (hc : c ∈ Icc 0 1) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c p₀ ((p₁-p₀)^2/50) lo hi)
    (hU : EndpointSupport e c p₁ ((p₁-p₀)^2/50) lo hi) : CoveredRange p₀ p₁ e c lo hi := by
  intro p hp u hu
  let t i := if lo i<hi i then (u i-lo i)/(hi i-lo i) else 0
  have ht (i : Fin 4) : t i ∈ Icc 0 1 := by
    by_cases hWidth : lo i<hi i
    · simpa only [t,if_pos hWidth] using
        (show (u i-lo i)/(hi i-lo i) ∈ Icc (0:ℝ) 1 from
          ⟨div_nonneg (sub_nonneg.mpr (hu i).1) (sub_nonneg.mpr hWidth.le),
            (div_le_one (sub_pos.mpr hWidth)).2 (sub_le_sub_right (hu i).2 _)⟩)
    · simp [t,hWidth,Set.mem_Icc]
  have same : mixedCoordinate lo hi t=u := by
    funext i
    by_cases hWidth : lo i<hi i
    · simp only [mixedCoordinate,t,if_pos hWidth]
      field_simp [ne_of_gt (sub_pos.mpr hWidth)]
      <;> ring
    · have eq : u i=lo i := ((hu i).2.trans (le_of_not_gt hWidth)).antisymm (hu i).1
      simp [mixedCoordinate,t,hWidth,eq]
  have gate := supported_cube hp₀ hp₁ hp hc ht h hL hU
  rwa [same] at gate

theorem covered_closed_box {e c : ℝ} {lo hi : Fin 4 → ℝ}
    (hc : c ∈ Icc 0 1) (h : NormalizedCube e lo hi)
    (hL : EndpointSupport e c (27/10) (1/20000) lo hi)
    (hU : EndpointSupport e c (11/4) (1/20000) lo hi) : CoveredBox e c lo hi := by
  exact covered_closed_range (le_refl (27/10:ℝ)) (by norm_num : (27/10:ℝ)<11/4) hc h
    (by norm_num; exact hL) (by norm_num; exact hU)

def check (e c : ℚ) (lo hi : Fin 4 → ℚ) : CertificateTree → Bool
  | .cell lower upper => decide (RationalCube e lo hi) &&
    decide (lower.valid 27 10 e c (1/20000) lo hi) && decide (upper.valid 11 4 e c (1/20000) lo hi)
  | .split axis midpoint lower upper =>
    check e c lo (Function.update hi axis midpoint) lower && check e c (Function.update lo axis midpoint) hi upper

theorem sound_checked {e c : ℚ} {lo hi : Fin 4 → ℚ} {tree : CertificateTree}
    (hc : (c:ℝ) ∈ Icc 0 1) (h : check e c lo hi tree=true) :
    CoveredBox (e:ℝ) (c:ℝ) (realVector lo) (realVector hi) := by
  induction tree generalizing lo hi with
  | cell lower upper =>
    simp only [check,Bool.and_eq_true_iff,decide_eq_true_eq,and_assoc] at h
    obtain ⟨norm,checkLow,checkHigh⟩ := h
    have low := EndpointData.sound (by decide : 0<10) (by decide : 10≤27) checkLow
    have high := EndpointData.sound (by decide : 0<4) (by decide : 4≤11) checkHigh
    have error : (((1/20000:ℚ):ℝ))=(1/20000:ℝ) := by norm_num
    rw [error] at low high
    exact covered_closed_box hc (normalized_of_rational norm) low high
  | split axis midpoint lower upper ihL ihU =>
    obtain ⟨hL,hU⟩ := Bool.and_eq_true_iff.mp h
    exact covered_rational_split axis (ihL hL) (ihU hU)


end HlawkaDualHalfClosedTree
end

section
namespace HlawkaHalfMinSixRelativeFace1Part003
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (3/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (-5/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell00Data : CertificateTree :=
  (.cell
    { offset := ![(-194089488320539/200000000000000 : ℚ), (-21451523651371/200000000000000 : ℚ), (-17/10 : ℚ), (-817730243707/200000000000000 : ℚ)]
      slope := ![(-379396646852751/200000000000000 : ℚ), (-94803664627917/200000000000000 : ℚ), (27/10 : ℚ), (-12119266386729/200000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-4971619508191/7968750000000 : ℚ), (128391655328967/4210000000000000 : ℚ), (-31212882940719/72500000000000 : ℚ)]
      pairSlope := ![(-12940369508191/7968750000000 : ℚ), (-13756129764329/131562500000000 : ℚ), (18144627892879/14500000000000 : ℚ)]
      pairLower := ![(-1 : ℚ), (-35/94 : ℚ), (35/83 : ℚ)]
      pairUpper := ![(-217/472 : ℚ), (3/16 : ℚ), (197/236 : ℚ)]
      anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24050889519/10000000000000 : ℚ),(300636119/125000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(224430859013/10000000000000 : ℚ),(112215429507/5000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(347143085573/5000000000000 : ℚ),(694286171147/10000000000000 : ℚ)⟩, ⟨(194313451491/2000000000000 : ℚ),(60722953591/625000000000 : ℚ)⟩]
      upperPowers := ![⟨(1226868130039/10000000000000 : ℚ),(30671703251/250000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(307019815911/500000000000 : ℚ),(6140396318221/10000000000000 : ℚ)⟩] }
    { offset := ![(-79093774655417/80000000000000 : ℚ), (-8392370649961/80000000000000 : ℚ), (-7/4 : ℚ), (-301135258267/80000000000000 : ℚ)]
      slope := ![(-152972575157699/80000000000000 : ℚ), (-7339414829263/16000000000000 : ℚ), (11/4 : ℚ), (-4415782572487/80000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-1008116522869/1593750000000 : ℚ), (60612372650773/2105000000000000 : ℚ), (-67143392076467/155000000000000 : ℚ)]
      pairSlope := ![(-2601866522869/1593750000000 : ℚ), (-13175273111117/131562500000000 : ℚ), (154743001247/124000000000 : ℚ)]
      pairLower := ![(-1 : ℚ), (-35/94 : ℚ), (35/83 : ℚ)]
      pairUpper := ![(-217/472 : ℚ), (3/16 : ℚ), (197/236 : ℚ)]
      anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21509661303/10000000000000 : ℚ),(2688707663/1250000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100358694829/5000000000000 : ℚ),(200717389659/10000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132164713917/2000000000000 : ℚ),(330411784793/5000000000000 : ℚ)⟩, ⟨(186102566997/2000000000000 : ℚ),(465256417493/5000000000000 : ℚ)⟩]
      upperPowers := ![⟨(1180113481799/10000000000000 : ℚ),(5900567409/50000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(304259479593/500000000000 : ℚ),(6085189591861/10000000000000 : ℚ)⟩] }
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 0 (5/8 : ℚ)
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-11842515503427/40000000000000 : ℚ), (-17/10 : ℚ), (-11584205443/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (179665204476771/200000000000000 : ℚ), (27/10 : ℚ), (830715760881/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-435922785257861197/969630000000000000 : ℚ), (19758583647389/4210000000000000 : ℚ), (-94645070494869/80000000000000 : ℚ)]
          pairSlope := ![(-15323269064272679/12120375000000000 : ℚ), (-84678911543/2631250000000 : ℚ), (174645070494869/80000000000000 : ℚ)]
          pairLower := ![(-223/271 : ℚ), (-35/188 : ℚ), (51/67 : ℚ)]
          pairUpper := ![(-419/944 : ℚ), (3/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1741546397561/10000000000000 : ℚ),(870773198781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(340711923/10000000000000 : ℚ),(85177981/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(831783354059/2500000000000 : ℚ),(3327133416237/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15383625201/10000000000000 : ℚ),(7691812601/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1476882871/2500000000 : ℚ),(5907531484001/10000000000000 : ℚ)⟩, ⟨(13355727201/1250000000000 : ℚ),(106845817609/10000000000000 : ℚ)⟩, ⟨(957342862717/2000000000000 : ℚ),(2393357156793/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(223143105589/2000000000000 : ℚ),(557857763973/5000000000000 : ℚ)⟩, ⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-23605126196397/80000000000000 : ℚ), (-7/4 : ℚ), (-788518337/16000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (70865709348621/80000000000000 : ℚ), (11/4 : ℚ), (279735641097/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-43876375832199659/96963000000000000 : ℚ), (901008310187/210500000000000 : ℚ), (-96817992145143/80000000000000 : ℚ)]
          pairSlope := ![(-19102527523219103/15150468750000000 : ℚ), (-195851606573/6578125000000 : ℚ), (176817992145143/80000000000000 : ℚ)]
          pairLower := ![(-223/271 : ℚ), (-35/188 : ℚ), (51/67 : ℚ)]
          pairUpper := ![(-419/944 : ℚ), (3/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(843040221299/5000000000000 : ℚ),(1686080442599/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28161369/1000000000000 : ℚ),(281613691/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(644233721351/2000000000000 : ℚ),(805292151689/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12715256413/10000000000000 : ℚ),(6357628207/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5850228422661/10000000000000 : ℚ),(2925114211331/5000000000000 : ℚ)⟩, ⟨(98232011339/10000000000000 : ℚ),(4911600567/500000000000 : ℚ)⟩, ⟨(4721850980741/10000000000000 : ℚ),(2360925490371/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1071311036153/10000000000000 : ℚ),(535655518077/5000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-74642077975883/200000000000000 : ℚ), (-17/10 : ℚ), (-213729266449/40000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (207867060019737/200000000000000 : ℚ), (27/10 : ℚ), (2868694910901/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-175913122586382733/914550000000000000 : ℚ), (59460876030399/15790000000000000 : ℚ), (-4454523544081/3625000000000 : ℚ)]
          pairSlope := ![(-44487458952804229/57159375000000000 : ℚ), (293026410137/7709960937500 : ℚ), (8079523544081/3625000000000 : ℚ)]
          pairLower := ![(-2827/4336 : ℚ), (-451/6016 : ℚ), (105/134 : ℚ)]
          pairUpper := ![(-139/472 : ℚ), (3/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7857693619/2500000000000 : ℚ),(31430774477/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(769878000073/2000000000000 : ℚ),(1924695000183/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(265619899157/10000000000000 : ℚ),(132809949579/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3150929196467/10000000000000 : ℚ),(787732299117/2500000000000 : ℚ)⟩, ⟨(2291318899/2500000000000 : ℚ),(9165275597/10000000000000 : ℚ)⟩, ⟨(5176403854279/10000000000000 : ℚ),(129410096357/250000000000 : ℚ)⟩]
          upperPowers := ![⟨(184275063153/5000000000000 : ℚ),(368550126307/10000000000000 : ℚ)⟩, ⟨(27229736783/2500000000000 : ℚ),(108918947133/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-29883983261241/80000000000000 : ℚ), (-7/4 : ℚ), (-395492126481/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (82341777753037/80000000000000 : ℚ), (11/4 : ℚ), (5252160776863/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-87267529006693741/457275000000000000 : ℚ), (2713033128949/789500000000000 : ℚ), (-45596090882201/36250000000000 : ℚ)]
          pairSlope := ![(-43770835312874351/57159375000000000 : ℚ), (541216305803/15419921875000 : ℚ), (81846090882201/36250000000000 : ℚ)]
          pairLower := ![(-2827/4336 : ℚ), (-451/6016 : ℚ), (105/134 : ℚ)]
          pairUpper := ![(-139/472 : ℚ), (3/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7062359401/2500000000000 : ℚ),(5649887521/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3742808079683/10000000000000 : ℚ),(935702019921/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119367290383/5000000000000 : ℚ),(238734580767/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(308425637547/1000000000000 : ℚ),(3084256375471/10000000000000 : ℚ)⟩, ⟨(8051725571/10000000000000 : ℚ),(2012931393/2500000000000 : ℚ)⟩, ⟨(5113666215987/10000000000000 : ℚ),(1278416553997/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(346697096411/10000000000000 : ℚ),(86674274103/2500000000000 : ℚ)⟩, ⟨(100173649963/10000000000000 : ℚ),(25043412491/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-11842515503427/40000000000000 : ℚ), (-17/10 : ℚ), (-1531736270343/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (179665204476771/200000000000000 : ℚ), (27/10 : ℚ), (-3598545128913/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-51464114673177633/97208750000000000 : ℚ), (-292592845850017/17890000000000000 : ℚ), (-86577034748123/80000000000000 : ℚ)]
          pairSlope := ![(-66885994929840897/48604375000000000 : ℚ), (-644013641817/2795312500000 : ℚ), (166577034748123/80000000000000 : ℚ)]
          pairLower := ![(-43/51 : ℚ), (-35/94 : ℚ), (59/83 : ℚ)]
          pairUpper := ![(-2131/4336 : ℚ), (-451/6016 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1741546397561/10000000000000 : ℚ),(870773198781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45051066773/10000000000000 : ℚ),(22525533387/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(831783354059/2500000000000 : ℚ),(3327133416237/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(333198623047/10000000000000 : ℚ),(41649827881/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1261697813003/2000000000000 : ℚ),(788561133127/1250000000000 : ℚ)⟩, ⟨(347143085573/5000000000000 : ℚ),(694286171147/10000000000000 : ℚ)⟩, ⟨(994785830589/2500000000000 : ℚ),(3979143322357/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(734521106929/5000000000000 : ℚ),(1469042213859/10000000000000 : ℚ)⟩, ⟨(2291318899/2500000000000 : ℚ),(9165275597/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-23605126196397/80000000000000 : ℚ), (-7/4 : ℚ), (-570667590833/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (70865709348621/80000000000000 : ℚ), (11/4 : ℚ), (-1326496072781/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-415446296910429759/777670000000000000 : ℚ), (-139997782301003/8945000000000000 : ℚ), (-265319377198931/240000000000000 : ℚ)]
          pairSlope := ![(-13370761780662177/9720875000000000 : ℚ), (-15340138334329/69882812500000 : ℚ), (505319377198931/240000000000000 : ℚ)]
          pairLower := ![(-43/51 : ℚ), (-35/94 : ℚ), (59/83 : ℚ)]
          pairUpper := ![(-2131/4336 : ℚ), (-451/6016 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(843040221299/5000000000000 : ℚ),(1686080442599/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10190492693/2500000000000 : ℚ),(40761970773/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(644233721351/2000000000000 : ℚ),(805292151689/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(301476380177/10000000000000 : ℚ),(150738190089/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3127449263731/5000000000000 : ℚ),(6254898527463/10000000000000 : ℚ)⟩, ⟨(132164713917/2000000000000 : ℚ),(330411784793/5000000000000 : ℚ)⟩, ⟨(1955907366271/5000000000000 : ℚ),(3911814732543/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1417780453277/10000000000000 : ℚ),(708890226639/5000000000000 : ℚ)⟩, ⟨(8051725571/10000000000000 : ℚ),(2012931393/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-74642077975883/200000000000000 : ℚ), (-17/10 : ℚ), (-13669653073/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (207867060019737/200000000000000 : ℚ), (27/10 : ℚ), (-921971097441/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-174496742594408761/736750000000000000 : ℚ), (25034763020523/8420000000000000 : ℚ), (-24711249308897/21750000000000 : ℚ)]
          pairSlope := ![(-39598844415320313/46046875000000000 : ℚ), (-10327410225291/131562500000000 : ℚ), (46461249308897/21750000000000 : ℚ)]
          pairLower := ![(-547/816 : ℚ), (-733/3008 : ℚ), (245/332 : ℚ)]
          pairUpper := ![(-731/2168 : ℚ), (109/3008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201024309/5000000000000 : ℚ),(402048619/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(769878000073/2000000000000 : ℚ),(1924695000183/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17073538841/10000000000000 : ℚ),(8536769421/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3396271122607/10000000000000 : ℚ),(212266945163/625000000000 : ℚ)⟩, ⟨(44203899313/2000000000000 : ℚ),(110509748283/5000000000000 : ℚ)⟩, ⟨(4402259119409/10000000000000 : ℚ),(440225911941/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(265574805377/5000000000000 : ℚ),(106229922151/2000000000000 : ℚ)⟩, ⟨(80460257/625000000000 : ℚ),(1287364113/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-29883983261241/80000000000000 : ℚ), (-7/4 : ℚ), (-4666640689/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (82341777753037/80000000000000 : ℚ), (11/4 : ℚ), (-311418192063/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-173648464457402223/736750000000000000 : ℚ), (2324846941359/842000000000000 : ℚ), (-252622169091193/217500000000000 : ℚ)]
          pairSlope := ![(-39057838922658609/46046875000000000 : ℚ), (-4814308807489/65781250000000 : ℚ), (470122169091193/217500000000000 : ℚ)]
          pairLower := ![(-547/816 : ℚ), (-733/3008 : ℚ), (245/332 : ℚ)]
          pairUpper := ![(-731/2168 : ℚ), (109/3008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83332869/2500000000000 : ℚ),(333331477/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3742808079683/10000000000000 : ℚ),(935702019921/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7077686183/5000000000000 : ℚ),(14155372367/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3329026182389/10000000000000 : ℚ),(332902618239/1000000000000 : ℚ)⟩, ⟨(41190957569/2000000000000 : ℚ),(102977393923/5000000000000 : ℚ)⟩, ⟨(1083969370207/2500000000000 : ℚ),(4335877480829/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6288105007/125000000000 : ℚ),(503048400561/10000000000000 : ℚ)⟩, ⟨(1090583271/10000000000000 : ℚ),(136322909/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (5/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (5/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (1/2 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell100Data : CertificateTree :=
  (.cell
    { offset := ![(-36485447045997/200000000000000 : ℚ), (-348346939337/200000000000000 : ℚ), (-17/10 : ℚ), (-3378579871779/200000000000000 : ℚ)]
      slope := ![(-26490274157727/40000000000000 : ℚ), (-7081688365533/200000000000000 : ℚ), (27/10 : ℚ), (29607813694881/200000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-50925642680283/790000000000000 : ℚ), (-75693410593287/10190000000000000 : ℚ), (-3038236160564201/4126000000000000 : ℚ)]
      pairSlope := ![(-6825060392477/12343750000000 : ℚ), (16602045997011/79609375000000 : ℚ), (1055509187302199/644687500000000 : ℚ)]
      pairLower := ![(-5/8 : ℚ), (109/3008 : ℚ), (41/67 : ℚ)]
      pairUpper := ![(-29/236 : ℚ), (3/8 : ℚ), (103/118 : ℚ)]
      anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99369996227/10000000000000 : ℚ),(24842499057/2500000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(548292846201/10000000000000 : ℚ),(274146423101/5000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(80460257/625000000000 : ℚ),(1287364113/10000000000000 : ℚ)⟩, ⟨(663826299823/2500000000000 : ℚ),(2655305199293/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(3480263977/1000000000000 : ℚ),(34802639771/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(346377035791/500000000000 : ℚ),(6927540715821/10000000000000 : ℚ)⟩] }
    { offset := ![(-14415101125373/80000000000000 : ℚ), (-126270127561/80000000000000 : ℚ), (-7/4 : ℚ), (-1277307445481/80000000000000 : ℚ)]
      slope := ![(-51776689756363/80000000000000 : ℚ), (-2539833422621/80000000000000 : ℚ), (11/4 : ℚ), (11075093337649/80000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-150011786837191/2370000000000000 : ℚ), (-18055830085631/2547500000000000 : ℚ), (-15408614019464351/20630000000000000 : ℚ)]
      pairSlope := ![(-16015362110783/29625000000000 : ℚ), (7905337983359/39804687500000 : ℚ), (4239308865043681/2578750000000000 : ℚ)]
      pairLower := ![(-5/8 : ℚ), (109/3008 : ℚ), (41/67 : ℚ)]
      pairUpper := ![(-29/236 : ℚ), (3/8 : ℚ), (103/118 : ℚ)]
      anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11404530763/1250000000000 : ℚ),(18247249221/2000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503413333529/10000000000000 : ℚ),(50341333353/1000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1090583271/10000000000000 : ℚ),(136322909/1250000000000 : ℚ)⟩, ⟨(259089551103/1000000000000 : ℚ),(2590895511031/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(489673399/156250000000 : ℚ),(31339097537/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(3440304251869/5000000000000 : ℚ),(6880608503739/10000000000000 : ℚ)⟩] }
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-18477156664961/40000000000000 : ℚ), (-17/10 : ℚ), (-1065193942929/40000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (237740332963779/200000000000000 : ℚ), (27/10 : ℚ), (39433176862083/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-44774433682170487/859470000000000000 : ℚ), (-67168545481/14394531250000 : ℚ), (-165772251325337/130000000000000 : ℚ)]
        pairSlope := ![(-21301173941151859/53716875000000000 : ℚ), (15237953063899/115156250000000 : ℚ), (295772251325337/130000000000000 : ℚ)]
        pairLower := ![(-1043/2168 : ℚ), (109/3008 : ℚ), (54/67 : ℚ)]
        pairUpper := ![(-137/944 : ℚ), (9/32 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39161542019/2500000000000 : ℚ),(156646168077/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(1100649689647/2500000000000 : ℚ),(4402598758589/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182561003991/2500000000000 : ℚ),(146048803193/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(69339002049/500000000000 : ℚ),(1386780040981/10000000000000 : ℚ)⟩, ⟨(80460257/625000000000 : ℚ),(1287364113/10000000000000 : ℚ)⟩, ⟨(1396372196547/2500000000000 : ℚ),(5585488786189/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(54540755149/10000000000000 : ℚ),(1090815103/200000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-37134289614013/80000000000000 : ℚ), (-7/4 : ℚ), (-2030581380713/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (18909612939063/16000000000000 : ℚ), (11/4 : ℚ), (14875215839473/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-14514115118589539/286490000000000000 : ℚ), (-32376348693433/7370000000000000 : ℚ), (-169786769936479/130000000000000 : ℚ)]
        pairSlope := ![(-6861615966038453/17905625000000000 : ℚ), (14307019289451/115156250000000 : ℚ), (299786769936479/130000000000000 : ℚ)]
        pairLower := ![(-1043/2168 : ℚ), (109/3008 : ℚ), (54/67 : ℚ)]
        pairUpper := ![(-137/944 : ℚ), (9/32 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18130190899/1250000000000 : ℚ),(145041527193/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(1074409826083/2500000000000 : ℚ),(4297639304333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(676146174521/10000000000000 : ℚ),(338073087261/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(133696129319/1000000000000 : ℚ),(1336961293191/10000000000000 : ℚ)⟩, ⟨(1090583271/10000000000000 : ℚ),(136322909/1250000000000 : ℚ)⟩, ⟨(2762785298981/5000000000000 : ℚ),(5525570597963/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(49523185859/10000000000000 : ℚ),(2476159293/500000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 0 (9/16 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-112575296226159/200000000000000 : ℚ), (-17/10 : ℚ), (-18240107618211/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (269245829589957/200000000000000 : ℚ), (27/10 : ℚ), (85601197344501/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(10617507624489/19504400000000000 : ℚ), (-1120003577421969/19330000000000000 : ℚ), (-6755735032987/5000000000000 : ℚ)]
          pairSlope := ![(-3912387538552259/30475625000000000 : ℚ), (25917694211061/75507812500000 : ℚ), (11755735032987/5000000000000 : ℚ)]
          pairLower := ![(-815/2704 : ℚ), (2579/12032 : ℚ), (16/19 : ℚ)]
          pairUpper := ![(1/236 : ℚ), (3/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3311038124297/10000000000000 : ℚ),(1655519062149/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21458950139/400000000000 : ℚ),(134118438369/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(997206776259/2000000000000 : ℚ),(311627117581/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1585207358231/10000000000000 : ℚ),(198150919779/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(392380564789/10000000000000 : ℚ),(39238056479/1000000000000 : ℚ)⟩, ⟨(6252684167/400000000000 : ℚ),(9769819011/625000000000 : ℚ)⟩, ⟨(6287662621161/10000000000000 : ℚ),(3143831310581/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(195933/500000000000 : ℚ),(3918661/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-45415349934133/80000000000000 : ℚ), (-7/4 : ℚ), (-7114586025817/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (107470273457547/80000000000000 : ℚ), (11/4 : ℚ), (33035575766413/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(249954483325589/487610000000000000 : ℚ), (-271230751706521/4832500000000000 : ℚ), (-13852174089597/10000000000000 : ℚ)]
          pairSlope := ![(-1842341988902493/15237812500000000 : ℚ), (24870242728059/75507812500000 : ℚ), (23852174089597/10000000000000 : ℚ)]
          pairLower := ![(-815/2704 : ℚ), (2579/12032 : ℚ), (16/19 : ℚ)]
          pairUpper := ![(1/236 : ℚ), (3/8 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1621976783361/5000000000000 : ℚ),(3243953566723/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15880772379/312500000000 : ℚ),(508184716129/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(76328319217/156250000000 : ℚ),(4885012429889/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1501617080291/10000000000000 : ℚ),(375404270073/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(184771522929/5000000000000 : ℚ),(369543045859/10000000000000 : ℚ)⟩, ⟨(72365602331/5000000000000 : ℚ),(144731204663/10000000000000 : ℚ)⟩, ⟨(623386724901/1000000000000 : ℚ),(6233867249011/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(745473/2500000000000 : ℚ),(2981893/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-9323515323171/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (11220332399253/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1288819597626529/108868125000000000 : ℚ), (-36216522151999/1273750000000000 : ℚ), (-977176623515881/815000000000000 : ℚ)]
            pairSlope := ![(-4759354833254047/27217031250000000 : ℚ), (1842555552563/7960937500000 : ℚ), (32770740461636251/15077500000000000 : ℚ)]
            pairLower := ![(-1345/4336 : ℚ), (887/6016 : ℚ), (111/134 : ℚ)]
            pairUpper := ![(-49/676 : ℚ), (953/3008 : ℚ), (407/437 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54844207783/2000000000000 : ℚ),(68555259729/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1038919666597/10000000000000 : ℚ),(519459833299/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(424042248963/10000000000000 : ℚ),(106010562241/2500000000000 : ℚ)⟩, ⟨(56919704801/10000000000000 : ℚ),(28459852401/5000000000000 : ℚ)⟩, ⟨(6014355390411/10000000000000 : ℚ),(1503588847603/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(8368995551/10000000000000 : ℚ),(261531111/312500000000 : ℚ)⟩, ⟨(448952801091/10000000000000 : ℚ),(112238200273/2500000000000 : ℚ)⟩, ⟨(8252870398549/10000000000000 : ℚ),(165057407971/200000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-3591738813121/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (21383588506753/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3914927003019967/348378000000000000 : ℚ), (-11095761120273/407600000000000 : ℚ), (-1999025390564091/1630000000000000 : ℚ)]
            pairSlope := ![(-1798052399512187/10886812500000000 : ℚ), (17491256380901/79609375000000 : ℚ), (829174766037359/376937500000000 : ℚ)]
            pairLower := ![(-1345/4336 : ℚ), (887/6016 : ℚ), (111/134 : ℚ)]
            pairUpper := ![(-49/676 : ℚ), (953/3008 : ℚ), (407/437 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(64138193091/2500000000000 : ℚ),(51310554473/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(971981295761/10000000000000 : ℚ),(485990647881/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(199968129417/5000000000000 : ℚ),(79987251767/2000000000000 : ℚ)⟩, ⟨(51724157883/10000000000000 : ℚ),(12931039471/2500000000000 : ℚ)⟩, ⟨(2978996551651/5000000000000 : ℚ),(5957993103303/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(458739169/625000000000 : ℚ),(1467965341/2000000000000 : ℚ)⟩, ⟨(211939274483/5000000000000 : ℚ),(423878548967/10000000000000 : ℚ)⟩, ⟨(4111787652491/5000000000000 : ℚ),(8223575304983/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-13409599753459/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (70526775638799/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1104815729319877/854525000000000000 : ℚ), (-36216522151999/1273750000000000 : ℚ), (-4332656899751/2875000000000 : ℚ)]
            pairSlope := ![(-652635330893351/6675976562500000 : ℚ), (1842555552563/7960937500000 : ℚ), (7207656899751/2875000000000 : ℚ)]
            pairLower := ![(-1069/4336 : ℚ), (887/6016 : ℚ), (245/268 : ℚ)]
            pairUpper := ![(-9/676 : ℚ), (953/3008 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(394399992747/10000000000000 : ℚ),(98599998187/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(653025700359/5000000000000 : ℚ),(1306051400719/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(228086071733/10000000000000 : ℚ),(114043035867/5000000000000 : ℚ)⟩, ⟨(56919704801/10000000000000 : ℚ),(28459852401/5000000000000 : ℚ)⟩, ⟨(7848460626939/10000000000000 : ℚ),(392423031347/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(86218149/10000000000000 : ℚ),(1724363/200000000000 : ℚ)⟩, ⟨(448952801091/10000000000000 : ℚ),(112238200273/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-5200723507011/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (27063364171811/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1031097608432781/854525000000000000 : ℚ), (-11095761120273/407600000000000 : ℚ), (-89007033349247/57500000000000 : ℚ)]
            pairSlope := ![(-4868299508975799/53407812500000000 : ℚ), (17491256380901/79609375000000 : ℚ), (146507033349247/57500000000000 : ℚ)]
            pairLower := ![(-1069/4336 : ℚ), (887/6016 : ℚ), (245/268 : ℚ)]
            pairUpper := ![(-9/676 : ℚ), (953/3008 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(371480250499/10000000000000 : ℚ),(742960501/20000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12301529169/100000000000 : ℚ),(1230152916901/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(212663612591/10000000000000 : ℚ),(13291475787/625000000000 : ℚ)⟩, ⟨(51724157883/10000000000000 : ℚ),(12931039471/2500000000000 : ℚ)⟩, ⟨(3906663930229/5000000000000 : ℚ),(7813327860459/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(69472589/10000000000000 : ℚ),(6947259/1000000000000 : ℚ)⟩, ⟨(211939274483/5000000000000 : ℚ),(423878548967/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/2 : ℚ)

private def cell110Data : CertificateTree :=
  (.cell
    { offset := ![(-36485447045997/200000000000000 : ℚ), (-348346939337/200000000000000 : ℚ), (-17/10 : ℚ), (-191309671761/200000000000000 : ℚ)]
      slope := ![(-26490274157727/40000000000000 : ℚ), (-7081688365533/200000000000000 : ℚ), (27/10 : ℚ), (4855790195613/200000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-260930444860067/3510000000000000 : ℚ), (351478210437/35125000000000 : ℚ), (-5263845581335503/8915000000000000 : ℚ)]
      pairSlope := ![(-1949415594809/3427734375000 : ℚ), (5416197421517/87812500000000 : ℚ), (25920665814279651/17830000000000000 : ℚ)]
      pairLower := ![(-5/8 : ℚ), (-173/1504 : ℚ), (44/83 : ℚ)]
      pairUpper := ![(-151/1084 : ℚ), (389/1504 : ℚ), (57/67 : ℚ)]
      anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(112535101/200000000000 : ℚ),(5626755051/10000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89922040659/10000000000000 : ℚ),(4496102033/500000000000 : ℚ)⟩]
      lowerPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(1819848931/625000000000 : ℚ),(29117582897/10000000000000 : ℚ)⟩, ⟨(1802234823713/10000000000000 : ℚ),(901117411857/5000000000000 : ℚ)⟩]
      upperPowers := ![⟨(24413424353/5000000000000 : ℚ),(48826848707/10000000000000 : ℚ)⟩, ⟨(129797034459/5000000000000 : ℚ),(259594068919/10000000000000 : ℚ)⟩, ⟨(1615846685351/2500000000000 : ℚ),(1292677348281/2000000000000 : ℚ)⟩] }
    { offset := ![(-14415101125373/80000000000000 : ℚ), (-126270127561/80000000000000 : ℚ), (-7/4 : ℚ), (-13716257623/16000000000000 : ℚ)]
      slope := ![(-51776689756363/80000000000000 : ℚ), (-2539833422621/80000000000000 : ℚ), (11/4 : ℚ), (1722298517071/80000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-769282936047089/10530000000000000 : ℚ), (52139451277459/5620000000000000 : ℚ), (-10640631318744229/17830000000000000 : ℚ)]
      pairSlope := ![(-91515449307629/164531250000000 : ℚ), (10174957609049/175625000000000 : ℚ), (1621523842261923/1114375000000000 : ℚ)]
      pairLower := ![(-5/8 : ℚ), (-173/1504 : ℚ), (44/83 : ℚ)]
      pairUpper := ![(-151/1084 : ℚ), (389/1504 : ℚ), (57/67 : ℚ)]
      anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(979732687/2000000000000 : ℚ),(1224665859/2500000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7828629623/1000000000000 : ℚ),(78286296231/10000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(26133358963/10000000000000 : ℚ),(6533339741/2500000000000 : ℚ)⟩, ⟨(436485795391/2500000000000 : ℚ),(349188636313/2000000000000 : ℚ)⟩]
      upperPowers := ![⟨(22122086357/5000000000000 : ℚ),(8848834543/2000000000000 : ℚ)⟩, ⟨(24262181873/1000000000000 : ℚ),(242621818731/10000000000000 : ℚ)⟩, ⟨(1602839934763/2500000000000 : ℚ),(6411359739053/10000000000000 : ℚ)⟩] }
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-7/16 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 2 (-7/16 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-224953956893/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (1075445926551/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-7212465314927613/69383750000000000 : ℚ), (65215731752623/15790000000000000 : ℚ), (-1744331892435101/1658500000000000 : ℚ)]
        pairSlope := ![(-8918421910176039/17345937500000000 : ℚ), (261339945907/24671875000000 : ℚ), (41649375276873/20731250000000 : ℚ)]
        pairLower := ![(-203/408 : ℚ), (-173/1504 : ℚ), (127/166 : ℚ)]
        pairUpper := ![(-1069/4336 : ℚ), (887/6016 : ℚ), (245/268 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(413518303/625000000000 : ℚ),(6616292849/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24894581633/2500000000000 : ℚ),(99578326533/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1518647089051/10000000000000 : ℚ),(379661772263/2500000000000 : ℚ)⟩, ⟨(1819848931/625000000000 : ℚ),(29117582897/10000000000000 : ℚ)⟩, ⟨(4852641509739/10000000000000 : ℚ),(242632075487/500000000000 : ℚ)⟩]
        upperPowers := ![⟨(228086071733/10000000000000 : ℚ),(114043035867/5000000000000 : ℚ)⟩, ⟨(56919704801/10000000000000 : ℚ),(28459852401/5000000000000 : ℚ)⟩, ⟨(7848460626939/10000000000000 : ℚ),(392423031347/500000000000 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-80884489753/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (1912978103861/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-28278320397592443/277535000000000000 : ℚ), (14743351664199/3947500000000000 : ℚ), (-17800624855149571/16585000000000000 : ℚ)]
        pairSlope := ![(-1733004690697677/3469187500000000 : ℚ), (30069188731/3083984375000 : ℚ), (16823305718247307/8292500000000000 : ℚ)]
        pairLower := ![(-203/408 : ℚ), (-173/1504 : ℚ), (127/166 : ℚ)]
        pairUpper := ![(-1069/4336 : ℚ), (887/6016 : ℚ), (245/268 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22568217/39062500000 : ℚ),(5777463553/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3478142007/400000000000 : ℚ),(2717298443/312500000000 : ℚ)⟩]
        lowerPowers := ![⟨(1466556015961/10000000000000 : ℚ),(733278007981/5000000000000 : ℚ)⟩, ⟨(26133358963/10000000000000 : ℚ),(6533339741/2500000000000 : ℚ)⟩, ⟨(4788097556871/10000000000000 : ℚ),(598512194609/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(212663612591/10000000000000 : ℚ),(13291475787/625000000000 : ℚ)⟩, ⟨(51724157883/10000000000000 : ℚ),(12931039471/2500000000000 : ℚ)⟩, ⟨(3906663930229/5000000000000 : ℚ),(7813327860459/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-872761405869/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (12626579087343/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-10884112730977181/184970000000000000 : ℚ), (65215731752623/15790000000000000 : ℚ), (-23365278130053/16250000000000 : ℚ)]
        pairSlope := ![(-4363254656306267/11560625000000000 : ℚ), (261339945907/24671875000000 : ℚ), (39615278130053/16250000000000 : ℚ)]
        pairLower := ![(-59/136 : ℚ), (-173/1504 : ℚ), (293/332 : ℚ)]
        pairUpper := ![(-793/4336 : ℚ), (887/6016 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3208681639/1250000000000 : ℚ),(25669453113/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116912769327/5000000000000 : ℚ),(46765107731/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(1819848931/625000000000 : ℚ),(29117582897/10000000000000 : ℚ)⟩, ⟨(7136244954453/10000000000000 : ℚ),(3568122477227/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(101834882639/10000000000000 : ℚ),(1272936033/125000000000 : ℚ)⟩, ⟨(56919704801/10000000000000 : ℚ),(28459852401/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-321788771287/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (4606179497777/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1321376708546537/23121250000000000 : ℚ), (14743351664199/3947500000000000 : ℚ), (-9592062907253/6500000000000 : ℚ)]
        pairSlope := ![(-2101917094833221/5780312500000000 : ℚ), (30069188731/3083984375000 : ℚ), (16092062907253/6500000000000 : ℚ)]
        pairLower := ![(-59/136 : ℚ), (-173/1504 : ℚ), (293/332 : ℚ)]
        pairUpper := ![(-793/4336 : ℚ), (887/6016 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22984912233/10000000000000 : ℚ),(11492456117/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(209371795353/10000000000000 : ℚ),(104685897677/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(26133358963/10000000000000 : ℚ),(6533339741/2500000000000 : ℚ)⟩, ⟨(3545897930067/5000000000000 : ℚ),(1418359172027/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(93541808669/10000000000000 : ℚ),(9354180867/1000000000000 : ℚ)⟩, ⟨(51724157883/10000000000000 : ℚ),(12931039471/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-986328288753/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (37568824307667/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-28426530853533643/1951190000000000000 : ℚ), (-43387329531179/4286000000000000 : ℚ), (-16133041918164359/13940000000000000 : ℚ)]
          pairSlope := ![(-22970883227346767/121949375000000000 : ℚ), (1459776536609/10463867187500 : ℚ), (59304263922707231/27880000000000000 : ℚ)]
          pairLower := ![(-2935/9232 : ℚ), (969/12032 : ℚ), (298/367 : ℚ)]
          pairUpper := ![(-91/1084 : ℚ), (389/1504 : ℚ), (62/67 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(36262069439/2500000000000 : ℚ),(145048277757/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34785948433/500000000000 : ℚ),(695718968661/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(453151306417/10000000000000 : ℚ),(226575653209/5000000000000 : ℚ)⟩, ⟨(5560733471/5000000000000 : ℚ),(11121466943/10000000000000 : ℚ)⟩, ⟨(2849413934883/5000000000000 : ℚ),(5698827869767/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(6220176407/5000000000000 : ℚ),(2488070563/2000000000000 : ℚ)⟩, ⟨(129797034459/5000000000000 : ℚ),(259594068919/10000000000000 : ℚ)⟩, ⟨(1622129752429/2000000000000 : ℚ),(4055324381073/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-1877563131959/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (14151760233149/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-16226482260894731/1170714000000000000 : ℚ), (-204586414518339/21430000000000000 : ℚ), (-8245658742862801/6970000000000000 : ℚ)]
          pairSlope := ![(-32596688623200137/182924062500000000 : ℚ), (10942375863357/83710937500000 : ℚ), (2999201199606417/1394000000000000 : ℚ)]
          pairLower := ![(-2935/9232 : ℚ), (969/12032 : ℚ), (298/367 : ℚ)]
          pairUpper := ![(-91/1084 : ℚ), (389/1504 : ℚ), (62/67 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134111652281/10000000000000 : ℚ),(67055826141/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(643261828779/10000000000000 : ℚ),(32163091439/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(213958160897/5000000000000 : ℚ),(85583264359/2000000000000 : ℚ)⟩, ⟨(9805310999/10000000000000 : ℚ),(9805311/10000000000 : ℚ)⟩, ⟨(1409947877809/2500000000000 : ℚ),(5639791511237/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2747725293/2500000000000 : ℚ),(10990901173/10000000000000 : ℚ)⟩, ⟨(24262181873/1000000000000 : ℚ),(242621818731/10000000000000 : ℚ)⟩, ⟨(1009907161037/1250000000000 : ℚ),(8079257288297/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-7752969068299/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (49949951004639/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-515260588760183/164070000000000000 : ℚ), (-43387329531179/4286000000000000 : ℚ), (-513713255916037/345000000000000 : ℚ)]
          pairSlope := ![(-115045353846881/1025437500000000 : ℚ), (1459776536609/10463867187500 : ℚ), (858713255916037/345000000000000 : ℚ)]
          pairLower := ![(-2383/9232 : ℚ), (969/12032 : ℚ), (665/734 : ℚ)]
          pairUpper := ![(-31/1084 : ℚ), (389/1504 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(228028502007/10000000000000 : ℚ),(28503562751/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(462499546339/5000000000000 : ℚ),(924999092679/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1290940631/50000000000 : ℚ),(258188126201/10000000000000 : ℚ)⟩, ⟨(5560733471/5000000000000 : ℚ),(11121466943/10000000000000 : ℚ)⟩, ⟨(1915045465997/2500000000000 : ℚ),(7660181863989/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13587123/200000000000 : ℚ),(679356151/10000000000000 : ℚ)⟩, ⟨(129797034459/5000000000000 : ℚ),(259594068919/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-595305036639/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (18973890021229/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8448032694404713/2871225000000000000 : ℚ), (-204586414518339/21430000000000000 : ℚ), (-263777927196899/172500000000000 : ℚ)]
          pairSlope := ![(-4704981186452863/44862890625000000 : ℚ), (10942375863357/83710937500000 : ℚ), (436277927196899/172500000000000 : ℚ)]
          pairLower := ![(-2383/9232 : ℚ), (969/12032 : ℚ), (665/734 : ℚ)]
          pairUpper := ![(-31/1084 : ℚ), (389/1504 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42521788331/2000000000000 : ℚ),(26576117707/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(862449546419/10000000000000 : ℚ),(43122477321/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(241283529981/10000000000000 : ℚ),(120641764991/5000000000000 : ℚ)⟩, ⟨(9805310999/10000000000000 : ℚ),(9805311/10000000000 : ℚ)⟩, ⟨(1524492722401/2000000000000 : ℚ),(3811231806003/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(568740469/10000000000000 : ℚ),(56874047/1000000000000 : ℚ)⟩, ⟨(24262181873/1000000000000 : ℚ),(242621818731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-427928489923/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (4441423983579/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3732726465171679/217274000000000000 : ℚ), (-2646911630527/2810000000000000 : ℚ), (-85122736053354281/76815000000000000 : ℚ)]
          pairSlope := ![(-2725305010962477/13579625000000000 : ℚ), (95745543387/1372070312500 : ℚ), (3182976642676309/1536300000000000 : ℚ)]
          pairLower := ![(-265/816 : ℚ), (41/3008 : ℚ), (263/332 : ℚ)]
          pairUpper := ![(-217/2308 : ℚ), (603/3008 : ℚ), (337/367 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62930660281/10000000000000 : ℚ),(31465330141/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(205621480721/5000000000000 : ℚ),(411242961443/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(479954901239/10000000000000 : ℚ),(11998872531/250000000000 : ℚ)⟩, ⟨(11483553/1250000000000 : ℚ),(3674737/400000000000 : ℚ)⟩, ⟨(53309878771/100000000000 : ℚ),(5330987877101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4223228871/2500000000000 : ℚ),(3378583097/2000000000000 : ℚ)⟩, ⟨(16308597321/1250000000000 : ℚ),(130468778569/10000000000000 : ℚ)⟩, ⟨(317733019653/400000000000 : ℚ),(3971662745663/5000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-802099996961/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (8236815711223/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17789802669863427/1086370000000000000 : ℚ), (-4891506510427/5620000000000000 : ℚ), (-173891061862486043/153630000000000000 : ℚ)]
          pairSlope := ![(-1613704487417721/8487265625000000 : ℚ), (5655083269281/87812500000000 : ℚ), (80425582208355929/38407500000000000 : ℚ)]
          pairLower := ![(-265/816 : ℚ), (41/3008 : ℚ), (263/332 : ℚ)]
          pairUpper := ![(-217/2308 : ℚ), (603/3008 : ℚ), (337/367 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14323214231/2500000000000 : ℚ),(2291714277/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187200357073/5000000000000 : ℚ),(374400714147/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(56713732411/1250000000000 : ℚ),(453709859289/10000000000000 : ℚ)⟩, ⟨(74112517/10000000000000 : ℚ),(37056259/5000000000000 : ℚ)⟩, ⟨(5269247257501/10000000000000 : ℚ),(2634623628751/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(234523211/156250000000 : ℚ),(3001897101/2000000000000 : ℚ)⟩, ⟨(6019751657/500000000000 : ℚ),(120395033141/10000000000000 : ℚ)⟩, ⟨(790952768849/1000000000000 : ℚ),(7909527688491/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-3895953343489/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (32386762896813/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-452765242925853/88812500000000000 : ℚ), (-2646911630527/2810000000000000 : ℚ), (-63279143949103/43125000000000 : ℚ)]
          pairSlope := ![(-1397371747251999/11101562500000000 : ℚ), (95745543387/1372070312500 : ℚ), (106404143949103/43125000000000 : ℚ)]
          pairLower := ![(-73/272 : ℚ), (41/3008 : ℚ), (595/664 : ℚ)]
          pairUpper := ![(-97/2308 : ℚ), (603/3008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57293431521/5000000000000 : ℚ),(114586863043/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(599754868459/10000000000000 : ℚ),(29987743423/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(286837336721/10000000000000 : ℚ),(143418668361/5000000000000 : ℚ)⟩, ⟨(11483553/1250000000000 : ℚ),(3674737/400000000000 : ℚ)⟩, ⟨(7436044724117/10000000000000 : ℚ),(3718022362059/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1921086899/10000000000000 : ℚ),(19210869/100000000000 : ℚ)⟩, ⟨(16308597321/1250000000000 : ℚ),(130468778569/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-1476797397471/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (12146593994469/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1702493146982161/355250000000000000 : ℚ), (-4891506510427/5620000000000000 : ℚ), (-25986990772361/17250000000000 : ℚ)]
          pairSlope := ![(-2618417145125469/22203125000000000 : ℚ), (5655083269281/87812500000000 : ℚ), (43236990772361/17250000000000 : ℚ)]
          pairLower := ![(-73/272 : ℚ), (41/3008 : ℚ), (595/664 : ℚ)]
          pairUpper := ![(-97/2308 : ℚ), (603/3008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105485528389/10000000000000 : ℚ),(10548552839/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(552117908839/10000000000000 : ℚ),(13802947721/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(268579820499/10000000000000 : ℚ),(537159641/20000000000 : ℚ)⟩, ⟨(74112517/10000000000000 : ℚ),(37056259/5000000000000 : ℚ)⟩, ⟨(28888132819/39062500000 : ℚ),(1479072400333/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(819773379/5000000000000 : ℚ),(1639546759/10000000000000 : ℚ)⟩, ⟨(6019751657/500000000000 : ℚ),(120395033141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-1,0] : Fin 4 → ℝ) i) ((![3/4,0,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![1/2,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![3/4,0,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![3/4,0,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace1Part003
end

section
namespace HlawkaHalfMinSixRelativeFace0Part005
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 1 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) 1 (3/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 1 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-78202078722049/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (8562211543377/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-142691666790063/3565625000000000 : ℚ), (-2211051916958817/2186000000000000 : ℚ), (-6747890666251617/15710000000000000 : ℚ)]
          pairSlope := ![(19460894755231/55712890625000 : ℚ), (2664156378640939/1366250000000000 : ℚ), (144963609698421/122734375000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (53/67 : ℚ), (1447/3008 : ℚ)]
          pairUpper := ![(7873/17344 : ℚ), (203/236 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1150030569441/5000000000000 : ℚ),(2300061138883/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3963986825637/10000000000000 : ℚ),(1981993412819/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(531059131191/1000000000000 : ℚ),(5310591311911/10000000000000 : ℚ)⟩, ⟨(693242040937/5000000000000 : ℚ),(2218374531/16000000000 : ℚ)⟩]
          upperPowers := ![⟨(1185429317407/10000000000000 : ℚ),(37044666169/312500000000 : ℚ)⟩, ⟨(1664626879159/2500000000000 : ℚ),(6658507516637/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-6267260845683/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (84866294904831/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-315984202236709/8150000000000000 : ℚ), (-5635982078708571/5465000000000000 : ℚ), (-6778854598737003/15710000000000000 : ℚ)]
          pairSlope := ![(42844365994603/127343750000000 : ℚ), (5375425451258801/2732500000000000 : ℚ), (144195549188643/122734375000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (53/67 : ℚ), (1447/3008 : ℚ)]
          pairUpper := ![(7873/17344 : ℚ), (203/236 : ℚ), (95/128 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(447661488977/2000000000000 : ℚ),(1119153722443/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385755885931/1000000000000 : ℚ),(3857558859311/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(5248714302957/10000000000000 : ℚ),(2624357151479/5000000000000 : ℚ)⟩, ⟨(167083835359/1250000000000 : ℚ),(1336670682873/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1139528556671/10000000000000 : ℚ),(8902566849/78125000000 : ℚ)⟩, ⟨(3304274360087/5000000000000 : ℚ),(264341948807/400000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-59326609113251/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (179882978260239/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1716104947273/42382812500000 : ℚ), (-556344414361551/617500000000000 : ℚ), (-3642544372726261/11815000000000000 : ℚ)]
          pairSlope := ![(29929214302413/84765625000000 : ℚ), (8966838819872727/4940000000000000 : ℚ), (9062283869317/9230468750000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (62/83 : ℚ), (601/1504 : ℚ)]
          pairUpper := ![(1493/3264 : ℚ), (56/67 : ℚ), (16705/24064 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(348980053607/2000000000000 : ℚ),(436225067009/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1665583132039/5000000000000 : ℚ),(3331166264079/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(168043574973/2000000000000 : ℚ),(420108937433/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1210141279757/10000000000000 : ℚ),(605070639879/5000000000000 : ℚ)⟩, ⟨(6161773152911/10000000000000 : ℚ),(385110822057/625000000000 : ℚ)⟩, ⟨(373243613103/1000000000000 : ℚ),(3732436131031/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-23651427608071/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (70954134258227/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12164564683813/310000000000000 : ℚ), (-2264216278800003/2470000000000000 : ℚ), (-21835385090751179/70890000000000000 : ℚ)]
          pairSlope := ![(1647854710833/4843750000000 : ℚ), (9027263630901251/4940000000000000 : ℚ), (134532011594881/138457031250000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (62/83 : ℚ), (601/1504 : ℚ)]
          pairUpper := ![(1493/3264 : ℚ), (56/67 : ℚ), (16705/24064 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1689387686289/10000000000000 : ℚ),(168938768629/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(806296980207/2500000000000 : ℚ),(3225187920829/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(8025521237/100000000000 : ℚ),(802552123701/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9309825601/80000000000 : ℚ),(581864100063/5000000000000 : ℚ)⟩, ⟨(3053383617911/5000000000000 : ℚ),(6106767235823/10000000000000 : ℚ)⟩, ⟨(3664935349123/10000000000000 : ℚ),(916233837281/2500000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-23521111471227/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (276759376643781/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-260271582480071471/1515020000000000000 : ℚ), (-2211051916958817/2186000000000000 : ℚ), (-356855157633307/523000000000000 : ℚ)]
          pairSlope := ![(33267821935389603/47344375000000000 : ℚ), (2664156378640939/1366250000000000 : ℚ), (31658816068891/20429687500000 : ℚ)]
          pairLower := ![(565/1888 : ℚ), (53/67 : ℚ), (7349/12032 : ℚ)]
          pairUpper := ![(5163/8672 : ℚ), (203/236 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3458986981061/10000000000000 : ℚ),(1729493490531/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5125173641551/10000000000000 : ℚ),(320323352597/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(48110010227/1250000000000 : ℚ),(384880081817/10000000000000 : ℚ)⟩, ⟨(531059131191/1000000000000 : ℚ),(5310591311911/10000000000000 : ℚ)⟩, ⟨(20639262541/78125000000 : ℚ),(2641825605249/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2465549412943/10000000000000 : ℚ),(154096838309/625000000000 : ℚ)⟩, ⟨(1664626879159/2500000000000 : ℚ),(6658507516637/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-47483090766409/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (110558791264009/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-257472016418458499/1515020000000000000 : ℚ), (-5635982078708571/5465000000000000 : ℚ), (-18069191029920537/26150000000000000 : ℚ)]
          pairSlope := ![(32619032607509821/47344375000000000 : ℚ), (5375425451258801/2732500000000000 : ℚ), (39666608054439/25537109375000 : ℚ)]
          pairLower := ![(565/1888 : ℚ), (53/67 : ℚ), (7349/12032 : ℚ)]
          pairUpper := ![(5163/8672 : ℚ), (203/236 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(423956167557/1250000000000 : ℚ),(3391649340457/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5025399602909/10000000000000 : ℚ),(502539960291/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(362349577367/10000000000000 : ℚ),(45293697171/1250000000000 : ℚ)⟩, ⟨(5248714302957/10000000000000 : ℚ),(2624357151479/5000000000000 : ℚ)⟩, ⟨(128874997747/500000000000 : ℚ),(2577499954941/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(37538151229/156250000000 : ℚ),(2402441678657/10000000000000 : ℚ)⟩, ⟨(3304274360087/5000000000000 : ℚ),(264341948807/400000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-99591026109901/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (49850356836663/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-58816741428118701/328745000000000000 : ℚ), (-556344414361551/617500000000000 : ℚ), (-16697116504865519/29650000000000000 : ℚ)]
          pairSlope := ![(3695445980644629/5136640625000000 : ℚ), (8966838819872727/4940000000000000 : ℚ), (20066417014279/14477539062500 : ℚ)]
          pairLower := ![(2645/8672 : ℚ), (62/83 : ℚ), (3307/6016 : ℚ)]
          pairUpper := ![(983/1632 : ℚ), (56/67 : ℚ), (9579/12032 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73228695669/250000000000 : ℚ),(2929147826761/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1153943445293/2500000000000 : ℚ),(4615773781173/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(405160687481/10000000000000 : ℚ),(202580343741/5000000000000 : ℚ)⟩, ⟨(35541580993/78125000000 : ℚ),(909864473421/2000000000000 : ℚ)⟩, ⟨(99382792627/500000000000 : ℚ),(1987655852541/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2544193163073/10000000000000 : ℚ),(1272096581537/5000000000000 : ℚ)⟩, ⟨(6161773152911/10000000000000 : ℚ),(385110822057/625000000000 : ℚ)⟩, ⟨(1350804048849/2500000000000 : ℚ),(5403216195397/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-8017226624111/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (99264060260431/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-58224643011243229/328745000000000000 : ℚ), (-2264216278800003/2470000000000000 : ℚ), (-16853249792529021/29650000000000000 : ℚ)]
          pairSlope := ![(906445316115543/1284160156250000 : ℚ), (9027263630901251/4940000000000000 : ℚ), (160406409865743/115820312500000 : ℚ)]
          pairLower := ![(2645/8672 : ℚ), (62/83 : ℚ), (3307/6016 : ℚ)]
          pairUpper := ![(983/1632 : ℚ), (56/67 : ℚ), (9579/12032 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(572659044579/2000000000000 : ℚ),(178955951431/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(451200273911/1000000000000 : ℚ),(4512002739111/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(381805886397/10000000000000 : ℚ),(190902943199/5000000000000 : ℚ)⟩, ⟨(4483450632531/10000000000000 : ℚ),(1120862658133/2500000000000 : ℚ)⟩, ⟨(482266970333/2500000000000 : ℚ),(1929067881333/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2480514381853/10000000000000 : ℚ),(1240257190927/5000000000000 : ℚ)⟩, ⟨(3053383617911/5000000000000 : ℚ),(6106767235823/10000000000000 : ℚ)⟩, ⟨(5341970218901/10000000000000 : ℚ),(2670985109451/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/4 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 1 (5/8 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-108831610385643/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (263573023270707/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1429478537090693/9361250000000000 : ℚ), (-962682905537203/858125000000000 : ℚ), (-334076493002617/556750000000000 : ℚ)]
          pairSlope := ![(183445417868669/292539062500000 : ℚ), (1784401505407823/858125000000000 : ℚ), (123843153357827/86992187500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (56/67 : ℚ), (3563/6016 : ℚ)]
          pairUpper := ![(18329/34688 : ℚ), (415/472 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3200929717223/10000000000000 : ℚ),(400116214653/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(244049095621/500000000000 : ℚ),(4880981912421/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(6161773152911/10000000000000 : ℚ),(385110822057/625000000000 : ℚ)⟩, ⟨(2430925144817/10000000000000 : ℚ),(1215462572409/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1786449232461/10000000000000 : ℚ),(893224616231/5000000000000 : ℚ)⟩, ⟨(7064581908493/10000000000000 : ℚ),(3532290954247/5000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-43877575394293/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (105140085563601/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1127590960605027/7489000000000000 : ℚ), (-15734605438591149/13730000000000000 : ℚ), (-794061520459071/1310000000000000 : ℚ)]
          pairSlope := ![(89579187173967/146269531250000 : ℚ), (1803556014705581/858125000000000 : ℚ), (3641677006171/2558593750000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (56/67 : ℚ), (3563/6016 : ℚ)]
          pairUpper := ![(18329/34688 : ℚ), (415/472 : ℚ), (199/256 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1567056264081/5000000000000 : ℚ),(3134112528163/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(955818959669/2000000000000 : ℚ),(2389547399173/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(3053383617911/5000000000000 : ℚ),(6106767235823/10000000000000 : ℚ)⟩, ⟨(1184041678607/5000000000000 : ℚ),(473616671443/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1730368714757/10000000000000 : ℚ),(865184357379/5000000000000 : ℚ)⟩, ⟨(877408389597/1250000000000 : ℚ),(7019267116777/10000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-132901490684917/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (298907588791737/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4391755592837911/17050000000000000 : ℚ), (-3793606696114867/3170000000000000 : ℚ), (-222157781282419/309531250000000 : ℚ)]
          pairSlope := ![(453046098387207/532812500000000 : ℚ), (107261707006767/49531250000000 : ℚ), (30681087685007/19345703125000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (115/134 : ℚ), (7795/12032 : ℚ)]
          pairUpper := ![(1307/2168 : ℚ), (53/59 : ℚ), (13/16 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977216843271/2500000000000 : ℚ),(781773474617/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1107065143673/2000000000000 : ℚ),(2767662859183/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(413600667243/625000000000 : ℚ),(6617610675889/10000000000000 : ℚ)⟩, ⟨(3097357963643/10000000000000 : ℚ),(774339490911/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(637564379083/2500000000000 : ℚ),(2550257516333/10000000000000 : ℚ)⟩, ⟨(467869175721/625000000000 : ℚ),(7485906811537/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-53780440928631/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (119677153194841/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2184767112229723/8525000000000000 : ℚ), (-242495329310011/198125000000000 : ℚ), (-14408634755100787/19810000000000000 : ℚ)]
          pairSlope := ![(223131257833401/266406250000000 : ℚ), (1356779734533/619140625000 : ℚ), (61539432377021/38691406250000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (115/134 : ℚ), (7795/12032 : ℚ)]
          pairUpper := ![(1307/2168 : ℚ), (53/59 : ℚ), (13/16 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3841460066329/10000000000000 : ℚ),(384146006633/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1087974119953/2000000000000 : ℚ),(2719935299883/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(6567209417871/10000000000000 : ℚ),(410450588617/625000000000 : ℚ)⟩, ⟨(1515428041221/5000000000000 : ℚ),(3030856082443/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2486536574817/10000000000000 : ℚ),(1243268287409/5000000000000 : ℚ)⟩, ⟨(7445872742031/10000000000000 : ℚ),(465367046377/625000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-7385379506729/40000000000000 : ℚ), (-17/10 : ℚ), (-17864277860977/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (133458152027283/200000000000000 : ℚ), (27/10 : ℚ), (232744269343437/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-137494292349279/893125000000000 : ℚ), (-6502855744330409/6340000000000000 : ℚ), (-7975898631653497/16655000000000000 : ℚ)]
          pairSlope := ![(14090531193207/22328125000000 : ℚ), (6232993053570003/3170000000000000 : ℚ), (40482159287081/32529296875000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (133/166 : ℚ), (1589/3008 : ℚ)]
          pairUpper := ![(3469/6528 : ℚ), (115/134 : ℚ), (35417/48128 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(135760652697/1250000000000 : ℚ),(1086085221577/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(656774921359/2500000000000 : ℚ),(2627099685437/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(617861814941/2500000000000 : ℚ),(494289451953/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(862015812383/2000000000000 : ℚ),(1077519765479/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1099354069953/2000000000000 : ℚ),(2748385174883/5000000000000 : ℚ)⟩, ⟨(1785189715817/10000000000000 : ℚ),(892594857909/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(226754142121/1250000000000 : ℚ),(1814033136969/10000000000000 : ℚ)⟩, ⟨(413600667243/625000000000 : ℚ),(6617610675889/10000000000000 : ℚ)⟩, ⟨(2184578664943/5000000000000 : ℚ),(4369157329887/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-14592764297647/80000000000000 : ℚ), (-7/4 : ℚ), (-35880142061271/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (417454976631/640000000000 : ℚ), (11/4 : ℚ), (3700134190533/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-216954386466207/1429000000000000 : ℚ), (-3315976230582041/3170000000000000 : ℚ), (-188088701198417/390351562500000 : ℚ)]
          pairSlope := ![(17205087904647/27910156250000 : ℚ), (3144794506740697/1585000000000000 : ℚ), (120956720509313/97587890625000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (133/166 : ℚ), (1589/3008 : ℚ)]
          pairUpper := ![(3469/6528 : ℚ), (115/134 : ℚ), (35417/48128 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1042340306973/10000000000000 : ℚ),(521170153487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2562867290089/10000000000000 : ℚ),(256286729009/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(296487909539/1250000000000 : ℚ),(2371903276313/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4204697943787/10000000000000 : ℚ),(1051174485947/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(5436191792717/10000000000000 : ℚ),(2718095896359/5000000000000 : ℚ)⟩, ⟨(1729126153007/10000000000000 : ℚ),(108070384563/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1757585349237/10000000000000 : ℚ),(878792674619/5000000000000 : ℚ)⟩, ⟨(6567209417871/10000000000000 : ℚ),(410450588617/625000000000 : ℚ)⟩, ⟨(2151336698943/5000000000000 : ℚ),(4302673397887/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-58617923270989/200000000000000 : ℚ), (-17/10 : ℚ), (-113771600584869/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (178527026062503/200000000000000 : ℚ), (27/10 : ℚ), (271043795139777/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-64777482422353/250000000000000 : ℚ), (-2583441935768563/2326000000000000 : ℚ), (-1671604196880407/2782500000000000 : ℚ)]
          pairSlope := ![(86739999815253/101562500000000 : ℚ), (1502366407391399/726875000000000 : ℚ), (123876166402321/86953125000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (275/332 : ℚ), (3565/6016 : ℚ)]
          pairUpper := ![(247/408 : ℚ), (59/67 : ℚ), (2339/3008 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(215507070849/1250000000000 : ℚ),(1724056566793/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(836555886653/2500000000000 : ℚ),(3346223546613/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1653028019097/5000000000000 : ℚ),(661211207639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40154636317/80000000000 : ℚ),(2509664769813/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3006737067547/5000000000000 : ℚ),(1202694827019/2000000000000 : ℚ)⟩, ⟨(1217305578279/5000000000000 : ℚ),(2434611156559/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1289642502909/5000000000000 : ℚ),(2579285005819/10000000000000 : ℚ)⟩, ⟨(709411891653/1000000000000 : ℚ),(7094118916531/10000000000000 : ℚ)⟩, ⟨(5070274271501/10000000000000 : ℚ),(2535137135751/5000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-23363699498227/80000000000000 : ℚ), (-7/4 : ℚ), (-45906950941219/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (70403614539291/80000000000000 : ℚ), (11/4 : ℚ), (108209116889907/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3222899689057/12500000000000 : ℚ), (-13193007964623669/11630000000000000 : ℚ), (-6754602196721963/11130000000000000 : ℚ)]
          pairSlope := ![(2136331985001/2539062500000 : ℚ), (3036459904350821/1453750000000000 : ℚ), (61926287131361/43476562500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (275/332 : ℚ), (3565/6016 : ℚ)]
          pairUpper := ![(247/408 : ℚ), (59/67 : ℚ), (2339/3008 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1668835678443/10000000000000 : ℚ),(417208919611/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3279067924371/10000000000000 : ℚ),(819766981093/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(80004107431/250000000000 : ℚ),(3200164297241/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1229649055567/2500000000000 : ℚ),(4918596222269/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2978551970543/5000000000000 : ℚ),(5957103941087/10000000000000 : ℚ)⟩, ⟨(1185870314089/5000000000000 : ℚ),(2371740628179/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(503073184559/2000000000000 : ℚ),(628841480699/2500000000000 : ℚ)⟩, ⟨(881144911551/1250000000000 : ℚ),(7049159292409/10000000000000 : ℚ)⟩, ⟨(312931361419/625000000000 : ℚ),(1001380356541/2000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (5/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (5/8 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (9/16 : ℚ)
    (.cell
      { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-162395946573227/200000000000000 : ℚ)]
        slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (339112080920223/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-18396375591219973/50502187500000000 : ℚ), (-23589301084819/20000000000000 : ℚ), (-68736701636976477/75470000000000000 : ℚ)]
        pairSlope := ![(13475024841532423/12625546875000000 : ℚ), (2275105767765687/1060000000000000 : ℚ), (135448866553451/73701171875000 : ℚ)]
        pairLower := ![(1697/3776 : ℚ), (371/437 : ℚ), (34565/48128 : ℚ)]
        pairUpper := ![(475/676 : ℚ), (53/59 : ℚ), (7/8 : ℚ)]
        anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4776351369799/10000000000000 : ℚ),(23881756849/50000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3139926675187/5000000000000 : ℚ),(50238826803/80000000000 : ℚ)⟩]
        lowerPowers := ![⟨(46154558861/400000000000 : ℚ),(576931985763/5000000000000 : ℚ)⟩, ⟨(1606755091617/2500000000000 : ℚ),(6427020366469/10000000000000 : ℚ)⟩, ⟨(4091142585843/10000000000000 : ℚ),(1022785646461/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(3856707185151/10000000000000 : ℚ),(7532631221/19531250000 : ℚ)⟩, ⟨(467869175721/625000000000 : ℚ),(7485906811537/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩] }
      { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-65960151110921/80000000000000 : ℚ)]
        slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (136279182958567/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-196540673240859007/538690000000000000 : ℚ), (-57887302036813/48000000000000 : ℚ), (-34980458849736273/37735000000000000 : ℚ)]
        pairSlope := ![(4454752559974093/4208515625000000 : ℚ), (27620109903577147/12720000000000000 : ℚ), (68212172500097/36850585937500 : ℚ)]
        pairLower := ![(1697/3776 : ℚ), (371/437 : ℚ), (34565/48128 : ℚ)]
        pairUpper := ![(475/676 : ℚ), (53/59 : ℚ), (7/8 : ℚ)]
        anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(588929920633/1250000000000 : ℚ),(942287873013/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3097254158149/5000000000000 : ℚ),(6194508316299/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(554315611749/5000000000000 : ℚ),(1108631223499/10000000000000 : ℚ)⟩, ⟨(3187309991161/5000000000000 : ℚ),(6374619982323/10000000000000 : ℚ)⟩, ⟨(4023986854171/10000000000000 : ℚ),(1005996713543/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(947314143249/2500000000000 : ℚ),(3789256572997/10000000000000 : ℚ)⟩, ⟨(7445872742031/10000000000000 : ℚ),(465367046377/625000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩] }
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-142772460956243/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (312699805463691/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-39914398987521907/121343750000000000 : ℚ), (-71833432427473/65000000000000 : ℚ), (-56658935756039791/69090000000000000 : ℚ)]
          pairSlope := ![(3743088289117593/3791992187500000 : ℚ), (1070898882961981/520000000000000 : ℚ), (2467714366517/1435546875000 : ℚ)]
          pairLower := ![(4887/10816 : ℚ), (56/67 : ℚ), (16705/24064 : ℚ)]
          pairUpper := ![(11283/17344 : ℚ), (20/23 : ℚ), (40319/48128 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4199190028123/10000000000000 : ℚ),(1049797507031/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(723842142277/1250000000000 : ℚ),(5790737138217/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1170669444843/10000000000000 : ℚ),(292667361211/2500000000000 : ℚ)⟩, ⟨(6161773152911/10000000000000 : ℚ),(385110822057/625000000000 : ℚ)⟩, ⟨(373243613103/1000000000000 : ℚ),(3732436131031/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3132155917011/10000000000000 : ℚ),(783038979253/2500000000000 : ℚ)⟩, ⟨(857088847469/1250000000000 : ℚ),(6856710779753/10000000000000 : ℚ)⟩, ⟨(6200150497547/10000000000000 : ℚ),(1550037624387/2500000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-11570313959027/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (125365522745507/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-159550069765986381/485375000000000000 : ℚ), (-146718884321949/130000000000000 : ℚ), (-28777456392976027/34545000000000000 : ℚ)]
          pairSlope := ![(5554451045950079/5687988281250000 : ℚ), (33815088196367/16250000000000 : ℚ), (2480573214997/1435546875000 : ℚ)]
          pairLower := ![(4887/10816 : ℚ), (56/67 : ℚ), (16705/24064 : ℚ)]
          pairUpper := ![(11283/17344 : ℚ), (20/23 : ℚ), (40319/48128 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(826450997073/2000000000000 : ℚ),(2066127492683/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1424608213017/2500000000000 : ℚ),(5698432852069/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1125079123529/10000000000000 : ℚ),(112507912353/1000000000000 : ℚ)⟩, ⟨(3053383617911/5000000000000 : ℚ),(6106767235823/10000000000000 : ℚ)⟩, ⟨(3664935349123/10000000000000 : ℚ),(916233837281/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(613108214213/2000000000000 : ℚ),(1532770535533/5000000000000 : ℚ)⟩, ⟨(3404481224103/5000000000000 : ℚ),(6808962448207/10000000000000 : ℚ)⟩, ⟨(153637714103/250000000000 : ℚ),(6145508564121/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-165174551614959/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (342753850588869/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-787242178854567781/1750265000000000000 : ℚ), (-22115717502867321/18710000000000000 : ℚ), (-28324778132997047/30675000000000000 : ℚ)]
          pairSlope := ![(97654738596082343/82043671875000000 : ℚ), (2512300971945139/1169375000000000 : ℚ), (110747771262049/59912109375000 : ℚ)]
          pairLower := ![(11391/21632 : ℚ), (115/134 : ℚ), (35417/48128 : ℚ)]
          pairUpper := ![(765/1084 : ℚ), (389/437 : ℚ), (2597/3008 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4858075047497/10000000000000 : ℚ),(2429037523749/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6347293529423/10000000000000 : ℚ),(396705845589/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(442482386887/2500000000000 : ℚ),(1769929547549/10000000000000 : ℚ)⟩, ⟨(413600667243/625000000000 : ℚ),(6617610675889/10000000000000 : ℚ)⟩, ⟨(2184578664943/5000000000000 : ℚ),(4369157329887/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(780435127161/2000000000000 : ℚ),(1951087817903/5000000000000 : ℚ)⟩, ⟨(913006893827/1250000000000 : ℚ),(7304055150617/10000000000000 : ℚ)⟩, ⟨(6725492888653/10000000000000 : ℚ),(3362746444327/5000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-67109814290733/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (137785985021377/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1582145477299210211/3500530000000000000 : ℚ), (-22613660191480023/18710000000000000 : ℚ), (-19222910793989403/20450000000000000 : ℚ)]
          pairSlope := ![(19425090277398871/16408734375000000 : ℚ), (20333573076742103/9355000000000000 : ℚ), (18593165160169/9985351562500 : ℚ)]
          pairLower := ![(11391/21632 : ℚ), (115/134 : ℚ), (35417/48128 : ℚ)]
          pairUpper := ![(765/1084 : ℚ), (389/437 : ℚ), (2597/3008 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2396779081811/5000000000000 : ℚ),(4793558163623/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6262999319153/10000000000000 : ℚ),(3131499659577/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1714072701667/10000000000000 : ℚ),(428518175417/2500000000000 : ℚ)⟩, ⟨(6567209417871/10000000000000 : ℚ),(410450588617/625000000000 : ℚ)⟩, ⟨(2151336698943/5000000000000 : ℚ),(4302673397887/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(479345256039/1250000000000 : ℚ),(3834762048313/10000000000000 : ℚ)⟩, ⟨(907710721091/1250000000000 : ℚ),(7261685768729/10000000000000 : ℚ)⟩, ⟨(834533618781/1250000000000 : ℚ),(6676268950249/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 2 (13/32 : ℚ)
    (.cell
      { offset := ![(-21451523651371/200000000000000 : ℚ), (-17090455265339/40000000000000 : ℚ), (-17/10 : ℚ), (-129975052845511/200000000000000 : ℚ)]
        slope := ![(94803664627917/200000000000000 : ℚ), (226344561781923/200000000000000 : ℚ), (27/10 : ℚ), (294746405479101/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-300415678444844453/896150000000000000 : ℚ), (-6502855744330409/6340000000000000 : ℚ), (-15596008106944823/21385000000000000 : ℚ)]
        pairSlope := ![(13997407359621771/14002343750000000 : ℚ), (6232993053570003/3170000000000000 : ℚ), (2851951424477/1777343750000 : ℚ)]
        pairLower := ![(7873/17344 : ℚ), (133/166 : ℚ), (7775/12032 : ℚ)]
        pairUpper := ![(2143/3264 : ℚ), (115/134 : ℚ), (19827/24064 : ℚ)]
        anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(2513302244901/10000000000000 : ℚ),(1256651122451/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152911826877/400000000000 : ℚ),(1911397835963/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1047891489731/2500000000000 : ℚ),(167662638357/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5458266768131/10000000000000 : ℚ),(1364566692033/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1185429317407/10000000000000 : ℚ),(37044666169/312500000000 : ℚ)⟩, ⟨(1099354069953/2000000000000 : ℚ),(2748385174883/5000000000000 : ℚ)⟩, ⟨(3075947728951/10000000000000 : ℚ),(384493466119/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(3210956755309/10000000000000 : ℚ),(321095675531/1000000000000 : ℚ)⟩, ⟨(413600667243/625000000000 : ℚ),(6617610675889/10000000000000 : ℚ)⟩, ⟨(1481974788357/2500000000000 : ℚ),(5927899153429/10000000000000 : ℚ)⟩] }
      { offset := ![(-8392370649961/80000000000000 : ℚ), (-34297793052737/80000000000000 : ℚ), (-7/4 : ℚ), (-52574534697143/80000000000000 : ℚ)]
        slope := ![(7339414829263/16000000000000 : ℚ), (89886072811953/80000000000000 : ℚ), (11/4 : ℚ), (117962442088513/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-600648798586825419/1792300000000000000 : ℚ), (-3315976230582041/3170000000000000 : ℚ), (-6324156726300729/8554000000000000 : ℚ)]
        pairSlope := ![(27705352722922533/28004687500000000 : ℚ), (3144794506740697/1585000000000000 : ℚ), (114450150753/71093750000 : ℚ)]
        pairLower := ![(7873/17344 : ℚ), (133/166 : ℚ), (7775/12032 : ℚ)]
        pairUpper := ![(2143/3264 : ℚ), (115/134 : ℚ), (19827/24064 : ℚ)]
        anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(612460590227/2500000000000 : ℚ),(2449842360909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3755323906937/10000000000000 : ℚ),(1877661953469/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(4085730582361/10000000000000 : ℚ),(2042865291181/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5361929185841/10000000000000 : ℚ),(2680964592921/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1139528556671/10000000000000 : ℚ),(8902566849/78125000000 : ℚ)⟩, ⟨(5436191792717/10000000000000 : ℚ),(2718095896359/5000000000000 : ℚ)⟩, ⟨(752379733091/2500000000000 : ℚ),(601903786473/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(393014044793/1250000000000 : ℚ),(628822471669/2000000000000 : ℚ)⟩, ⟨(6567209417871/10000000000000 : ℚ),(410450588617/625000000000 : ℚ)⟩, ⟨(5870772701189/10000000000000 : ℚ),(587077270119/1000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-40111377951451/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-153132445688613/200000000000000 : ℚ)]
        slope := ![(140593227383439/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (65360096717031/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-294486508121724797/645322000000000000 : ℚ), (-2583441935768563/2326000000000000 : ℚ), (-31772539755330027/37850000000000000 : ℚ)]
        pairSlope := ![(30292888857302433/25207890625000000 : ℚ), (1502366407391399/726875000000000 : ℚ), (16141577403183/9240722656250 : ℚ)]
        pairLower := ![(18329/34688 : ℚ), (275/332 : ℚ), (16711/24064 : ℚ)]
        pairUpper := ![(145/204 : ℚ), (59/67 : ℚ), (1281/1504 : ℚ)]
        anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1125973865357/2500000000000 : ℚ),(4503895461429/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1512965201783/2500000000000 : ℚ),(6051860807133/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1786449232461/10000000000000 : ℚ),(893224616231/5000000000000 : ℚ)⟩, ⟨(3006737067547/5000000000000 : ℚ),(1202694827019/2000000000000 : ℚ)⟩, ⟨(934014209753/2500000000000 : ℚ),(3736056839013/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1989125378017/5000000000000 : ℚ),(795650151207/2000000000000 : ℚ)⟩, ⟨(709411891653/1000000000000 : ℚ),(7094118916531/10000000000000 : ℚ)⟩, ⟨(1620889843931/2500000000000 : ℚ),(259342375029/400000000000 : ℚ)⟩] }
      { offset := ![(-15875506913599/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-62129993175457/80000000000000 : ℚ)]
        slope := ![(55055945158423/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (131188745784459/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-807866814786153/1761250000000000 : ℚ), (-13193007964623669/11630000000000000 : ℚ), (-32290093294883303/37850000000000000 : ℚ)]
        pairSlope := ![(65802212726577/55039062500000 : ℚ), (3036459904350821/1453750000000000 : ℚ), (129869680689111/73925781250000 : ℚ)]
        pairLower := ![(18329/34688 : ℚ), (275/332 : ℚ), (16711/24064 : ℚ)]
        pairUpper := ![(145/204 : ℚ), (59/67 : ℚ), (1281/1504 : ℚ)]
        anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1109464163847/2500000000000 : ℚ),(4437856655389/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93173825131/156250000000 : ℚ),(1192624961677/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1730368714757/10000000000000 : ℚ),(865184357379/5000000000000 : ℚ)⟩, ⟨(2978551970543/5000000000000 : ℚ),(5957103941087/10000000000000 : ℚ)⟩, ⟨(3668556446983/10000000000000 : ℚ),(458569555873/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(3910921021303/10000000000000 : ℚ),(488865127663/1250000000000 : ℚ)⟩, ⟨(881144911551/1250000000000 : ℚ),(7049159292409/10000000000000 : ℚ)⟩, ⟨(200991910703/312500000000 : ℚ),(6431741142497/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,1/8,0] : Fin 4 → ℝ) i) ((![0,3/4,1/2,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p) := by
  have hLQ : boxLower = (![0,1/2,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![0,3/4,1/2,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1/2,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![0,3/4,1/2,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace0Part005
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-1,0] : Fin 4 → ℝ) i) ((![3/4,0,-1/4,1] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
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
      (∀ i, u i ∈ Set.Icc ((![0,1/2,1/8,0] : Fin 4 → ℝ) i) ((![0,3/4,1/2,1/2] : Fin 4 → ℝ) i)) →
      let e : ℝ := 6/53
      let c : ℝ := 1/50
      let w : Fin 3 → ℝ := ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]
      let z : Fin 3 → ℝ := ![u 2,u 2+(1-u 2)*u 3,1]
      let f : Fin 3 → ℝ := fun i ↦ w i*z i
      let m : Fin 4 → ℝ := ![w 0,w 1,w 2,1]
      let g : Fin 4 → ℝ := ![f 0,f 1,f 2,∑ i, f i]
      let n : Fin 3 → ℝ := ![w 0+w 1,w 0+w 2,w 1+w 2]
      let h : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 1+f 2]
      let coeff : Fin 4 → ℝ := ![1-c,1-c,1-c,1+c]
      0≤(∑ i, coeff i*(m i*|g i/m i|^p))-(∑ j, n j*|h j/n j|^p)) := by
  exact ⟨HlawkaHalfMinSixRelativeFace1Part003.checkedPacket, HlawkaHalfMinSixRelativeFace0Part005.checkedPacket⟩

#print axioms solution
