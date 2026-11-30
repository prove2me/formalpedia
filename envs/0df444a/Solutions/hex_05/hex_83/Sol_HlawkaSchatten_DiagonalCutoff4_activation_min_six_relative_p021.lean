-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p021
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T02:05:13.155643+00:00
-- url     : https://prove2.me/submissions/7b3397df-18aa-43a7-a66b-8683538ff75e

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
namespace HlawkaHalfMinSixRelativeFace1Part012
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 2 (-1/4 : ℚ)) 2 (1/8 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (5/16 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (7/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (7/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/2 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 0 (13/16 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-1214246257919/8000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (23593703379651/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-765115914317/39531250000000 : ℚ), (-48003347819337/316000000000000 : ℚ), (-103454354069152159/111670000000000000 : ℚ)]
          pairSlope := ![(3636775539249/19765625000000 : ℚ), (1477398710499/2468750000000 : ℚ), (5192816051814237/2791750000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (2159/6016 : ℚ), (71/99 : ℚ)]
          pairUpper := ![(457/1632 : ℚ), (2791/6016 : ℚ), (589/664 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(892828130821/10000000000000 : ℚ),(446414065411/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1092301082391/5000000000000 : ℚ),(2184602164783/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(314283082567/5000000000000 : ℚ),(125713233027/2000000000000 : ℚ)⟩, ⟨(2037757594891/5000000000000 : ℚ),(4075515189783/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(321683898427/10000000000000 : ℚ),(80420974607/2500000000000 : ℚ)⟩, ⟨(628623233737/5000000000000 : ℚ),(50289858699/400000000000 : ℚ)⟩, ⟨(7235315635087/10000000000000 : ℚ),(452207227193/625000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-11952690560227/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (45958391012193/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-46565793765211/2530000000000000 : ℚ), (-472716414627903/3160000000000000 : ℚ), (-105333838598818467/111670000000000000 : ℚ)]
          pairSlope := ![(13719053842281/79062500000000 : ℚ), (14398724228127/24687500000000 : ℚ), (26160903520264953/13958750000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (2159/6016 : ℚ), (71/99 : ℚ)]
          pairUpper := ![(457/1632 : ℚ), (2791/6016 : ℚ), (589/664 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(853763611443/10000000000000 : ℚ),(213440902861/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2089017773281/10000000000000 : ℚ),(1044508886641/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(23886814223/400000000000 : ℚ),(74646294447/1250000000000 : ℚ)⟩, ⟨(2004165944493/5000000000000 : ℚ),(4008331888987/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(301848571951/10000000000000 : ℚ),(18865535747/625000000000 : ℚ)⟩, ⟨(1209882024857/10000000000000 : ℚ),(604941012429/5000000000000 : ℚ)⟩, ⟨(1438417102399/2000000000000 : ℚ),(1798021377999/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-45720481874549/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (152670305419101/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-138609749465737/2410000000000000 : ℚ), (-2773313662761209/12115000000000000 : ℚ), (-7183553183588853/7190000000000000 : ℚ)]
          pairSlope := ![(5097405014787/15062500000000 : ℚ), (36500210378117/47324218750000 : ℚ), (218658609980217/112343750000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (10289/24064 : ℚ), (74/99 : ℚ)]
          pairUpper := ![(299/816 : ℚ), (1589/3008 : ℚ), (299/332 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(336180013783/2500000000000 : ℚ),(1344720055133/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2827227878131/10000000000000 : ℚ),(706806969533/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(504294747503/5000000000000 : ℚ),(1008589495007/10000000000000 : ℚ)⟩, ⟨(1139332868641/2500000000000 : ℚ),(911466294913/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(166222109093/2500000000000 : ℚ),(664888436373/10000000000000 : ℚ)⟩, ⟨(1785189715817/10000000000000 : ℚ),(892594857909/5000000000000 : ℚ)⟩, ⟨(1884427316669/2500000000000 : ℚ),(7537709266677/10000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-18139423110141/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (59930382393277/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-13421498899927/241000000000000 : ℚ), (-1375763213437/6057500000000 : ℚ), (-25633502487087531/25165000000000000 : ℚ)]
          pairSlope := ![(4888630384179/15062500000000 : ℚ), (17918427452677/23662109375000 : ℚ), (617685369635169/314562500000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (10289/24064 : ℚ), (74/99 : ℚ)]
          pairUpper := ![(299/816 : ℚ), (1589/3008 : ℚ), (299/332 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(647836539647/5000000000000 : ℚ),(259134615859/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2724108290603/10000000000000 : ℚ),(681027072651/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(38665595137/400000000000 : ℚ),(483319939213/5000000000000 : ℚ)⟩, ⟨(898298014533/2000000000000 : ℚ),(2245745036333/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(632335888839/10000000000000 : ℚ),(15808397221/250000000000 : ℚ)⟩, ⟨(1729126153007/10000000000000 : ℚ),(108070384563/625000000000 : ℚ)⟩, ⟨(1499671138189/2000000000000 : ℚ),(3749177845473/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-959169851929/8000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (101691571692969/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3318748736539/174500000000000 : ℚ), (-3049950301397319/26330000000000000 : ℚ), (-2129709801847589/2520500000000000 : ℚ)]
          pairSlope := ![(19773709640187/109062500000000 : ℚ), (104251772869/205703125000 : ℚ), (4441178510348283/2520500000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (957/3008 : ℚ), (89/131 : ℚ)]
          pairUpper := ![(5729/20704 : ℚ), (10289/24064 : ℚ), (173/198 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352635974973/5000000000000 : ℚ),(705271949947/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1883177253573/10000000000000 : ℚ),(941588626787/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(14189337133/312500000000 : ℚ),(454058788257/10000000000000 : ℚ)⟩, ⟨(3521441837359/10000000000000 : ℚ),(44018022967/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(15575296581/500000000000 : ℚ),(311505931621/10000000000000 : ℚ)⟩, ⟨(504294747503/5000000000000 : ℚ),(1008589495007/10000000000000 : ℚ)⟩, ⟨(6945899012429/10000000000000 : ℚ),(694589901243/1000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-9400650739001/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (1577782528201/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-37855602109433/2094000000000000 : ℚ), (-2988783308404951/26330000000000000 : ℚ), (-21649307333166881/25205000000000000 : ℚ)]
          pairSlope := ![(27958670003819/163593750000000 : ℚ), (25278984069407/51425781250000 : ℚ), (44680121371586547/25205000000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (957/3008 : ℚ), (89/131 : ℚ)]
          pairUpper := ![(5729/20704 : ℚ), (10289/24064 : ℚ), (173/198 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41967190799/625000000000 : ℚ),(134295010557/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1792934691137/10000000000000 : ℚ),(896467345569/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(53598644193/1250000000000 : ℚ),(85757830709/2000000000000 : ℚ)⟩, ⟨(3454032782863/10000000000000 : ℚ),(215877048929/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(146062104341/5000000000000 : ℚ),(292124208683/10000000000000 : ℚ)⟩, ⟨(38665595137/400000000000 : ℚ),(483319939213/5000000000000 : ℚ)⟩, ⟨(3449590274213/5000000000000 : ℚ),(6899180548427/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-38273516682923/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (136502102348019/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-852064289894863/14985000000000000 : ℚ), (-472186523482321/2528000000000000 : ℚ), (-3813001868103557/4130000000000000 : ℚ)]
          pairSlope := ![(157075835093833/468281250000000 : ℚ), (33587993343609/49375000000000 : ℚ), (1917550891340901/1032500000000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (4707/12032 : ℚ), (187/262 : ℚ)]
          pairUpper := ![(3763/10352 : ℚ), (5971/12032 : ℚ), (8/9 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1125691667143/10000000000000 : ℚ),(140711458393/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(631954177537/2500000000000 : ℚ),(2527816710149/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(79340916459/1000000000000 : ℚ),(793409164591/10000000000000 : ℚ)⟩, ⟨(502885211171/1250000000000 : ℚ),(4023081689369/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(130138822873/2000000000000 : ℚ),(325347057183/5000000000000 : ℚ)⟩, ⟨(1508047320837/10000000000000 : ℚ),(754023660419/5000000000000 : ℚ)⟩, ⟨(3637962296203/5000000000000 : ℚ),(7275924592407/10000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-15134956619017/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (53407463799657/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1649673243595453/29970000000000000 : ℚ), (-1166868005343141/6320000000000000 : ℚ), (-48526148724539/51625000000000 : ℚ)]
          pairSlope := ![(75299616749281/234140625000000 : ℚ), (3285738063453/4937500000000 : ℚ), (966009953612169/516250000000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (4707/12032 : ℚ), (187/262 : ℚ)]
          pairUpper := ![(3763/10352 : ℚ), (5971/12032 : ℚ), (8/9 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(135133541241/1250000000000 : ℚ),(1081068329929/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2427611990893/10000000000000 : ℚ),(1213805995447/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(47314858841/625000000000 : ℚ),(757037741457/10000000000000 : ℚ)⟩, ⟨(3955814033763/10000000000000 : ℚ),(988953508441/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(309294630543/5000000000000 : ℚ),(618589261087/10000000000000 : ℚ)⟩, ⟨(728065473223/5000000000000 : ℚ),(1456130946447/10000000000000 : ℚ)⟩, ⟨(7233201493007/10000000000000 : ℚ),(452075093313/625000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 0 (13/16 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-36349656294739/40000000000000 : ℚ), (-17/10 : ℚ), (-40697570478707/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (364023216906921/200000000000000 : ℚ), (27/10 : ℚ), (141883415748567/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-69432644019433201/1598470000000000000 : ℚ), (-48003347819337/316000000000000 : ℚ), (-194079403111729/140000000000000 : ℚ)]
          pairSlope := ![(14390504299848777/49952187500000000 : ℚ), (1477398710499/2468750000000 : ℚ), (334079403111729/140000000000000 : ℚ)]
          pairLower := ![(983/5176 : ℚ), (2159/6016 : ℚ), (85/99 : ℚ)]
          pairUpper := ![(557/1632 : ℚ), (2791/6016 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(5345537690401/10000000000000 : ℚ),(2672768845201/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1196987367019/10000000000000 : ℚ),(59849368351/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(6741170683461/10000000000000 : ℚ),(3370585341731/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(262747066201/1000000000000 : ℚ),(2627470662011/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(28187073253/2500000000000 : ℚ),(112748293013/10000000000000 : ℚ)⟩, ⟨(314283082567/5000000000000 : ℚ),(125713233027/2000000000000 : ℚ)⟩, ⟨(1656365143657/2500000000000 : ℚ),(6625460574629/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(548863827753/10000000000000 : ℚ),(274431913877/5000000000000 : ℚ)⟩, ⟨(628623233737/5000000000000 : ℚ),(50289858699/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-14794906708489/16000000000000 : ℚ), (-7/4 : ℚ), (-16111841733019/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (5863822278831/3200000000000 : ℚ), (11/4 : ℚ), (55576109410679/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-33455684539859437/799235000000000000 : ℚ), (-472716414627903/3160000000000000 : ℚ), (-19906075603741/14000000000000 : ℚ)]
          pairSlope := ![(13739271806113329/49952187500000000 : ℚ), (14398724228127/24687500000000 : ℚ), (33906075603741/14000000000000 : ℚ)]
          pairLower := ![(983/5176 : ℚ), (2159/6016 : ℚ), (85/99 : ℚ)]
          pairUpper := ![(557/1632 : ℚ), (2791/6016 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(528389525303/1000000000000 : ℚ),(5283895253031/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1150845838071/10000000000000 : ℚ),(143855729759/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(3331717203881/5000000000000 : ℚ),(6663434407763/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1263093395697/5000000000000 : ℚ),(505237358279/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(103761905349/10000000000000 : ℚ),(2075238107/200000000000 : ℚ)⟩, ⟨(23886814223/400000000000 : ℚ),(74646294447/1250000000000 : ℚ)⟩, ⟨(6575143878409/10000000000000 : ℚ),(657514387841/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(260070663953/5000000000000 : ℚ),(520141327907/10000000000000 : ℚ)⟩, ⟨(1209882024857/10000000000000 : ℚ),(604941012429/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-196619226475221/200000000000000 : ℚ), (-17/10 : ℚ), (-57326814934793/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (76500540016677/40000000000000 : ℚ), (27/10 : ℚ), (176040991328733/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-143176612954021361/1516630000000000000 : ℚ), (-2773313662761209/12115000000000000 : ℚ), (-17735599776943/12500000000000 : ℚ)]
          pairSlope := ![(5376247489909353/11848671875000000 : ℚ), (36500210378117/47324218750000 : ℚ), (30235599776943/12500000000000 : ℚ)]
          pairLower := ![(5729/20704 : ℚ), (10289/24064 : ℚ), (173/198 : ℚ)]
          pairUpper := ![(343/816 : ℚ), (1589/3008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(289145921287/500000000000 : ℚ),(5782918425741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(843041396099/5000000000000 : ℚ),(1686082792199/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(7083383334877/10000000000000 : ℚ),(3541691667439/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3260018357939/10000000000000 : ℚ),(163000917897/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(15575296581/500000000000 : ℚ),(311505931621/10000000000000 : ℚ)⟩, ⟨(504294747503/5000000000000 : ℚ),(1008589495007/10000000000000 : ℚ)⟩, ⟨(6945899012429/10000000000000 : ℚ),(694589901243/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(120403942727/1250000000000 : ℚ),(963231541817/10000000000000 : ℚ)⟩, ⟨(1785189715817/10000000000000 : ℚ),(892594857909/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-80143889928603/80000000000000 : ℚ), (-7/4 : ℚ), (-22839672608463/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (154261923471557/80000000000000 : ℚ), (11/4 : ℚ), (69394598763061/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-27968740690654787/303326000000000000 : ℚ), (-1375763213437/6057500000000 : ℚ), (-181981125705727/125000000000000 : ℚ)]
          pairSlope := ![(5199155386745163/11848671875000000 : ℚ), (17918427452677/23662109375000 : ℚ), (306981125705727/125000000000000 : ℚ)]
          pairLower := ![(5729/20704 : ℚ), (10289/24064 : ℚ), (173/198 : ℚ)]
          pairUpper := ![(343/816 : ℚ), (1589/3008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(5724563566327/10000000000000 : ℚ),(715570445791/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1631405186317/10000000000000 : ℚ),(815702593159/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(7011905612343/10000000000000 : ℚ),(876488201543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(126171997751/400000000000 : ℚ),(98571873243/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(146062104341/5000000000000 : ℚ),(292124208683/10000000000000 : ℚ)⟩, ⟨(38665595137/400000000000 : ℚ),(483319939213/5000000000000 : ℚ)⟩, ⟨(3449590274213/5000000000000 : ℚ),(6899180548427/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(461191078899/5000000000000 : ℚ),(922382157799/10000000000000 : ℚ)⟩, ⟨(1729126153007/10000000000000 : ℚ),(108070384563/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-36349656294739/40000000000000 : ℚ), (-17/10 : ℚ), (-32969866927497/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (364023216906921/200000000000000 : ℚ), (27/10 : ℚ), (124265677978413/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-431748386466606823/10454970000000000000 : ℚ), (-3049950301397319/26330000000000000 : ℚ), (-282666974961691/210000000000000 : ℚ)]
          pairSlope := ![(91133139865886239/326717812500000000 : ℚ), (104251772869/205703125000 : ℚ), (492666974961691/210000000000000 : ℚ)]
          pairLower := ![(509/2728 : ℚ), (957/3008 : ℚ), (110/131 : ℚ)]
          pairUpper := ![(6929/20704 : ℚ), (10289/24064 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(5345537690401/10000000000000 : ℚ),(2672768845201/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(484850984227/5000000000000 : ℚ),(193940393691/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(6741170683461/10000000000000 : ℚ),(3370585341731/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2301216258859/10000000000000 : ℚ),(115060812943/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26871891223/2500000000000 : ℚ),(107487564893/10000000000000 : ℚ)⟩, ⟨(14189337133/312500000000 : ℚ),(454058788257/10000000000000 : ℚ)⟩, ⟨(3119591698619/5000000000000 : ℚ),(6239183397239/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(520551876449/10000000000000 : ℚ),(10411037529/200000000000 : ℚ)⟩, ⟨(504294747503/5000000000000 : ℚ),(1008589495007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-14794906708489/16000000000000 : ℚ), (-7/4 : ℚ), (-2600341281991/16000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (5863822278831/3200000000000 : ℚ), (11/4 : ℚ), (48485754345831/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-69279348312305863/1742495000000000000 : ℚ), (-2988783308404951/26330000000000000 : ℚ), (-6899427979659/5000000000000 : ℚ)]
          pairSlope := ![(28975267713878431/108905937500000000 : ℚ), (25278984069407/51425781250000 : ℚ), (11899427979659/5000000000000 : ℚ)]
          pairLower := ![(509/2728 : ℚ), (957/3008 : ℚ), (110/131 : ℚ)]
          pairUpper := ![(6929/20704 : ℚ), (10289/24064 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(528389525303/1000000000000 : ℚ),(5283895253031/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185738662999/2000000000000 : ℚ),(232173328749/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(3331717203881/5000000000000 : ℚ),(6663434407763/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220389792481/1000000000000 : ℚ),(2203897924811/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(98832981049/10000000000000 : ℚ),(1976659621/200000000000 : ℚ)⟩, ⟨(53598644193/1250000000000 : ℚ),(85757830709/2000000000000 : ℚ)⟩, ⟨(6184916220261/10000000000000 : ℚ),(3092458110131/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(61603423001/1250000000000 : ℚ),(492827384009/10000000000000 : ℚ)⟩, ⟨(38665595137/400000000000 : ℚ),(483319939213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-196619226475221/200000000000000 : ℚ), (-17/10 : ℚ), (-48701516850341/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (76500540016677/40000000000000 : ℚ), (27/10 : ℚ), (31772864757843/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-907200889534259567/9938730000000000000 : ℚ), (-472186523482321/2528000000000000 : ℚ), (-17282623785663/12500000000000 : ℚ)]
          pairSlope := ![(17236861038018853/38823164062500000 : ℚ), (33587993343609/49375000000000 : ℚ), (29782623785663/12500000000000 : ℚ)]
          pairLower := ![(2987/10912 : ℚ), (4707/12032 : ℚ), (449/524 : ℚ)]
          pairUpper := ![(4291/10352 : ℚ), (5971/12032 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(289145921287/500000000000 : ℚ),(5782918425741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71619877721/500000000000 : ℚ),(1432397554421/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(7083383334877/10000000000000 : ℚ),(3541691667439/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1470965961011/5000000000000 : ℚ),(2941931922023/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(37818417267/1250000000000 : ℚ),(302547338137/10000000000000 : ℚ)⟩, ⟨(79340916459/1000000000000 : ℚ),(793409164591/10000000000000 : ℚ)⟩, ⟨(1647443975601/2500000000000 : ℚ),(1317955180481/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(57972562253/625000000000 : ℚ),(927560996049/10000000000000 : ℚ)⟩, ⟨(1508047320837/10000000000000 : ℚ),(754023660419/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-80143889928603/80000000000000 : ℚ), (-7/4 : ℚ), (-19344751452597/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (154261923471557/80000000000000 : ℚ), (11/4 : ℚ), (62434817575581/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-295172477375887633/3312910000000000000 : ℚ), (-1166868005343141/6320000000000000 : ℚ), (-53176203434371/37500000000000 : ℚ)]
          pairSlope := ![(22211040076289339/51764218750000000 : ℚ), (3285738063453/4937500000000 : ℚ), (90676203434371/37500000000000 : ℚ)]
          pairLower := ![(2987/10912 : ℚ), (4707/12032 : ℚ), (449/524 : ℚ)]
          pairUpper := ![(4291/10352 : ℚ), (5971/12032 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(5724563566327/10000000000000 : ℚ),(715570445791/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(690883980449/5000000000000 : ℚ),(1381767960899/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(7011905612343/10000000000000 : ℚ),(876488201543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(567589250687/2000000000000 : ℚ),(709486563359/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(141784868221/5000000000000 : ℚ),(283569736443/10000000000000 : ℚ)⟩, ⟨(47314858841/625000000000 : ℚ),(757037741457/10000000000000 : ℚ)⟩, ⟨(3269538102397/5000000000000 : ℚ),(1307815240959/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(55475242349/625000000000 : ℚ),(177520775517/2000000000000 : ℚ)⟩, ⟨(728065473223/5000000000000 : ℚ),(1456130946447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 0 (15/16 : ℚ)
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-18518957998153/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (3456913837329/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-25317380944907/1352500000000000 : ℚ), (-1171859940282299/13690000000000000 : ℚ), (-16757822885787769/22492500000000000 : ℚ)]
          pairSlope := ![(6049356752307/33812500000000 : ℚ), (11273395269869/26738281250000 : ℚ), (36854911356700759/22492500000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (1669/6016 : ℚ), (143/227 : ℚ)]
          pairUpper := ![(2987/10912 : ℚ), (4707/12032 : ℚ), (449/524 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(272337617619/5000000000000 : ℚ),(544675235239/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1600423072837/10000000000000 : ℚ),(800211536419/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(39211277117/1250000000000 : ℚ),(313690216937/10000000000000 : ℚ)⟩, ⟨(2871689542983/10000000000000 : ℚ),(358961192873/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(37818417267/1250000000000 : ℚ),(302547338137/10000000000000 : ℚ)⟩, ⟨(79340916459/1000000000000 : ℚ),(793409164591/10000000000000 : ℚ)⟩, ⟨(1647443975601/2500000000000 : ℚ),(1317955180481/2000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-7225381896611/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (33362042091939/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2309388716449/129840000000000 : ℚ), (-1142142417933747/13690000000000000 : ℚ), (-10199001267842807/13495500000000000 : ℚ)]
          pairSlope := ![(42748138547851/253593750000000 : ℚ), (1087643648199/2673828125000 : ℚ), (22201508368491143/13495500000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (1669/6016 : ℚ), (143/227 : ℚ)]
          pairUpper := ![(2987/10912 : ℚ), (4707/12032 : ℚ), (449/524 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(516098706899/10000000000000 : ℚ),(5160987069/100000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(379114114681/2500000000000 : ℚ),(60658258349/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(73552664279/2500000000000 : ℚ),(294210657117/10000000000000 : ℚ)⟩, ⟨(2806099043599/10000000000000 : ℚ),(7015247609/25000000000 : ℚ)⟩]
          upperPowers := ![⟨(141784868221/5000000000000 : ℚ),(283569736443/10000000000000 : ℚ)⟩, ⟨(47314858841/625000000000 : ℚ),(757037741457/10000000000000 : ℚ)⟩, ⟨(3269538102397/5000000000000 : ℚ),(1307815240959/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-31640333787339/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (121086533863827/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-79350996730039/1410000000000000 : ℚ), (-1972502832006251/13165000000000000 : ℚ), (-12606785484279317/15198750000000000 : ℚ)]
          pairSlope := ![(14662305444721/44062500000000 : ℚ), (30549765712191/51425781250000 : ℚ), (53026393937838763/30397500000000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (8539/24064 : ℚ), (152/227 : ℚ)]
          pairUpper := ![(179/496 : ℚ), (2793/6016 : ℚ), (229/262 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(930598052567/10000000000000 : ℚ),(116324756571/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22423432197/100000000000 : ℚ),(2242343219701/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(152421360651/2500000000000 : ℚ),(121937088521/2000000000000 : ℚ)⟩, ⟨(3386163102023/10000000000000 : ℚ),(423270387753/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(319060220839/5000000000000 : ℚ),(638120441679/10000000000000 : ℚ)⟩, ⟨(1259680457757/10000000000000 : ℚ),(629840228879/5000000000000 : ℚ)⟩, ⟨(6952521103021/10000000000000 : ℚ),(3476260551511/5000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-2493579238113/16000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (47209322850657/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-76797538477099/1410000000000000 : ℚ), (-3884020333324491/26330000000000000 : ℚ), (-102491560597272011/121590000000000000 : ℚ)]
          pairSlope := ![(7027055207471/22031250000000 : ℚ), (29768018301299/51425781250000 : ℚ), (106664979544087339/60795000000000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (8539/24064 : ℚ), (152/227 : ℚ)]
          pairUpper := ![(179/496 : ℚ), (2793/6016 : ℚ), (229/262 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89056401361/1000000000000 : ℚ),(890564013611/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2145878311393/10000000000000 : ℚ),(1072939155697/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(578905646083/10000000000000 : ℚ),(144726411521/2500000000000 : ℚ)⟩, ⟨(1659467547981/5000000000000 : ℚ),(3318935095963/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(151604200169/2500000000000 : ℚ),(606416800677/10000000000000 : ℚ)⟩, ⟨(94708417/781250000 : ℚ),(1212267737601/10000000000000 : ℚ)⟩, ⟨(6905879964109/10000000000000 : ℚ),(690587996411/1000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (7/32 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-4949310366829/40000000000000 : ℚ), (-17/10 : ℚ), (-13915871380609/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (20745684205857/40000000000000 : ℚ), (27/10 : ℚ), (72191765067957/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-25760968865259/1396250000000000 : ℚ), (-863969682010893/14215000000000000 : ℚ), (-6134120090588761/9890000000000000 : ℚ)]
          pairSlope := ![(30849825562277/174531250000000 : ℚ), (19051402814773/55527343750000 : ℚ), (913994843461491/618125000000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (89/376 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(2073/7648 : ℚ), (8539/24064 : ℚ), (379/454 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(363919879913/5000000000000 : ℚ),(727839759827/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(204645167361/5000000000000 : ℚ),(409290334723/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1920896685727/10000000000000 : ℚ),(60028021429/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(267376907659/2000000000000 : ℚ),(167110567287/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(40867289309/2000000000000 : ℚ),(102168223273/5000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(294604137317/10000000000000 : ℚ),(147302068659/5000000000000 : ℚ)⟩, ⟨(152421360651/2500000000000 : ℚ),(121937088521/2000000000000 : ℚ)⟩, ⟨(3070754299077/5000000000000 : ℚ),(1228301719631/2000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-9707120041833/80000000000000 : ℚ), (-7/4 : ℚ), (-5400778972943/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (40258100202903/80000000000000 : ℚ), (11/4 : ℚ), (27721291570291/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-195752364097091/11170000000000000 : ℚ), (-836953345007483/14215000000000000 : ℚ), (-3101607780958951/4945000000000000 : ℚ)]
          pairSlope := ![(58110759928987/349062500000000 : ℚ), (9136173191597/27763671875000 : ℚ), (11438511294973/7726562500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (89/376 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(2073/7648 : ℚ), (8539/24064 : ℚ), (379/454 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(86670714659/1250000000000 : ℚ),(693365717273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(385769926637/10000000000000 : ℚ),(192884963319/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(914956822793/5000000000000 : ℚ),(1829913645587/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63002935387/500000000000 : ℚ),(1260058707741/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(190132318781/10000000000000 : ℚ),(95066159391/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(275988771153/10000000000000 : ℚ),(137994385577/5000000000000 : ℚ)⟩, ⟨(578905646083/10000000000000 : ℚ),(144726411521/2500000000000 : ℚ)⟩, ⟨(6086312286041/10000000000000 : ℚ),(3043156143021/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-39184578512431/200000000000000 : ℚ), (-17/10 : ℚ), (-25781743284419/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (138539031548661/200000000000000 : ℚ), (27/10 : ℚ), (106439703188373/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-148998264127353/2672500000000000 : ℚ), (-322473120817749/2738000000000000 : ℚ), (-1583195512208721/2226875000000000 : ℚ)]
          pairSlope := ![(27590384272103/83515625000000 : ℚ), (13710749924547/26738281250000 : ℚ), (88936610853253/55671875000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (479/1504 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(1371/3824 : ℚ), (5201/12032 : ℚ), (194/227 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(230497520661/2000000000000 : ℚ),(576243801653/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(758286567187/10000000000000 : ℚ),(189571641797/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(2565537621271/10000000000000 : ℚ),(320692202659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1971105614599/10000000000000 : ℚ),(9855528073/50000000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(9106819399/200000000000 : ℚ),(455340969951/10000000000000 : ℚ)⟩, ⟨(2625357855017/10000000000000 : ℚ),(1312678927509/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(125381320039/2000000000000 : ℚ),(156726650049/2500000000000 : ℚ)⟩, ⟨(129847142119/1250000000000 : ℚ),(1038777136953/10000000000000 : ℚ)⟩, ⟨(6543270227407/10000000000000 : ℚ),(408954389213/625000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-15501980706713/80000000000000 : ℚ), (-7/4 : ℚ), (-10120863596757/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (54228046795087/80000000000000 : ℚ), (11/4 : ℚ), (1653669591849/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-144173329136323/2672500000000000 : ℚ), (-1580569116353981/13690000000000000 : ℚ), (-25675284165116783/35630000000000000 : ℚ)]
          pairSlope := ![(105758963764821/334062500000000 : ℚ), (26606388800921/53476562500000 : ℚ), (446161715858251/278359375000000 : ℚ)]
          pairLower := ![(7/32 : ℚ), (479/1504 : ℚ), (39/64 : ℚ)]
          pairUpper := ![(1371/3824 : ℚ), (5201/12032 : ℚ), (194/227 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(17301317753/156250000000 : ℚ),(1107284336193/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(361459414169/5000000000000 : ℚ),(722918828339/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(1232455608979/5000000000000 : ℚ),(2464911217959/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1879169990737/10000000000000 : ℚ),(939584995369/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(215011216577/5000000000000 : ℚ),(86004486631/2000000000000 : ℚ)⟩, ⟨(20008879613/78125000000 : ℚ),(512227318093/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(595564524733/10000000000000 : ℚ),(297782262367/5000000000000 : ℚ)⟩, ⟨(996115811897/10000000000000 : ℚ),(498057905949/5000000000000 : ℚ)⟩, ⟨(649207681829/1000000000000 : ℚ),(6492076818291/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (15/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (15/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-24148444610117/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (102142767012867/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5337058663663721/153414500000000000 : ℚ), (-1171859940282299/13690000000000000 : ℚ), (-315326245271731891/269910000000000000 : ℚ)]
          pairSlope := ![(23543603508396279/95884062500000000 : ℚ), (11273395269869/26738281250000 : ℚ), (72191645371474901/33738750000000000 : ℚ)]
          pairLower := ![(351/1912 : ℚ), (1669/6016 : ℚ), (185/227 : ℚ)]
          pairUpper := ![(3287/10912 : ℚ), (4707/12032 : ℚ), (973/1048 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(177562092721/2500000000000 : ℚ),(142049674177/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94576636123/500000000000 : ℚ),(1891532722461/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(20575098011/2000000000000 : ℚ),(12859436257/1250000000000 : ℚ)⟩, ⟨(39211277117/1250000000000 : ℚ),(313690216937/10000000000000 : ℚ)⟩, ⟨(2877821524869/5000000000000 : ℚ),(5755643049739/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(97939401319/2500000000000 : ℚ),(391757605277/10000000000000 : ℚ)⟩, ⟨(79340916459/1000000000000 : ℚ),(793409164591/10000000000000 : ℚ)⟩, ⟨(8183313809111/10000000000000 : ℚ),(1022914226139/1250000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-9468214785551/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (39624733919441/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-51193564711462977/1534145000000000000 : ℚ), (-1142142417933747/13690000000000000 : ℚ), (-64476976286102401/53982000000000000 : ℚ)]
          pairSlope := ![(11182886197544303/47942031250000000 : ℚ), (1087643648199/2673828125000 : ℚ), (14606356494597341/6747750000000000 : ℚ)]
          pairLower := ![(351/1912 : ℚ), (1669/6016 : ℚ), (185/227 : ℚ)]
          pairUpper := ![(3287/10912 : ℚ), (4707/12032 : ℚ), (973/1048 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(676301056109/10000000000000 : ℚ),(67630105611/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(360224853813/2000000000000 : ℚ),(900562134533/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(94515465677/10000000000000 : ℚ),(47257732839/5000000000000 : ℚ)⟩, ⟨(73552664279/2500000000000 : ℚ),(294210657117/10000000000000 : ℚ)⟩, ⟨(1424266155911/2500000000000 : ℚ),(1139412924729/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(368945488071/10000000000000 : ℚ),(46118186009/1250000000000 : ℚ)⟩, ⟨(47314858841/625000000000 : ℚ),(757037741457/10000000000000 : ℚ)⟩, ⟨(8152987631109/10000000000000 : ℚ),(815298763111/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-28437250160393/200000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (22643331915411/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-14379492055355321/302145000000000000 : ℚ), (-1171859940282299/13690000000000000 : ℚ), (-313383583580713/210000000000000 : ℚ)]
          pairSlope := ![(174470190190703/590126953125000 : ℚ), (11273395269869/26738281250000 : ℚ), (523383583580713/210000000000000 : ℚ)]
          pairLower := ![(407/1912 : ℚ), (1669/6016 : ℚ), (206/227 : ℚ)]
          pairUpper := ![(3587/10912 : ℚ), (4707/12032 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(418194855299/5000000000000 : ℚ),(836389710599/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1048302403491/5000000000000 : ℚ),(2096604806983/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(153421988549/10000000000000 : ℚ),(3068439771/200000000000 : ℚ)⟩, ⟨(39211277117/1250000000000 : ℚ),(313690216937/10000000000000 : ℚ)⟩, ⟨(384717272339/500000000000 : ℚ),(7694345446781/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(495944356069/10000000000000 : ℚ),(49594435607/1000000000000 : ℚ)⟩, ⟨(79340916459/1000000000000 : ℚ),(793409164591/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-11183592194569/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (44053849442031/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-23114725576302773/503575000000000000 : ℚ), (-1142142417933747/13690000000000000 : ℚ), (-22988613002117/15000000000000 : ℚ)]
          pairSlope := ![(8886327158523573/31473437500000000 : ℚ), (1087643648199/2673828125000 : ℚ), (37988613002117/15000000000000 : ℚ)]
          pairLower := ![(407/1912 : ℚ), (1669/6016 : ℚ), (206/227 : ℚ)]
          pairUpper := ![(3587/10912 : ℚ), (4707/12032 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99853501737/1250000000000 : ℚ),(798828013897/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(200244770191/1000000000000 : ℚ),(2002447701911/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(142001500509/10000000000000 : ℚ),(14200150051/1000000000000 : ℚ)⟩, ⟨(73552664279/2500000000000 : ℚ),(294210657117/10000000000000 : ℚ)⟩, ⟨(1531417989401/2000000000000 : ℚ),(3828544973503/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(46910958129/1000000000000 : ℚ),(469109581291/10000000000000 : ℚ)⟩, ⟨(47314858841/625000000000 : ℚ),(757037741457/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-38474809327217/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (136953679397697/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21962905022597733/270350000000000000 : ℚ), (-1972502832006251/13165000000000000 : ℚ), (-3300583541869531/2702000000000000 : ℚ)]
          pairSlope := ![(3450399981728209/8448437500000000 : ℚ), (30549765712191/51425781250000 : ℚ), (742694162582889/337750000000000 : ℚ)]
          pairLower := ![(2073/7648 : ℚ), (8539/24064 : ℚ), (379/454 : ℚ)]
          pairUpper := ![(191/496 : ℚ), (2793/6016 : ℚ), (491/524 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(565806019517/5000000000000 : ℚ),(226322407807/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(507235849621/2000000000000 : ℚ),(1268089624053/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(294604137317/10000000000000 : ℚ),(147302068659/5000000000000 : ℚ)⟩, ⟨(152421360651/2500000000000 : ℚ),(121937088521/2000000000000 : ℚ)⟩, ⟨(3070754299077/5000000000000 : ℚ),(1228301719631/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(380154004259/5000000000000 : ℚ),(760308008519/10000000000000 : ℚ)⟩, ⟨(1259680457757/10000000000000 : ℚ),(629840228879/5000000000000 : ℚ)⟩, ⟨(2097324173721/2500000000000 : ℚ),(1677859338977/2000000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-15216034195611/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (53589352076689/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-21385851324956557/270350000000000000 : ℚ), (-3884020333324491/26330000000000000 : ℚ), (-8442961879685367/6755000000000000 : ℚ)]
          pairSlope := ![(3325847878915621/8448437500000000 : ℚ), (29768018301299/51425781250000 : ℚ), (3759654806282097/1688750000000000 : ℚ)]
          pairLower := ![(2073/7648 : ℚ), (8539/24064 : ℚ), (379/454 : ℚ)]
          pairUpper := ![(191/496 : ℚ), (2793/6016 : ℚ), (491/524 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1086859585399/10000000000000 : ℚ),(5434297927/50000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2435879639849/10000000000000 : ℚ),(48717592797/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(275988771153/10000000000000 : ℚ),(137994385577/5000000000000 : ℚ)⟩, ⟨(578905646083/10000000000000 : ℚ),(144726411521/2500000000000 : ℚ)⟩, ⟨(6086312286041/10000000000000 : ℚ),(3043156143021/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(362440861411/5000000000000 : ℚ),(724881722823/10000000000000 : ℚ)⟩, ⟨(94708417/781250000 : ℚ),(1212267737601/10000000000000 : ℚ)⟩, ⟨(8362055855099/10000000000000 : ℚ),(83620558551/100000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-43507485501707/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (147974902103763/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-26496335989552771/265710000000000000 : ℚ), (-1972502832006251/13165000000000000 : ℚ), (-9463197921259/6250000000000 : ℚ)]
          pairSlope := ![(1920744788169521/4151718750000000 : ℚ), (30549765712191/51425781250000 : ℚ), (15713197921259/6250000000000 : ℚ)]
          pairLower := ![(2273/7648 : ℚ), (8539/24064 : ℚ), (833/908 : ℚ)]
          pairUpper := ![(203/496 : ℚ), (2793/6016 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1279631926519/10000000000000 : ℚ),(31990798163/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(685068991221/2500000000000 : ℚ),(548055192977/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(23611263057/625000000000 : ℚ),(377780208913/10000000000000 : ℚ)⟩, ⟨(152421360651/2500000000000 : ℚ),(121937088521/2000000000000 : ℚ)⟩, ⟨(7923365913489/10000000000000 : ℚ),(792336591349/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(17925396529/200000000000 : ℚ),(896269826451/10000000000000 : ℚ)⟩, ⟨(1259680457757/10000000000000 : ℚ),(629840228879/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-17245573487461/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (58033868404787/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5179043633406271/53142000000000000 : ℚ), (-3884020333324491/26330000000000000 : ℚ), (-97210733657797/62500000000000 : ℚ)]
          pairSlope := ![(743230981949689/1660687500000000 : ℚ), (29768018301299/51425781250000 : ℚ), (159710733657797/62500000000000 : ℚ)]
          pairLower := ![(2273/7648 : ℚ), (8539/24064 : ℚ), (833/908 : ℚ)]
          pairUpper := ![(203/496 : ℚ), (2793/6016 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(615913338837/5000000000000 : ℚ),(49273067107/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(659475777327/2500000000000 : ℚ),(2637903109309/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(355542711559/10000000000000 : ℚ),(8888567789/250000000000 : ℚ)⟩, ⟨(578905646083/10000000000000 : ℚ),(144726411521/2500000000000 : ℚ)⟩, ⟨(3944642729133/5000000000000 : ℚ),(7889285458267/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(214278946541/2500000000000 : ℚ),(171423157233/2000000000000 : ℚ)⟩, ⟨(94708417/781250000 : ℚ),(1212267737601/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 2 (7/32 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-124578106883977/200000000000000 : ℚ), (-17/10 : ℚ), (-3732556720053/40000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (286980128239203/200000000000000 : ℚ), (27/10 : ℚ), (17368968811887/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7001795739665117/209115000000000000 : ℚ), (-863969682010893/14215000000000000 : ℚ), (-5373020973327239/4945000000000000 : ℚ)]
          pairSlope := ![(3133759289243719/13069687500000000 : ℚ), (19051402814773/55527343750000 : ℚ), (632978832468009/309062500000000 : ℚ)]
          pairLower := ![(17/94 : ℚ), (89/376 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(2273/7648 : ℚ), (8539/24064 : ℚ), (833/908 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(1832030983587/5000000000000 : ℚ),(146562478687/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(274452700003/5000000000000 : ℚ),(548905400007/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(1328611704811/2500000000000 : ℚ),(1062889363849/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201029731619/1250000000000 : ℚ),(1608237852953/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(98802260969/10000000000000 : ℚ),(9880226097/1000000000000 : ℚ)⟩, ⟨(40867289309/2000000000000 : ℚ),(102168223273/5000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(23611263057/625000000000 : ℚ),(377780208913/10000000000000 : ℚ)⟩, ⟨(152421360651/2500000000000 : ℚ),(121937088521/2000000000000 : ℚ)⟩, ⟨(7923365913489/10000000000000 : ℚ),(792336591349/1000000000000 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-50351925478873/80000000000000 : ℚ), (-7/4 : ℚ), (-7282540359469/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (22952816211809/16000000000000 : ℚ), (11/4 : ℚ), (33529750504349/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-33557441530613/1045575000000000 : ℚ), (-836953345007483/14215000000000000 : ℚ), (-10972405408435801/9890000000000000 : ℚ)]
          pairSlope := ![(74372950128011/326742187500000 : ℚ), (9136173191597/27763671875000 : ℚ), (639541458726327/309062500000000 : ℚ)]
          pairLower := ![(17/94 : ℚ), (89/376 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(2273/7648 : ℚ), (8539/24064 : ℚ), (833/908 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(112392690801/312500000000 : ℚ),(3596566105633/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(260090727123/5000000000000 : ℚ),(520181454247/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(5216549139047/10000000000000 : ℚ),(652068642381/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1524079568379/10000000000000 : ℚ),(76203978419/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(90705356879/10000000000000 : ℚ),(1133816961/125000000000 : ℚ)⟩, ⟨(190132318781/10000000000000 : ℚ),(95066159391/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(355542711559/10000000000000 : ℚ),(8888567789/250000000000 : ℚ)⟩, ⟨(578905646083/10000000000000 : ℚ),(144726411521/2500000000000 : ℚ)⟩, ⟨(3944642729133/5000000000000 : ℚ),(7889285458267/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2927879758319/200000000000000 : ℚ), (-253130381319139/200000000000000 : ℚ), (-17/10 : ℚ), (-4465639559169/40000000000000 : ℚ)]
          slope := ![(27055487819853/200000000000000 : ℚ), (448452440260803/200000000000000 : ℚ), (27/10 : ℚ), (19444996067661/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3735568506663811/82370000000000000 : ℚ), (-863969682010893/14215000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(738651273126811/2574062500000000 : ℚ), (19051402814773/55527343750000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(157/752 : ℚ), (89/376 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(2473/7648 : ℚ), (8539/24064 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(7445011215267/10000000000000 : ℚ),(1861252803817/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164177924969/2500000000000 : ℚ),(656711699877/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(501027552219/10000000000000 : ℚ),(25051377611/500000000000 : ℚ)⟩, ⟨(2076168704911/2500000000000 : ℚ),(1660934963929/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1800462598857/10000000000000 : ℚ),(900231299429/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(72796566541/5000000000000 : ℚ),(145593133083/10000000000000 : ℚ)⟩, ⟨(40867289309/2000000000000 : ℚ),(102168223273/5000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(474379420417/10000000000000 : ℚ),(237189710209/5000000000000 : ℚ)⟩, ⟨(152421360651/2500000000000 : ℚ),(121937088521/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1103984539389/80000000000000 : ℚ), (-103662225464739/80000000000000 : ℚ), (-7/4 : ℚ), (-8741829299669/80000000000000 : ℚ)]
          slope := ![(10093572931409/80000000000000 : ℚ), (181707330786597/80000000000000 : ℚ), (11/4 : ℚ), (1506490192867/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17998719396787903/411850000000000000 : ℚ), (-836953345007483/14215000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(3523988250679699/12870312500000000 : ℚ), (9136173191597/27763671875000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(157/752 : ℚ), (89/376 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(2473/7648 : ℚ), (8539/24064 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(7404444676051/10000000000000 : ℚ),(1851111169013/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(312208189273/5000000000000 : ℚ),(624416378547/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(458798769609/10000000000000 : ℚ),(45879876961/1000000000000 : ℚ)⟩, ⟨(8259424126663/10000000000000 : ℚ),(1032428015833/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106995042107/625000000000 : ℚ),(1711920673713/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(13462477253/1000000000000 : ℚ),(134624772531/10000000000000 : ℚ)⟩, ⟨(190132318781/10000000000000 : ℚ),(95066159391/5000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(448342234533/10000000000000 : ℚ),(224171117267/5000000000000 : ℚ)⟩, ⟨(578905646083/10000000000000 : ℚ),(144726411521/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-142481860809857/200000000000000 : ℚ), (-17/10 : ℚ), (-31818915425317/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (312298912927683/200000000000000 : ℚ), (27/10 : ℚ), (121516390616409/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1787294959910151/22550000000000000 : ℚ), (-322473120817749/2738000000000000 : ℚ), (-145930653070363/127250000000000 : ℚ)]
          pairSlope := ![(283354311481253/704687500000000 : ℚ), (13710749924547/26738281250000 : ℚ), (84155731639683/39765625000000 : ℚ)]
          pairLower := ![(101/376 : ℚ), (479/1504 : ℚ), (103/128 : ℚ)]
          pairUpper := ![(1459/3824 : ℚ), (5201/12032 : ℚ), (421/454 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(2095321482497/5000000000000 : ℚ),(838128592999/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(233962613421/2500000000000 : ℚ),(187170090737/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(1445828300591/2500000000000 : ℚ),(1156662640473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2250303529933/10000000000000 : ℚ),(1125151764967/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(143757506829/5000000000000 : ℚ),(287515013659/10000000000000 : ℚ)⟩, ⟨(9106819399/200000000000 : ℚ),(455340969951/10000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(185392009149/2500000000000 : ℚ),(741568036597/10000000000000 : ℚ)⟩, ⟨(129847142119/1250000000000 : ℚ),(1038777136953/10000000000000 : ℚ)⟩, ⟨(8156631759783/10000000000000 : ℚ),(1019578969973/1250000000000 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-57731639950667/80000000000000 : ℚ), (-7/4 : ℚ), (-12539573303961/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (125200075549483/80000000000000 : ℚ), (11/4 : ℚ), (47381853974147/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-15655852282059101/202950000000000000 : ℚ), (-1580569116353981/13690000000000000 : ℚ), (-5965951477275889/5090000000000000 : ℚ)]
          pairSlope := ![(4914012065929831/12684375000000000 : ℚ), (26606388800921/53476562500000 : ℚ), (85108497289999/39765625000000 : ℚ)]
          pairLower := ![(101/376 : ℚ), (479/1504 : ℚ), (103/128 : ℚ)]
          pairUpper := ![(1459/3824 : ℚ), (5201/12032 : ℚ), (421/454 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(4123688567903/10000000000000 : ℚ),(128865267747/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13995059491/156250000000 : ℚ),(35827352297/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(355682032811/625000000000 : ℚ),(5690912524977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(538430158797/2500000000000 : ℚ),(2153720635189/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5384522549/200000000000 : ℚ),(269226127451/10000000000000 : ℚ)⟩, ⟨(215011216577/5000000000000 : ℚ),(86004486631/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(706688253857/10000000000000 : ℚ),(353344126929/5000000000000 : ℚ)⟩, ⟨(996115811897/10000000000000 : ℚ),(498057905949/5000000000000 : ℚ)⟩, ⟨(812591299897/1000000000000 : ℚ),(8125912998971/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-9484295462421/200000000000000 : ℚ), (-262163964072433/200000000000000 : ℚ), (-17/10 : ℚ), (-36296980923157/200000000000000 : ℚ)]
          slope := ![(11341773397233/40000000000000 : ℚ), (458463584988801/200000000000000 : ℚ), (27/10 : ℚ), (132020178030099/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1203808605716427/12468593750000000 : ℚ), (-322473120817749/2738000000000000 : ℚ), (-1446312718217/976562500000 : ℚ)]
          pairSlope := ![(5652808753106057/12468593750000000 : ℚ), (13710749924547/26738281250000 : ℚ), (2422875218217/976562500000 : ℚ)]
          pairLower := ![(883/3008 : ℚ), (479/1504 : ℚ), (231/256 : ℚ)]
          pairUpper := ![(1547/3824 : ℚ), (5201/12032 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(13947493327/500000000000 : ℚ),(278949866541/10000000000000 : ℚ)⟩, ⟨(3855352412829/5000000000000 : ℚ),(7710704825659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(266889565611/2500000000000 : ℚ),(213511652489/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1050164203447/10000000000000 : ℚ),(131270525431/1250000000000 : ℚ)⟩, ⟨(8490066388681/10000000000000 : ℚ),(4245033194341/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(611204527917/2500000000000 : ℚ),(2444818111669/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(182689571777/5000000000000 : ℚ),(73075828711/2000000000000 : ℚ)⟩, ⟨(9106819399/200000000000 : ℚ),(455340969951/10000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(868611472683/10000000000000 : ℚ),(217152868171/2500000000000 : ℚ)⟩, ⟨(129847142119/1250000000000 : ℚ),(1038777136953/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-3654833870601/80000000000000 : ℚ), (-107431406959503/80000000000000 : ℚ), (-7/4 : ℚ), (-14339264423047/80000000000000 : ℚ)]
          slope := ![(21621874326833/80000000000000 : ℚ), (185884388324371/80000000000000 : ℚ), (11/4 : ℚ), (51603182518657/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-75251020489939591/797990000000000000 : ℚ), (-1580569116353981/13690000000000000 : ℚ), (-1485144041717/976562500000 : ℚ)]
          pairSlope := ![(1366282496016989/3117148437500000 : ℚ), (26606388800921/53476562500000 : ℚ), (2461706541717/976562500000 : ℚ)]
          pairLower := ![(883/3008 : ℚ), (479/1504 : ℚ), (231/256 : ℚ)]
          pairUpper := ![(1547/3824 : ℚ), (5201/12032 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(32632445273/1250000000000 : ℚ),(52211912437/2000000000000 : ℚ)⟩, ⟨(7673671925677/10000000000000 : ℚ),(3836835962839/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1024233173073/10000000000000 : ℚ),(512116586537/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(982812469401/10000000000000 : ℚ),(491406234701/5000000000000 : ℚ)⟩, ⟨(422464518919/500000000000 : ℚ),(8449290378381/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2345599205393/10000000000000 : ℚ),(1172799602697/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(171829569253/5000000000000 : ℚ),(343659138507/10000000000000 : ℚ)⟩, ⟨(215011216577/5000000000000 : ℚ),(86004486631/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(415091831519/5000000000000 : ℚ),(830183663039/10000000000000 : ℚ)⟩, ⟨(996115811897/10000000000000 : ℚ),(498057905949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,1/8,0] : Fin 4 → ℝ) i) ((![1,0,5/16,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![3/4,0,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,0,5/16,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,0,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,0,5/16,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace1Part012
end

section
namespace HlawkaHalfMinSixRelativeFace0Part007
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 1 (1/2 : ℚ)) 2 (-1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-124753475506791/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (287234420996493/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(21365348782429/542600000000000 : ℚ), (-37776740462014261/47490000000000000 : ℚ), (-179896003691499/158750000000000 : ℚ)]
          pairSlope := ![(-194178190789801/847812500000000 : ℚ), (9956239510004777/5936250000000000 : ℚ), (20921578371967/9921875000000 : ℚ)]
          pairLower := ![(-1/2 : ℚ), (245/341 : ℚ), (293/376 : ℚ)]
          pairUpper := ![(617/4192 : ℚ), (149/188 : ℚ), (713/752 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(733843973569/2000000000000 : ℚ),(1834609933923/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5319155944379/10000000000000 : ℚ),(265957797219/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(409554407939/1000000000000 : ℚ),(4095544079391/10000000000000 : ℚ)⟩, ⟨(5099591559687/10000000000000 : ℚ),(637448944961/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(5665425111/1000000000000 : ℚ),(56654251111/10000000000000 : ℚ)⟩, ⟨(1334494352973/2500000000000 : ℚ),(5337977411893/10000000000000 : ℚ)⟩, ⟨(346428451303/400000000000 : ℚ),(541294455161/625000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-50424119433979/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (114868765691823/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(512537438603181/13565000000000000 : ℚ), (-12782282196932353/15830000000000000 : ℚ), (-1470734571373797/1270000000000000 : ℚ)]
          pairSlope := ![(-37597796894353/169562500000000 : ℚ), (416664454332423/247343750000000 : ℚ), (169260646424761/79375000000000 : ℚ)]
          pairLower := ![(-1/2 : ℚ), (245/341 : ℚ), (293/376 : ℚ)]
          pairUpper := ![(617/4192 : ℚ), (149/188 : ℚ), (713/752 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3601722816711/10000000000000 : ℚ),(450215352089/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2610653765723/5000000000000 : ℚ),(5221307531447/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(251774769543/625000000000 : ℚ),(4028396312689/10000000000000 : ℚ)⟩, ⟨(2518195170911/5000000000000 : ℚ),(5036390341823/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(25739238969/5000000000000 : ℚ),(51478477939/10000000000000 : ℚ)⟩, ⟨(32976774159/62500000000 : ℚ),(5276283865441/10000000000000 : ℚ)⟩, ⟨(1727536138257/2000000000000 : ℚ),(4318840345643/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-158622467579163/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (334129206247461/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(26865169055057/842500000000000 : ℚ), (-21002095342761617/22170000000000000 : ℚ), (-5179209933039947/4195000000000000 : ℚ)]
          pairSlope := ![(12951884221593/184296875000000 : ℚ), (20743596450147307/11085000000000000 : ℚ), (36362889508977/16386718750000 : ℚ)]
          pairLower := ![(-7/32 : ℚ), (263/341 : ℚ), (4937/6016 : ℚ)]
          pairUpper := ![(721/2096 : ℚ), (79/94 : ℚ), (361/376 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4665366693503/10000000000000 : ℚ),(36448177293/78125000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6187577893471/10000000000000 : ℚ),(193361809171/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(619945783663/1250000000000 : ℚ),(991913253861/2000000000000 : ℚ)⟩, ⟨(1172868451893/2000000000000 : ℚ),(2932171129733/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(560620227499/10000000000000 : ℚ),(224248091/4000000000 : ℚ)⟩, ⟨(1250771386389/2000000000000 : ℚ),(3126928465973/5000000000000 : ℚ)⟩, ⟨(8959056260229/10000000000000 : ℚ),(895905626023/1000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-12879887544669/16000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (134218263375933/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(25288839776769/842500000000000 : ℚ), (-5346964385760443/5542500000000000 : ℚ), (-10601597375336843/8390000000000000 : ℚ)]
          pairSlope := ![(7082096891623/105312500000000 : ℚ), (20901710889614863/11085000000000000 : ℚ), (147305946360077/65546875000000 : ℚ)]
          pairLower := ![(-7/32 : ℚ), (263/341 : ℚ), (4937/6016 : ℚ)]
          pairUpper := ![(721/2096 : ℚ), (79/94 : ℚ), (361/376 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(229997991869/500000000000 : ℚ),(4599959837381/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6100830153451/10000000000000 : ℚ),(1525207538363/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(4895575651437/10000000000000 : ℚ),(2447787825719/5000000000000 : ℚ)⟩, ⟨(1161333809443/2000000000000 : ℚ),(362916815451/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(21259642341/400000000000 : ℚ),(265745529263/5000000000000 : ℚ)⟩, ⟨(3099865909253/5000000000000 : ℚ),(6199731818507/10000000000000 : ℚ)⟩, ⟨(4470419059353/5000000000000 : ℚ),(8940838118707/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-99214763220623/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (248658450665463/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(83279258627036697/2114590000000000000 : ℚ), (-10655731978285521/14780000000000000 : ℚ), (-2036905904642263/2247500000000000 : ℚ)]
          pairSlope := ![(-610946280287191/8260117187500000 : ℚ), (23320213251682677/14780000000000000 : ℚ), (194685165379643/105351562500000 : ℚ)]
          pairLower := ![(-48/131 : ℚ), (35/51 : ℚ), (129/188 : ℚ)]
          pairUpper := ![(641/2656 : ℚ), (263/341 : ℚ), (10953/12032 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2918081271193/10000000000000 : ℚ),(1459040635597/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2302393061717/5000000000000 : ℚ),(920957224687/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(332421302617/5000000000000 : ℚ),(132968521047/2000000000000 : ℚ)⟩, ⟨(3618630540957/10000000000000 : ℚ),(1809315270479/5000000000000 : ℚ)⟩, ⟨(3617145884363/10000000000000 : ℚ),(904286471091/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(107664094749/5000000000000 : ℚ),(215328189499/10000000000000 : ℚ)⟩, ⟨(619945783663/1250000000000 : ℚ),(991913253861/2000000000000 : ℚ)⟩, ⟨(60620183169/78125000000 : ℚ),(7759383445633/10000000000000 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-39931885291113/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (99020824987601/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(78662439745348683/2114590000000000000 : ℚ), (-2159421447313007/2956000000000000 : ℚ), (-4146953878540813/4495000000000000 : ℚ)]
          pairSlope := ![(-2347138231129241/33040468750000000 : ℚ), (23380889372023293/14780000000000000 : ℚ), (65382478921271/35117187500000 : ℚ)]
          pairLower := ![(-48/131 : ℚ), (35/51 : ℚ), (129/188 : ℚ)]
          pairUpper := ![(641/2656 : ℚ), (263/341 : ℚ), (10953/12032 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(356534690099/1250000000000 : ℚ),(2852277520793/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(900189318069/2000000000000 : ℚ),(2250473295173/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(79036436803/1250000000000 : ℚ),(25291659777/400000000000 : ℚ)⟩, ⟨(1775575492557/5000000000000 : ℚ),(710230197023/2000000000000 : ℚ)⟩, ⟨(3549667038817/10000000000000 : ℚ),(1774833519409/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(20055448879/1000000000000 : ℚ),(200554488791/10000000000000 : ℚ)⟩, ⟨(4895575651437/10000000000000 : ℚ),(2447787825719/5000000000000 : ℚ)⟩, ⟨(1930754189299/2500000000000 : ℚ),(7723016757197/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-134597085964823/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (301303071808623/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2840730386649959/130880000000000000 : ℚ), (-6045879388102201/6865000000000000 : ℚ), (-3884796602830113/3730000000000000 : ℚ)]
          pairSlope := ![(9929035442441429/57260000000000000 : ℚ), (12277177268542197/6865000000000000 : ℚ), (175215294598667/87421875000000 : ℚ)]
          pairLower := ![(-231/2096 : ℚ), (38/51 : ℚ), (2241/3008 : ℚ)]
          pairUpper := ![(553/1328 : ℚ), (281/341 : ℚ), (5601/6016 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3958737822493/10000000000000 : ℚ),(1979368911247/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2789843257487/5000000000000 : ℚ),(223187460599/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25941548373/10000000000000 : ℚ),(12970774187/5000000000000 : ℚ)⟩, ⟨(4518312194889/10000000000000 : ℚ),(451831219489/1000000000000 : ℚ)⟩, ⟨(564615608047/1250000000000 : ℚ),(4516924864377/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(469562121673/5000000000000 : ℚ),(939124243347/10000000000000 : ℚ)⟩, ⟨(5930212289023/10000000000000 : ℚ),(11582445877/19531250000 : ℚ)⟩, ⟨(8244909855837/10000000000000 : ℚ),(4122454927919/5000000000000 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-54479375823191/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (120664586066299/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2702458432096821/130880000000000000 : ℚ), (-6148715307907787/6865000000000000 : ℚ), (-792811840320129/746000000000000 : ℚ)]
          pairSlope := ![(9520856831550943/57260000000000000 : ℚ), (12354396702152373/6865000000000000 : ℚ), (29489077514473/14570312500000 : ℚ)]
          pairLower := ![(-231/2096 : ℚ), (38/51 : ℚ), (2241/3008 : ℚ)]
          pairUpper := ![(553/1328 : ℚ), (281/341 : ℚ), (5601/6016 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3891383987369/10000000000000 : ℚ),(389138398737/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(685594239013/1250000000000 : ℚ),(1096950782421/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1452067973/625000000000 : ℚ),(23233087569/10000000000000 : ℚ)⟩, ⟨(4452325492437/10000000000000 : ℚ),(2226162746219/5000000000000 : ℚ)⟩, ⟨(2225466555373/5000000000000 : ℚ),(4450933110747/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(898875213159/10000000000000 : ℚ),(22471880329/250000000000 : ℚ)⟩, ⟨(5873105976843/10000000000000 : ℚ),(1468276494211/2500000000000 : ℚ)⟩, ⟨(82154961977/100000000000 : ℚ),(8215496197701/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 1 (1/8 : ℚ)
    (.split 2 (-5/8 : ℚ)
      (.cell
        { offset := ![(-194089488320539/200000000000000 : ℚ), (-33982632590783/40000000000000 : ℚ), (-17/10 : ℚ), (-161951523479451/200000000000000 : ℚ)]
          slope := ![(-379396646852751/200000000000000 : ℚ), (348912591306327/200000000000000 : ℚ), (27/10 : ℚ), (338527465632441/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(41004738902053/857500000000000 : ℚ), (-37776740462014261/47490000000000000 : ℚ), (-3769430963141/2593750000000 : ℚ)]
          pairSlope := ![(41393010435769/428750000000000 : ℚ), (9956239510004777/5936250000000000 : ℚ), (6363180963141/2593750000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (245/341 : ℚ), (669/752 : ℚ)]
          pairUpper := ![(53/131 : ℚ), (149/188 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(952656020467/2000000000000 : ℚ),(74426251599/156250000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(129226885669/200000000000 : ℚ),(6461344283451/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6269027141341/10000000000000 : ℚ),(3134513570671/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(409554407939/1000000000000 : ℚ),(4095544079391/10000000000000 : ℚ)⟩, ⟨(7292263419939/10000000000000 : ℚ),(364613170997/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(173757014263/2000000000000 : ℚ),(217196267829/2500000000000 : ℚ)⟩, ⟨(1334494352973/2500000000000 : ℚ),(5337977411893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-79093774655417/80000000000000 : ℚ), (-69071264103069/80000000000000 : ℚ), (-7/4 : ℚ), (-65776302230237/80000000000000 : ℚ)]
          slope := ![(-152972575157699/80000000000000 : ℚ), (140335266749051/80000000000000 : ℚ), (11/4 : ℚ), (136037339392537/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(3112440439753/68600000000000 : ℚ), (-12782282196932353/15830000000000000 : ℚ), (-9673370073243/6484375000000 : ℚ)]
          pairSlope := ![(79829013879147/857500000000000 : ℚ), (416664454332423/247343750000000 : ℚ), (16157745073243/6484375000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (245/341 : ℚ), (669/752 : ℚ)]
          pairUpper := ![(53/131 : ℚ), (149/188 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2349153651079/5000000000000 : ℚ),(4698307302159/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(159471894033/250000000000 : ℚ),(6378875761321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6183515426933/10000000000000 : ℚ),(3091757713467/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(251774769543/625000000000 : ℚ),(4028396312689/10000000000000 : ℚ)⟩, ⟨(7249745519447/10000000000000 : ℚ),(906218189931/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(830352654457/10000000000000 : ℚ),(415176327229/5000000000000 : ℚ)⟩, ⟨(32976774159/62500000000 : ℚ),(5276283865441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-36485447045997/200000000000000 : ℚ), (-39833925074453/40000000000000 : ℚ), (-17/10 : ℚ), (-192164364728527/200000000000000 : ℚ)]
          slope := ![(-26490274157727/40000000000000 : ℚ), (385619173829883/200000000000000 : ℚ), (27/10 : ℚ), (377022892042989/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(251235500064917/46750000000000000 : ℚ), (-21002095342761617/22170000000000000 : ℚ), (-63160540555249/42148437500000 : ℚ)]
          pairSlope := ![(62653623554823/182617187500000 : ℚ), (20743596450147307/11085000000000000 : ℚ), (105308978055249/42148437500000 : ℚ)]
          pairLower := ![(-1/64 : ℚ), (263/341 : ℚ), (10953/12032 : ℚ)]
          pairUpper := ![(71/131 : ℚ), (79/94 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5651893080249/10000000000000 : ℚ),(22607572321/40000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(446318488229/625000000000 : ℚ),(1428219162333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6981905408203/10000000000000 : ℚ),(1745476352051/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(619945783663/1250000000000 : ℚ),(991913253861/2000000000000 : ℚ)⟩, ⟨(60620183169/78125000000 : ℚ),(7759383445633/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(956610288803/5000000000000 : ℚ),(1913220577607/10000000000000 : ℚ)⟩, ⟨(1250771386389/2000000000000 : ℚ),(3126928465973/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-14415101125373/80000000000000 : ℚ), (-81202834952299/80000000000000 : ℚ), (-7/4 : ℚ), (-78294809543787/80000000000000 : ℚ)]
          slope := ![(-51776689756363/80000000000000 : ℚ), (155555906956197/80000000000000 : ℚ), (11/4 : ℚ), (151987419099813/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(30445337864679/5843750000000000 : ℚ), (-5346964385760443/5542500000000000 : ℚ), (-64869774911741/42148437500000 : ℚ)]
          pairSlope := ![(243058289430657/730468750000000 : ℚ), (20901710889614863/11085000000000000 : ℚ), (107018212411741/42148437500000 : ℚ)]
          pairLower := ![(-1/64 : ℚ), (263/341 : ℚ), (10953/12032 : ℚ)]
          pairUpper := ![(71/131 : ℚ), (79/94 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5592486395983/10000000000000 : ℚ),(349530399749/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(7070723043463/10000000000000 : ℚ),(883840380433/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6908519049991/10000000000000 : ℚ),(863564881249/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4895575651437/10000000000000 : ℚ),(2447787825719/5000000000000 : ℚ)⟩, ⟨(1930754189299/2500000000000 : ℚ),(7723016757197/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1855514685479/10000000000000 : ℚ),(46387867137/250000000000 : ℚ)⟩, ⟨(3099865909253/5000000000000 : ℚ),(6199731818507/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-95577345349889/200000000000000 : ℚ), (-184175756652521/200000000000000 : ℚ), (-17/10 : ℚ), (-166643481065947/200000000000000 : ℚ)]
        slope := ![(-48575780224857/40000000000000 : ℚ), (367076940594561/200000000000000 : ℚ), (27/10 : ℚ), (344669925006567/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(1627917830011093/74825000000000000 : ℚ), (-9459244693516171/11980000000000000 : ℚ), (-99800525644881/73750000000000 : ℚ)]
        pairSlope := ![(32355241860050767/74825000000000000 : ℚ), (20100359090307903/11980000000000000 : ℚ), (173550525644881/73750000000000 : ℚ)]
        pairLower := ![(-13/262 : ℚ), (35/51 : ℚ), (317/376 : ℚ)]
        pairUpper := ![(53/83 : ℚ), (281/341 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4901278854879/10000000000000 : ℚ),(30632992843/62500000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4497757428227/10000000000000 : ℚ),(1124439357057/2500000000000 : ℚ)⟩, ⟨(6797721122121/10000000000000 : ℚ),(3398860561061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(638277638901/1000000000000 : ℚ),(6382776389011/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(751923353/2500000000000 : ℚ),(3007693413/10000000000000 : ℚ)⟩, ⟨(3618630540957/10000000000000 : ℚ),(1809315270479/5000000000000 : ℚ)⟩, ⟨(49276840817/78125000000 : ℚ),(6307435624577/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2978749610091/10000000000000 : ℚ),(744687402523/2500000000000 : ℚ)⟩, ⟨(5930212289023/10000000000000 : ℚ),(11582445877/19531250000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-38441301526709/80000000000000 : ℚ), (-14996195280001/16000000000000 : ℚ), (-7/4 : ℚ), (-67717737081229/80000000000000 : ℚ)]
        slope := ![(-96652415267089/80000000000000 : ℚ), (147861645337791/80000000000000 : ℚ), (11/4 : ℚ), (138578960649899/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(99335343752419/4676562500000000 : ℚ), (-768159002638003/958400000000000 : ℚ), (-51159884662847/36875000000000 : ℚ)]
        pairSlope := ![(15820754097485773/37412500000000000 : ℚ), (40381119261159039/23960000000000000 : ℚ), (88034884662847/36875000000000 : ℚ)]
        pairLower := ![(-13/262 : ℚ), (35/51 : ℚ), (317/376 : ℚ)]
        pairUpper := ![(53/83 : ℚ), (281/341 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2418490610043/5000000000000 : ℚ),(4836981220087/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4393291603049/10000000000000 : ℚ),(87865832061/200000000000 : ℚ)⟩, ⟨(672098387899/1000000000000 : ℚ),(6720983878991/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(393690229119/625000000000 : ℚ),(1259808733181/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2588306289/10000000000000 : ℚ),(258830629/1000000000000 : ℚ)⟩, ⟨(1775575492557/5000000000000 : ℚ),(710230197023/2000000000000 : ℚ)⟩, ⟨(6253834695197/10000000000000 : ℚ),(3126917347599/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2912687468891/10000000000000 : ℚ),(728171867223/2500000000000 : ℚ)⟩, ⟨(5873105976843/10000000000000 : ℚ),(1468276494211/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (-5/8 : ℚ)
    (.cell
      { offset := ![(-194089488320539/200000000000000 : ℚ), (-15722746494511/200000000000000 : ℚ), (-17/10 : ℚ), (-67529169326911/200000000000000 : ℚ)]
        slope := ![(-379396646852751/200000000000000 : ℚ), (77959557940977/200000000000000 : ℚ), (27/10 : ℚ), (195164859914433/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(8958488760433473/199022000000000000 : ℚ), (-647752374892613/1142500000000000 : ℚ), (-1273605277126271/2241000000000000 : ℚ)]
        pairSlope := ![(267047948835519/7774296875000000 : ℚ), (6248678600115639/4570000000000000 : ℚ), (252887438424173/175078125000000 : ℚ)]
        pairLower := ![(-24/83 : ℚ), (35/59 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(653/1888 : ℚ), (38/51 : ℚ), (5249/6016 : ℚ)]
        anchorPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79446081561/400000000000 : ℚ),(993076019513/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(3512931915303/5000000000000 : ℚ),(7025863830607/10000000000000 : ℚ)⟩, ⟨(57747820697/400000000000 : ℚ),(721847758713/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3614164072489/10000000000000 : ℚ),(361416407249/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(175399967089/5000000000000 : ℚ),(350799934179/10000000000000 : ℚ)⟩, ⟨(1220824658409/5000000000000 : ℚ),(2441649316819/10000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(284465904943/5000000000000 : ℚ),(568931809887/10000000000000 : ℚ)⟩, ⟨(4518312194889/10000000000000 : ℚ),(451831219489/1000000000000 : ℚ)⟩, ⟨(345975715647/500000000000 : ℚ),(6919514312941/10000000000000 : ℚ)⟩] }
      { offset := ![(-79093774655417/80000000000000 : ℚ), (-6115841549969/80000000000000 : ℚ), (-7/4 : ℚ), (-26986139277577/80000000000000 : ℚ)]
        slope := ![(-152972575157699/80000000000000 : ℚ), (30003849833903/80000000000000 : ℚ), (11/4 : ℚ), (77166850722467/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(528949076423023/12438875000000000 : ℚ), (-653575339816739/1142500000000000 : ℚ), (-6434880765965987/11205000000000000 : ℚ)]
        pairSlope := ![(1027488116032431/31097187500000000 : ℚ), (6239466304601769/4570000000000000 : ℚ), (63285265479823/43769531250000 : ℚ)]
        pairLower := ![(-24/83 : ℚ), (35/59 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(653/1888 : ℚ), (38/51 : ℚ), (5249/6016 : ℚ)]
        anchorPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(240947672121/1250000000000 : ℚ),(1927581376969/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1738324717701/2500000000000 : ℚ),(1390659774161/2000000000000 : ℚ)⟩, ⟨(681905678043/5000000000000 : ℚ),(1363811356087/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(876896030937/2500000000000 : ℚ),(3507584123749/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(329697884623/10000000000000 : ℚ),(20606117789/625000000000 : ℚ)⟩, ⟨(594681048699/2500000000000 : ℚ),(2378724194797/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(269758899023/5000000000000 : ℚ),(539517798047/10000000000000 : ℚ)⟩, ⟨(4452325492437/10000000000000 : ℚ),(2226162746219/5000000000000 : ℚ)⟩, ⟨(6872488934589/10000000000000 : ℚ),(687248893459/1000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-36485447045997/200000000000000 : ℚ), (-42006106626091/200000000000000 : ℚ), (-17/10 : ℚ), (-103081688006923/200000000000000 : ℚ)]
        slope := ![(-26490274157727/40000000000000 : ℚ), (28947777567219/40000000000000 : ℚ), (27/10 : ℚ), (10188690127551/8000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(818040475578779/60920000000000000 : ℚ), (-5974969202137621/8090000000000000 : ℚ), (-572979047195437/772500000000000 : ℚ)]
        pairSlope := ![(1478893081131817/5330500000000000 : ℚ), (3253640212500117/2022500000000000 : ℚ), (80215947869747/48281250000000 : ℚ)]
        pairLower := ![(-63/1328 : ℚ), (79/118 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(469/944 : ℚ), (41/51 : ℚ), (2713/3008 : ℚ)]
        anchorPowers := ![⟨(134137672963/1250000000000 : ℚ),(214620276741/2000000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3031814353143/10000000000000 : ℚ),(378976794143/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(19162524709/78125000000 : ℚ),(2452803162753/10000000000000 : ℚ)⟩, ⟨(1340174887371/5000000000000 : ℚ),(2680349774743/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2358493085081/5000000000000 : ℚ),(4716986170163/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1332154773/5000000000000 : ℚ),(2664309547/10000000000000 : ℚ)⟩, ⟨(846158527209/2500000000000 : ℚ),(3384634108837/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1512663371351/10000000000000 : ℚ),(189082921419/1250000000000 : ℚ)⟩, ⟨(2773619883431/5000000000000 : ℚ),(5547239766863/10000000000000 : ℚ)⟩, ⟨(1891926697271/2500000000000 : ℚ),(1513541357817/2000000000000 : ℚ)⟩] }
      { offset := ![(-14415101125373/80000000000000 : ℚ), (-16639629467591/80000000000000 : ℚ), (-7/4 : ℚ), (-41517628682261/80000000000000 : ℚ)]
        slope := ![(-51776689756363/80000000000000 : ℚ), (11345568179341/16000000000000 : ℚ), (11/4 : ℚ), (101505408620099/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(788337856066857/60920000000000000 : ℚ), (-6057635128067379/8090000000000000 : ℚ), (-232567045567469/309000000000000 : ℚ)]
        pairSlope := ![(1020243141795341/3807500000000000 : ℚ), (6528401364929121/4045000000000000 : ℚ), (3223686729403/1931250000000 : ℚ)]
        pairLower := ![(-63/1328 : ℚ), (79/118 : ℚ), (19/32 : ℚ)]
        pairUpper := ![(469/944 : ℚ), (41/51 : ℚ), (2713/3008 : ℚ)]
        anchorPowers := ![⟨(514825040191/5000000000000 : ℚ),(1029650080383/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1482772452937/5000000000000 : ℚ),(23724359247/80000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(73546434313/312500000000 : ℚ),(2353485898017/10000000000000 : ℚ)⟩, ⟨(2578538222577/10000000000000 : ℚ),(1289269111289/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1153470552501/2500000000000 : ℚ),(922776442001/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2287661717/10000000000000 : ℚ),(1143830859/5000000000000 : ℚ)⟩, ⟨(3317408712857/10000000000000 : ℚ),(1658704356429/5000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
        upperPowers := ![⟨(91291921993/625000000000 : ℚ),(1460670751889/10000000000000 : ℚ)⟩, ⟨(2743516813213/5000000000000 : ℚ),(5487033626427/10000000000000 : ℚ)⟩, ⟨(3764375163707/5000000000000 : ℚ),(1505750065483/2000000000000 : ℚ)⟩] }
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11Data : CertificateTree :=
  (.split 1 (3/8 : ℚ)
    (.cell
      { offset := ![(-95577345349889/200000000000000 : ℚ), (-184175756652521/200000000000000 : ℚ), (-17/10 : ℚ), (-31400046255839/40000000000000 : ℚ)]
        slope := ![(-48575780224857/40000000000000 : ℚ), (367076940594561/200000000000000 : ℚ), (27/10 : ℚ), (331973574366051/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-2778382861034389/70650000000000000 : ℚ), (-1924328992951967/2732500000000000 : ℚ), (-120065778273131/95625000000000 : ℚ)]
        pairSlope := ![(1332145071625087/2207812500000000 : ℚ), (17116656119181597/10930000000000000 : ℚ), (215690778273131/95625000000000 : ℚ)]
        pairLower := ![(11/166 : ℚ), (175/271 : ℚ), (599/752 : ℚ)]
        pairUpper := ![(47/67 : ℚ), (41/51 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4617653861151/10000000000000 : ℚ),(144301683161/312500000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4497757428227/10000000000000 : ℚ),(1124439357057/2500000000000 : ℚ)⟩, ⟨(6797721122121/10000000000000 : ℚ),(3398860561061/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1536914696139/2500000000000 : ℚ),(6147658784557/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3284266697/5000000000000 : ℚ),(1313706679/2000000000000 : ℚ)⟩, ⟨(767583542787/2500000000000 : ℚ),(3070334171149/10000000000000 : ℚ)⟩, ⟨(2705417252413/5000000000000 : ℚ),(5410834504827/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1919695087233/5000000000000 : ℚ),(3839390174467/10000000000000 : ℚ)⟩, ⟨(2773619883431/5000000000000 : ℚ),(5547239766863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-38441301526709/80000000000000 : ℚ), (-14996195280001/16000000000000 : ℚ), (-7/4 : ℚ), (-63728690083671/80000000000000 : ℚ)]
        slope := ![(-96652415267089/80000000000000 : ℚ), (147861645337791/80000000000000 : ℚ), (11/4 : ℚ), (133326972194009/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-2735166595857647/70650000000000000 : ℚ), (-389879113536777/546500000000000 : ℚ), (-61470918761777/47812500000000 : ℚ)]
        pairSlope := ![(20943799703649401/35325000000000000 : ℚ), (17159522225498361/10930000000000000 : ℚ), (109283418761777/47812500000000 : ℚ)]
        pairLower := ![(11/166 : ℚ), (175/271 : ℚ), (599/752 : ℚ)]
        pairUpper := ![(47/67 : ℚ), (41/51 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4552049291689/10000000000000 : ℚ),(455204929169/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(4393291603049/10000000000000 : ℚ),(87865832061/200000000000 : ℚ)⟩, ⟨(672098387899/1000000000000 : ℚ),(6720983878991/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6060316917909/10000000000000 : ℚ),(606031691791/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(5734989697/10000000000000 : ℚ),(2867494849/5000000000000 : ℚ)⟩, ⟨(93872655967/312500000000 : ℚ),(600784998189/2000000000000 : ℚ)⟩, ⟨(5349641754817/10000000000000 : ℚ),(2674820877409/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1885964033569/5000000000000 : ℚ),(3771928067139/10000000000000 : ℚ)⟩, ⟨(2743516813213/5000000000000 : ℚ),(5487033626427/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-95577345349889/200000000000000 : ℚ), (-127457388807039/200000000000000 : ℚ), (-17/10 : ℚ), (-5062807410129/8000000000000 : ℚ)]
          slope := ![(-48575780224857/40000000000000 : ℚ), (291138622417017/200000000000000 : ℚ), (27/10 : ℚ), (289860994241073/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-9118162166021343/121310000000000000 : ℚ), (-17863414449619819/29640000000000000 : ℚ), (-5939074327211307/5607500000000000 : ℚ)]
          pairSlope := ![(214654102585099/379093750000000 : ℚ), (42312209098731679/29640000000000000 : ℚ), (177457822143043/87617187500000 : ℚ)]
          pairLower := ![(19/134 : ℚ), (35/59 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(1173/1888 : ℚ), (211/271 : ℚ), (11267/12032 : ℚ)]
          anchorPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(3748746729617/10000000000000 : ℚ),(1874373364809/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1861326253723/5000000000000 : ℚ),(3722652507447/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(4497757428227/10000000000000 : ℚ),(1124439357057/2500000000000 : ℚ)⟩, ⟨(1078291194137/2000000000000 : ℚ),(2695727985343/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5367796189649/10000000000000 : ℚ),(107355923793/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25610719013/5000000000000 : ℚ),(51221438027/10000000000000 : ℚ)⟩, ⟨(1220824658409/5000000000000 : ℚ),(2441649316819/10000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(172893743261/625000000000 : ℚ),(2766299892177/10000000000000 : ℚ)⟩, ⟨(5087981739029/10000000000000 : ℚ),(508798173903/1000000000000 : ℚ)⟩, ⟨(1046839942433/1250000000000 : ℚ),(1674943907893/2000000000000 : ℚ)⟩] }
        { offset := ![(-38441301526709/80000000000000 : ℚ), (-51537475033237/80000000000000 : ℚ), (-7/4 : ℚ), (-10234422793229/16000000000000 : ℚ)]
          slope := ![(-96652415267089/80000000000000 : ℚ), (116476348068641/80000000000000 : ℚ), (11/4 : ℚ), (115950205472981/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-11199645059254739/151637500000000000 : ℚ), (-4511664714484423/7410000000000000 : ℚ), (-24248485791686661/22430000000000000 : ℚ)]
          pairSlope := ![(5247193110381909/9477343750000000 : ℚ), (52883380175273/37050000000000 : ℚ), (11203376195677/5476074218750 : ℚ)]
          pairLower := ![(19/134 : ℚ), (35/59 : ℚ), (3/4 : ℚ)]
          pairUpper := ![(1173/1888 : ℚ), (211/271 : ℚ), (11267/12032 : ℚ)]
          anchorPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1840624108329/5000000000000 : ℚ),(3681248216659/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182757549879/500000000000 : ℚ),(3655150997581/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(4393291603049/10000000000000 : ℚ),(87865832061/200000000000 : ℚ)⟩, ⟨(1058875891533/2000000000000 : ℚ),(2647189728833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1054092777027/2000000000000 : ℚ),(329403992821/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(46455186411/10000000000000 : ℚ),(11613796603/2500000000000 : ℚ)⟩, ⟨(594681048699/2500000000000 : ℚ),(2378724194797/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2701245528117/10000000000000 : ℚ),(1350622764059/5000000000000 : ℚ)⟩, ⟨(1256178080099/2500000000000 : ℚ),(5024712320397/10000000000000 : ℚ)⟩, ⟨(1043407150067/1250000000000 : ℚ),(8347257200537/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-95577345349889/200000000000000 : ℚ), (-254622142375259/200000000000000 : ℚ), (-17/10 : ℚ), (-6838356973449/8000000000000 : ℚ)]
          slope := ![(-48575780224857/40000000000000 : ℚ), (450114641457147/200000000000000 : ℚ), (27/10 : ℚ), (350263150089039/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-8885716366192143/32705000000000000 : ℚ), (-17863414449619819/29640000000000000 : ℚ), (-1776966636423/1250000000000 : ℚ)]
          pairSlope := ![(3972187583918309/4088125000000000 : ℚ), (42312209098731679/29640000000000000 : ℚ), (3026966636423/1250000000000 : ℚ)]
          pairLower := ![(89/268 : ℚ), (35/59 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(44/59 : ℚ), (211/271 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩, ⟨(7488886540447/10000000000000 : ℚ),(234027704389/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2514101828473/5000000000000 : ℚ),(5028203656947/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(4497757428227/10000000000000 : ℚ),(1124439357057/2500000000000 : ℚ)⟩, ⟨(104193204041/125000000000 : ℚ),(8335456323281/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3243177315639/5000000000000 : ℚ),(6486354631279/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(101957474577/2000000000000 : ℚ),(254893686443/5000000000000 : ℚ)⟩, ⟨(1220824658409/5000000000000 : ℚ),(2441649316819/10000000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4529203091497/10000000000000 : ℚ),(2264601545749/5000000000000 : ℚ)⟩, ⟨(5087981739029/10000000000000 : ℚ),(508798173903/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-38441301526709/80000000000000 : ℚ), (-104284480044721/80000000000000 : ℚ), (-7/4 : ℚ), (-2780170911589/3200000000000 : ℚ)]
          slope := ![(-96652415267089/80000000000000 : ℚ), (182400680624767/80000000000000 : ℚ), (11/4 : ℚ), (140894480047673/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17747514756091947/65410000000000000 : ℚ), (-4511664714484423/7410000000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
          pairSlope := ![(15736129461245797/16352500000000000 : ℚ), (52883380175273/37050000000000 : ℚ), (1536683753763/625000000000 : ℚ)]
          pairLower := ![(89/268 : ℚ), (35/59 : ℚ), (7/8 : ℚ)]
          pairUpper := ![(44/59 : ℚ), (211/271 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩, ⟨(1862222857941/2500000000000 : ℚ),(1489778286353/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99291818271/200000000000 : ℚ),(4964590913551/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(4393291603049/10000000000000 : ℚ),(87865832061/200000000000 : ℚ)⟩, ⟨(4145470014199/5000000000000 : ℚ),(8290940028399/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6404294547621/10000000000000 : ℚ),(3202147273811/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(482449471171/10000000000000 : ℚ),(120612367793/2500000000000 : ℚ)⟩, ⟨(594681048699/2500000000000 : ℚ),(2378724194797/10000000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(111581407923/250000000000 : ℚ),(4463256316921/10000000000000 : ℚ)⟩, ⟨(1256178080099/2500000000000 : ℚ),(5024712320397/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell11Data) reserveBounds (by decide +kernel)

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,1/2] : Fin 4 → ℝ) i) ((![0,1/2,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,0,-1,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![0,1/2,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![0,1/2,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace0Part007
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,1/8,0] : Fin 4 → ℝ) i) ((![1,0,5/16,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![0,0,-1,1/2] : Fin 4 → ℝ) i) ((![0,1/2,-1/4,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfMinSixRelativeFace1Part012.checkedPacket, HlawkaHalfMinSixRelativeFace0Part007.checkedPacket⟩

#print axioms solution
