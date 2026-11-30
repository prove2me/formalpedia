-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p027
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T03:10:23.063706+00:00
-- url     : https://prove2.me/submissions/fdb8134f-c26d-4b1f-b5c5-c1da970b2a92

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
namespace HlawkaHalfMinSixRelativeFace2Part012
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 3 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 0 (3/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-1/16 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (-1/16 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 0 (5/8 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-6906377972593/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (46442598337197/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-3768790560753/7977500000000000 : ℚ), (491791636018049/466110000000000000 : ℚ), (-3270919024697757/7876880000000000 : ℚ)]
          pairSlope := ![(3409387141133/31162109375000 : ℚ), (1005598315416827/29131875000000000 : ℚ), (8746210258023631/7692265625000000 : ℚ)]
          pairLower := ![(13/3008 : ℚ), (-31/1084 : ℚ), (237/472 : ℚ)]
          pairUpper := ![(69/256 : ℚ), (145/944 : ℚ), (5975/8576 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101564381949/5000000000000 : ℚ),(203128763899/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172009623471/2000000000000 : ℚ),(215012029339/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4133299/10000000000000 : ℚ),(41333/100000000000 : ℚ)⟩, ⟨(13587123/200000000000 : ℚ),(679356151/10000000000000 : ℚ)⟩, ⟨(778300200361/5000000000000 : ℚ),(1556600400723/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(63572489893/10000000000000 : ℚ),(31786244947/5000000000000 : ℚ)⟩, ⟨(3769150428049/10000000000000 : ℚ),(75383008561/200000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-2645829748769/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (17603858301799/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7060485148461/15955000000000000 : ℚ), (222928864791697/233055000000000000 : ℚ), (-82059434366699121/196922000000000000 : ℚ)]
          pairSlope := ![(1596533127509/15581054687500 : ℚ), (114559832058787/3641484375000000 : ℚ), (8687752441519651/7692265625000000 : ℚ)]
          pairLower := ![(13/3008 : ℚ), (-31/1084 : ℚ), (237/472 : ℚ)]
          pairUpper := ![(69/256 : ℚ), (145/944 : ℚ), (5975/8576 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47246959799/2500000000000 : ℚ),(188987839197/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(400087688677/5000000000000 : ℚ),(160035075471/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3148329/10000000000000 : ℚ),(314833/1000000000000 : ℚ)⟩, ⟨(568740469/10000000000000 : ℚ),(56874047/1000000000000 : ℚ)⟩, ⟨(751947395851/5000000000000 : ℚ),(1503894791703/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(57888063533/10000000000000 : ℚ),(28944031767/5000000000000 : ℚ)⟩, ⟨(3701656603369/10000000000000 : ℚ),(370165660337/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-12508978061837/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (67506097426443/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4666239136837/375000000000000 : ℚ), (491791636018049/466110000000000000 : ℚ), (-58025497995482171/86634000000000000 : ℚ)]
          pairSlope := ![(12193625168531/62988281250000 : ℚ), (1005598315416827/29131875000000000 : ℚ), (5146085655479147/3384140625000000 : ℚ)]
          pairLower := ![(817/12032 : ℚ), (-31/1084 : ℚ), (1183/1888 : ℚ)]
          pairUpper := ![(43/128 : ℚ), (145/944 : ℚ), (3421/4288 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45988889933/1250000000000 : ℚ),(73582223893/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(156264114413/1250000000000 : ℚ),(250022583061/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7015965259/10000000000000 : ℚ),(350798263/500000000000 : ℚ)⟩, ⟨(13587123/200000000000 : ℚ),(679356151/10000000000000 : ℚ)⟩, ⟨(88451145011/312500000000 : ℚ),(2830436640353/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(63572489893/10000000000000 : ℚ),(31786244947/5000000000000 : ℚ)⟩, ⟨(21736288743/40000000000 : ℚ),(5434072185751/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-969037600319/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (25870904120699/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-8885083289321/750000000000000 : ℚ), (222928864791697/233055000000000000 : ℚ), (-58730226170007331/86634000000000000 : ℚ)]
          pairSlope := ![(23116745870023/125976562500000 : ℚ), (114559832058787/3641484375000000 : ℚ), (2061881366807641/1353656250000000 : ℚ)]
          pairLower := ![(817/12032 : ℚ), (-31/1084 : ℚ), (1183/1888 : ℚ)]
          pairUpper := ![(43/128 : ℚ), (145/944 : ℚ), (3421/4288 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69216971451/2000000000000 : ℚ),(43260607157/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(146993773413/1250000000000 : ℚ),(235190037461/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6133122533/10000000000000 : ℚ),(3066561267/5000000000000 : ℚ)⟩, ⟨(568740469/10000000000000 : ℚ),(56874047/1000000000000 : ℚ)⟩, ⟨(1382523683147/5000000000000 : ℚ),(553009473259/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(57888063533/10000000000000 : ℚ),(28944031767/5000000000000 : ℚ)⟩, ⟨(5373043023779/10000000000000 : ℚ),(268652151189/500000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10136906139261/40000000000000 : ℚ), (-17/10 : ℚ), (-3442367948481/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (162906987292461/200000000000000 : ℚ), (27/10 : ℚ), (29958556455243/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(204871733638097/62945000000000000 : ℚ), (272880669382027/198595000000000000 : ℚ), (-626280289142250991/1370370000000000000 : ℚ)]
          pairSlope := ![(6573129562983/122939453125000 : ℚ), (229628330270157/12412187500000000 : ℚ), (12904395632143781/10706015625000000 : ℚ)]
          pairLower := ![(-81/1504 : ℚ), (-11/204 : ℚ), (281/536 : ℚ)]
          pairUpper := ![(9997/48128 : ℚ), (545/4336 : ℚ), (7615/10624 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(745360745533/5000000000000 : ℚ),(1490721491067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10124611613/1000000000000 : ℚ),(101246116131/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3016796060971/10000000000000 : ℚ),(754199015243/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(69348510313/1250000000000 : ℚ),(110957616501/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3752670153/10000000000000 : ℚ),(1876335077/5000000000000 : ℚ)⟩, ⟨(3764946401/10000000000000 : ℚ),(1882473201/5000000000000 : ℚ)⟩, ⟨(3497777077/20000000000 : ℚ),(1748888538501/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(71803245321/5000000000000 : ℚ),(143606490643/10000000000000 : ℚ)⟩, ⟨(7398769767/2000000000000 : ℚ),(9248462209/2500000000000 : ℚ)⟩, ⟨(4069405645521/10000000000000 : ℚ),(2034702822761/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4029462068623/16000000000000 : ℚ), (-7/4 : ℚ), (-1301874050397/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (64070949662533/80000000000000 : ℚ), (11/4 : ℚ), (11210174336163/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(376515340264093/125890000000000000 : ℚ), (488094744783813/397190000000000000 : ℚ), (-314778364719505439/685185000000000000 : ℚ)]
          pairSlope := ![(1217406673879/24587890625000 : ℚ), (415963110954123/24824375000000000 : ℚ), (12839743991266367/10706015625000000 : ℚ)]
          pairLower := ![(-81/1504 : ℚ), (-11/204 : ℚ), (281/536 : ℚ)]
          pairUpper := ![(9997/48128 : ℚ), (545/4336 : ℚ), (7615/10624 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(287818719187/2000000000000 : ℚ),(44971674873/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46495501799/5000000000000 : ℚ),(92991003599/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(2912315893751/10000000000000 : ℚ),(364039486719/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(127388344729/2500000000000 : ℚ),(509553378917/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(202666641/625000000000 : ℚ),(3242666257/10000000000000 : ℚ)⟩, ⟨(1626735439/5000000000000 : ℚ),(3253470879/10000000000000 : ℚ)⟩, ⟨(1693320663513/10000000000000 : ℚ),(846660331757/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(132754014541/10000000000000 : ℚ),(66377007271/5000000000000 : ℚ)⟩, ⟨(33349926341/10000000000000 : ℚ),(16674963171/5000000000000 : ℚ)⟩, ⟨(50027648357/125000000000 : ℚ),(4002211868561/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-101327879587203/200000000000000 : ℚ), (-17/10 : ℚ), (-6330154213853/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (251979961758021/200000000000000 : ℚ), (27/10 : ℚ), (43963656877107/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(15568836389547/32075000000000000 : ℚ), (272880669382027/198595000000000000 : ℚ), (-26506772421381253/37368125000000000 : ℚ)]
          pairSlope := ![(12601698905993/125292968750000 : ℚ), (229628330270157/12412187500000000 : ℚ), (14714676561496229/9342031250000000 : ℚ)]
          pairLower := ![(-29/6016 : ℚ), (-11/204 : ℚ), (1379/2144 : ℚ)]
          pairUpper := ![(6299/24064 : ℚ), (545/4336 : ℚ), (4309/5312 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(2980231752563/10000000000000 : ℚ),(745057938141/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11636312893/625000000000 : ℚ),(186181006289/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(4666295588111/10000000000000 : ℚ),(291643474257/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40707089701/500000000000 : ℚ),(814141794021/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1110129/2000000000000 : ℚ),(2775323/5000000000000 : ℚ)⟩, ⟨(3764946401/10000000000000 : ℚ),(1882473201/5000000000000 : ℚ)⟩, ⟨(3037502261281/10000000000000 : ℚ),(1518751130641/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(67031700991/2500000000000 : ℚ),(53625360793/2000000000000 : ℚ)⟩, ⟨(7398769767/2000000000000 : ℚ),(9248462209/2500000000000 : ℚ)⟩, ⟨(568355091467/1000000000000 : ℚ),(5683550914671/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-40798290202009/80000000000000 : ℚ), (-7/4 : ℚ), (-2421169392807/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (100382686945233/80000000000000 : ℚ), (11/4 : ℚ), (16637363173717/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(909793991461/2004687500000000 : ℚ), (488094744783813/397190000000000000 : ℚ), (-429704643219573303/597890000000000000 : ℚ)]
          pairSlope := ![(11784900387069/125292968750000 : ℚ), (415963110954123/24824375000000000 : ℚ), (14754342918990523/9342031250000000 : ℚ)]
          pairLower := ![(-29/6016 : ℚ), (-11/204 : ℚ), (1379/2144 : ℚ)]
          pairUpper := ![(6299/24064 : ℚ), (545/4336 : ℚ), (4309/5312 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(45533806029/156250000000 : ℚ),(2914163585857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172940670913/10000000000000 : ℚ),(86470335457/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4562849406601/10000000000000 : ℚ),(2281424703301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(756243780623/10000000000000 : ℚ),(47265236289/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4251067/10000000000000 : ℚ),(1062767/2500000000000 : ℚ)⟩, ⟨(1626735439/5000000000000 : ℚ),(3253470879/10000000000000 : ℚ)⟩, ⟨(297121161529/1000000000000 : ℚ),(2971211615291/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(125373406247/5000000000000 : ℚ),(50149362499/2000000000000 : ℚ)⟩, ⟨(33349926341/10000000000000 : ℚ),(16674963171/5000000000000 : ℚ)⟩, ⟨(5624393222733/10000000000000 : ℚ),(2812196611367/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 0 (5/8 : ℚ)
    (.cell
      { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-25725935425509/200000000000000 : ℚ)]
        slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (106294576889187/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-229289503398707/4503750000000000 : ℚ), (-275748156702729/12597500000000000 : ℚ), (-4151215905159659/6494000000000000 : ℚ)]
        pairSlope := ![(26228199757027/70371093750000 : ℚ), (20036046733193/98417968750000 : ℚ), (1522703028086253/1014687500000000 : ℚ)]
        pairLower := ![(1849/12032 : ℚ), (545/4336 : ℚ), (1089/1888 : ℚ)]
        pairUpper := ![(29/64 : ℚ), (143/472 : ℚ), (1787/2144 : ℚ)]
        anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(189161289893/2500000000000 : ℚ),(756645159573/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98420904527/500000000000 : ℚ),(1968418090541/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(63652803653/10000000000000 : ℚ),(31826401827/5000000000000 : ℚ)⟩, ⟨(7398769767/2000000000000 : ℚ),(9248462209/2500000000000 : ℚ)⟩, ⟨(2263444773343/10000000000000 : ℚ),(70732649167/312500000000 : ℚ)⟩]
        upperPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(397890806691/10000000000000 : ℚ),(99472701673/2500000000000 : ℚ)⟩, ⟨(6115463564353/10000000000000 : ℚ),(3057731782177/5000000000000 : ℚ)⟩] }
      { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-10098550447437/80000000000000 : ℚ)]
        slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (41283715266343/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-890344524396157/18015000000000000 : ℚ), (-9467818829482783/453510000000000000 : ℚ), (-104996008829368349/162350000000000000 : ℚ)]
        pairSlope := ![(10114420947383/28148437500000 : ℚ), (1091982947843707/5668875000000000 : ℚ), (1906336571624571/1268359375000000 : ℚ)]
        pairLower := ![(1849/12032 : ℚ), (545/4336 : ℚ), (1089/1888 : ℚ)]
        pairUpper := ![(29/64 : ℚ), (143/472 : ℚ), (1787/2144 : ℚ)]
        anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(360662515979/5000000000000 : ℚ),(721325031959/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(938266256053/5000000000000 : ℚ),(1876532512107/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(7245318887/1250000000000 : ℚ),(57962551097/10000000000000 : ℚ)⟩, ⟨(33349926341/10000000000000 : ℚ),(16674963171/5000000000000 : ℚ)⟩, ⟨(550504921117/2500000000000 : ℚ),(2202019684469/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(23426835291/625000000000 : ℚ),(374829364657/10000000000000 : ℚ)⟩, ⟨(1515006095731/2500000000000 : ℚ),(242400975317/400000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-29347693599/200000000000000 : ℚ), (-20098680120453/40000000000000 : ℚ), (-17/10 : ℚ), (-17662111826867/200000000000000 : ℚ)]
        slope := ![(1491553366587/200000000000000 : ℚ), (250671376745793/200000000000000 : ℚ), (27/10 : ℚ), (16776625572927/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-895418240123609/34630000000000000 : ℚ), (-177283136016733/11435000000000000 : ℚ), (-30062384819975193/44290000000000000 : ℚ)]
        pairSlope := ![(18227984619953/67636718750000 : ℚ), (60827258621331/357343750000000 : ℚ), (1075430053937697/692031250000000 : ℚ)]
        pairLower := ![(627/6016 : ℚ), (5/48 : ℚ), (1277/2144 : ℚ)]
        pairUpper := ![(4717/12032 : ℚ), (607/2168 : ℚ), (2243/2656 : ℚ)]
        anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(519473877259/10000000000000 : ℚ),(25973693863/500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4642062532329/10000000000000 : ℚ),(464206253233/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97086953547/625000000000 : ℚ),(1553391256753/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1115478567/500000000000 : ℚ),(22309571341/10000000000000 : ℚ)⟩, ⟨(22277562501/10000000000000 : ℚ),(11138781251/5000000000000 : ℚ)⟩, ⟨(308545009831/1250000000000 : ℚ),(2468360078649/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(398984245669/5000000000000 : ℚ),(797968491339/10000000000000 : ℚ)⟩, ⟨(321550667649/10000000000000 : ℚ),(6431013353/200000000000 : ℚ)⟩, ⟨(1584029467547/2500000000000 : ℚ),(6336117870189/10000000000000 : ℚ)⟩] }
      { offset := ![(-2032336381/16000000000000 : ℚ), (-40456102707073/80000000000000 : ℚ), (-7/4 : ℚ), (-6885030866963/80000000000000 : ℚ)]
        slope := ![(510987432219/80000000000000 : ℚ), (99846086961489/80000000000000 : ℚ), (11/4 : ℚ), (32353232599677/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-860897694459663/34630000000000000 : ℚ), (-336372996433757/22870000000000000 : ℚ), (-304459824139762453/442900000000000000 : ℚ)]
        pairSlope := ![(17426290460009/67636718750000 : ℚ), (229124355885561/1429375000000000 : ℚ), (21563166239441673/13840625000000000 : ℚ)]
        pairLower := ![(627/6016 : ℚ), (5/48 : ℚ), (1277/2144 : ℚ)]
        pairUpper := ![(4717/12032 : ℚ), (607/2168 : ℚ), (2243/2656 : ℚ)]
        anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(491787919067/10000000000000 : ℚ),(122946979767/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(4538458498249/10000000000000 : ℚ),(18153833993/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1470601481803/10000000000000 : ℚ),(367650370451/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(398491633/200000000000 : ℚ),(19924581651/10000000000000 : ℚ)⟩, ⟨(19895465693/10000000000000 : ℚ),(9947732847/5000000000000 : ℚ)⟩, ⟨(150326946853/625000000000 : ℚ),(2405231149649/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(23795901767/312500000000 : ℚ),(152293771309/2000000000000 : ℚ)⟩, ⟨(30172124169/1000000000000 : ℚ),(301721241691/10000000000000 : ℚ)⟩, ⟨(6282801054241/10000000000000 : ℚ),(3141400527121/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (5/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (5/8 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-20349217445803/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (91706483036547/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1151755055645667/32590000000000000 : ℚ), (491791636018049/466110000000000000 : ℚ), (-375091706563226627/374035000000000000 : ℚ)]
          pairSlope := ![(1195711830233/3978271484375 : ℚ), (1005598315416827/29131875000000000 : ℚ), (5697868727737501/2922148437500000 : ℚ)]
          pairLower := ![(791/6016 : ℚ), (-31/1084 : ℚ), (709/944 : ℚ)]
          pairUpper := ![(103/256 : ℚ), (145/944 : ℚ), (7709/8576 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(598506395463/10000000000000 : ℚ),(74813299433/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(84913410219/500000000000 : ℚ),(1698268204381/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4177778119/1000000000000 : ℚ),(41777781191/10000000000000 : ℚ)⟩, ⟨(13587123/200000000000 : ℚ),(679356151/10000000000000 : ℚ)⟩, ⟨(923316179873/2000000000000 : ℚ),(2308290449683/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(427939726419/5000000000000 : ℚ),(855879452839/10000000000000 : ℚ)⟩, ⟨(63572489893/10000000000000 : ℚ),(31786244947/5000000000000 : ℚ)⟩, ⟨(7499388249599/10000000000000 : ℚ),(585889707/781250000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-1590669495763/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (7092708004173/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-555504932396771/16295000000000000 : ℚ), (222928864791697/233055000000000000 : ℚ), (-764877527921696041/748070000000000000 : ℚ)]
          pairSlope := ![(18331027049217/63652343750000 : ℚ), (114559832058787/3641484375000000 : ℚ), (5748766156533621/2922148437500000 : ℚ)]
          pairLower := ![(791/6016 : ℚ), (-31/1084 : ℚ), (709/944 : ℚ)]
          pairUpper := ![(103/256 : ℚ), (145/944 : ℚ), (7709/8576 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113619249697/2000000000000 : ℚ),(284048124243/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1611979091857/10000000000000 : ℚ),(805989545929/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(37747553017/10000000000000 : ℚ),(18873776509/5000000000000 : ℚ)⟩, ⟨(568740469/10000000000000 : ℚ),(56874047/1000000000000 : ℚ)⟩, ⟨(284435749299/625000000000 : ℚ),(910194397757/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(817791257239/10000000000000 : ℚ),(20444781431/250000000000 : ℚ)⟩, ⟨(57888063533/10000000000000 : ℚ),(28944031767/5000000000000 : ℚ)⟩, ⟨(3729765315549/5000000000000 : ℚ),(7459530631099/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-30728491451961/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (118877500990863/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-117537527028649/1646500000000000 : ℚ), (491791636018049/466110000000000000 : ℚ), (-104480785885981/73437500000000 : ℚ)]
          pairSlope := ![(6883375093857/16079101562500 : ℚ), (1005598315416827/29131875000000000 : ℚ), (177918285885981/73437500000000 : ℚ)]
          pairLower := ![(2347/12032 : ℚ), (-31/1084 : ℚ), (1653/1888 : ℚ)]
          pairUpper := ![(15/32 : ℚ), (145/944 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18075583207/200000000000 : ℚ),(903779160351/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1100717601767/5000000000000 : ℚ),(440287040707/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(121191795331/10000000000000 : ℚ),(30297948833/2500000000000 : ℚ)⟩, ⟨(13587123/200000000000 : ℚ),(679356151/10000000000000 : ℚ)⟩, ⟨(174610895811/250000000000 : ℚ),(6984435832441/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(63572489893/10000000000000 : ℚ),(31786244947/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-12102028726379/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (46322971308053/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2291586475895029/32930000000000000 : ℚ), (222928864791697/233055000000000000 : ℚ), (-53605264150779/36718750000000 : ℚ)]
          pairSlope := ![(13313767726861/32158203125000 : ℚ), (114559832058787/3641484375000000 : ℚ), (90324014150779/36718750000000 : ℚ)]
          pairLower := ![(2347/12032 : ℚ), (-31/1084 : ℚ), (1653/1888 : ℚ)]
          pairUpper := ![(15/32 : ℚ), (145/944 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(864430623311/10000000000000 : ℚ),(54026913957/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2105589604911/10000000000000 : ℚ),(131599350307/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(55840845677/5000000000000 : ℚ),(22336338271/2000000000000 : ℚ)⟩, ⟨(568740469/10000000000000 : ℚ),(56874047/1000000000000 : ℚ)⟩, ⟨(6938169011837/10000000000000 : ℚ),(3469084505919/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(57888063533/10000000000000 : ℚ),(28944031767/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-41149684517799/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (142873806201273/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6831618931503757/59210000000000000 : ℚ), (-275748156702729/12597500000000000 : ℚ), (-89185044031942077/81175000000000000 : ℚ)]
          pairSlope := ![(31409929645633/57822265625000 : ℚ), (20036046733193/98417968750000 : ℚ), (5228378495298543/2536718750000000 : ℚ)]
          pairLower := ![(6299/24064 : ℚ), (545/4336 : ℚ), (2977/3776 : ℚ)]
          pairUpper := ![(65/128 : ℚ), (143/472 : ℚ), (3931/4288 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1210284838757/10000000000000 : ℚ),(605142419379/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2645811225949/10000000000000 : ℚ),(52916224519/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(67031700991/2500000000000 : ℚ),(53625360793/2000000000000 : ℚ)⟩, ⟨(7398769767/2000000000000 : ℚ),(9248462209/2500000000000 : ℚ)⟩, ⟨(657849433993/1250000000000 : ℚ),(1052559094389/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(802359777421/5000000000000 : ℚ),(1604719554843/10000000000000 : ℚ)⟩, ⟨(397890806691/10000000000000 : ℚ),(99472701673/2500000000000 : ℚ)⟩, ⟨(3954033328003/5000000000000 : ℚ),(7908066656007/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-3258832667543/16000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (55975498831043/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6707254393640189/59210000000000000 : ℚ), (-9467818829482783/453510000000000000 : ℚ), (-45540413183802833/40587500000000000 : ℚ)]
          pairSlope := ![(15281018205663/28911132812500 : ℚ), (1091982947843707/5668875000000000 : ℚ), (2641755899452447/1268359375000000 : ℚ)]
          pairLower := ![(6299/24064 : ℚ), (545/4336 : ℚ), (2977/3776 : ℚ)]
          pairUpper := ![(65/128 : ℚ), (143/472 : ℚ), (3931/4288 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232773761967/2000000000000 : ℚ),(290967202459/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(636085213989/2500000000000 : ℚ),(2544340855957/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(125373406247/5000000000000 : ℚ),(50149362499/2000000000000 : ℚ)⟩, ⟨(33349926341/10000000000000 : ℚ),(16674963171/5000000000000 : ℚ)⟩, ⟨(5200604588289/10000000000000 : ℚ),(520060458829/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(155125900021/1000000000000 : ℚ),(1551259000211/10000000000000 : ℚ)⟩, ⟨(23426835291/625000000000 : ℚ),(374829364657/10000000000000 : ℚ)⟩, ⟨(1574754036697/2000000000000 : ℚ),(3936885091743/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-54073424103747/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (169682721050673/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10049257945981811/59365000000000000 : ℚ), (-275748156702729/12597500000000000 : ℚ), (-45668860737663/31210937500000 : ℚ)]
          pairSlope := ![(9811435198941/14493408203125 : ℚ), (20036046733193/98417968750000 : ℚ), (76879798237663/31210937500000 : ℚ)]
          pairLower := ![(15199/48128 : ℚ), (545/4336 : ℚ), (6753/7552 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (143/472 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1590394826579/10000000000000 : ℚ),(79519741329/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3142272612049/10000000000000 : ℚ),(62845452241/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(445068072897/10000000000000 : ℚ),(222534036449/5000000000000 : ℚ)⟩, ⟨(7398769767/2000000000000 : ℚ),(9248462209/2500000000000 : ℚ)⟩, ⟨(1478781028897/2000000000000 : ℚ),(3696952572243/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩, ⟨(397890806691/10000000000000 : ℚ),(99472701673/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-21520187193313/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (66815865076719/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-9930818053179211/59365000000000000 : ℚ), (-9467818829482783/453510000000000000 : ℚ), (-23442514243629/15605468750000 : ℚ)]
          pairSlope := ![(9605482323416/14493408203125 : ℚ), (1091982947843707/5668875000000000 : ℚ), (39047982993629/15605468750000 : ℚ)]
          pairLower := ![(15199/48128 : ℚ), (545/4336 : ℚ), (6753/7552 : ℚ)]
          pairUpper := ![(9/16 : ℚ), (143/472 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(384289057023/2500000000000 : ℚ),(1537156228093/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1518542388107/5000000000000 : ℚ),(607416955243/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(420143163497/10000000000000 : ℚ),(210071581749/5000000000000 : ℚ)⟩, ⟨(33349926341/10000000000000 : ℚ),(16674963171/5000000000000 : ℚ)⟩, ⟨(294107164763/400000000000 : ℚ),(1838169779769/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩, ⟨(23426835291/625000000000 : ℚ),(374829364657/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-1/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (-1/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-12504088787683/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (67489483122189/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-185333132104487/12190000000000000 : ℚ), (1123485952354057/1049032500000000000 : ℚ), (-410873638718834949/400010000000000000 : ℚ)]
          pairSlope := ![(2250802178397/11904296875000 : ℚ), (342763910352907/16391132812500000 : ℚ), (3090555465726033/1562539062500000 : ℚ)]
          pairLower := ![(1057/12032 : ℚ), (-97/2308 : ℚ), (817/1072 : ℚ)]
          pairUpper := ![(15199/48128 : ℚ), (545/4336 : ℚ), (42369/46976 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(367767317283/10000000000000 : ℚ),(91941829321/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1249805243003/10000000000000 : ℚ),(312451310751/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7031700219/5000000000000 : ℚ),(14063400439/10000000000000 : ℚ)⟩, ⟨(1921086899/10000000000000 : ℚ),(19210869/100000000000 : ℚ)⟩, ⟨(2401284604789/5000000000000 : ℚ),(4802569209579/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(445068072897/10000000000000 : ℚ),(222534036449/5000000000000 : ℚ)⟩, ⟨(7398769767/2000000000000 : ℚ),(9248462209/2500000000000 : ℚ)⟩, ⟨(945964631239/1250000000000 : ℚ),(7567717049913/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-968651828457/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (25864349639557/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-529030249313359/36570000000000000 : ℚ), (4022258126577551/4196130000000000000 : ℚ), (-4610080374337892057/4400110000000000000 : ℚ)]
          pairSlope := ![(1277428890277/7142578125000 : ℚ), (4958456924254961/262258125000000000 : ℚ), (68627396747028531/34375859375000000 : ℚ)]
          pairLower := ![(1057/12032 : ℚ), (-97/2308 : ℚ), (817/1072 : ℚ)]
          pairUpper := ![(15199/48128 : ℚ), (545/4336 : ℚ), (42369/46976 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34594708159/1000000000000 : ℚ),(345947081591/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1175652256343/10000000000000 : ℚ),(146956532043/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3113273033/2500000000000 : ℚ),(12453092133/10000000000000 : ℚ)⟩, ⟨(819773379/5000000000000 : ℚ),(1639546759/10000000000000 : ℚ)⟩, ⟨(236889057519/500000000000 : ℚ),(4737781150381/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(420143163497/10000000000000 : ℚ),(210071581749/5000000000000 : ℚ)⟩, ⟨(33349926341/10000000000000 : ℚ),(16674963171/5000000000000 : ℚ)⟩, ⟨(7528760724459/10000000000000 : ℚ),(376438036223/500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-18977787040747/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (87764909833107/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-118029772947083/3394375000000000 : ℚ), (1123485952354057/1049032500000000000 : ℚ), (-560424013331/390625000000 : ℚ)]
          pairSlope := ![(29527390783747/106074218750000 : ℚ), (342763910352907/16391132812500000 : ℚ), (951049013331/390625000000 : ℚ)]
          pairLower := ![(3469/24064 : ℚ), (-97/2308 : ℚ), (1889/2144 : ℚ)]
          pairUpper := ![(2225/6016 : ℚ), (545/4336 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(558170207079/10000000000000 : ℚ),(13954255177/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81263805401/500000000000 : ℚ),(1625276108021/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5356221131/1000000000000 : ℚ),(53562211311/10000000000000 : ℚ)⟩, ⟨(1921086899/10000000000000 : ℚ),(19210869/100000000000 : ℚ)⟩, ⟨(7104268675827/10000000000000 : ℚ),(1776067168957/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(681804568411/10000000000000 : ℚ),(170451142103/2500000000000 : ℚ)⟩, ⟨(7398769767/2000000000000 : ℚ),(9248462209/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-7407755891491/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (6779096290461/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-22721569758807/678875000000000 : ℚ), (4022258126577551/4196130000000000000 : ℚ), (-117330580789933/79687500000000 : ℚ)]
          pairSlope := ![(28205038775201/106074218750000 : ℚ), (4958456924254961/262258125000000000 : ℚ), (197018080789933/79687500000000 : ℚ)]
          pairLower := ![(3469/24064 : ℚ), (-97/2308 : ℚ), (1889/2144 : ℚ)]
          pairUpper := ![(2225/6016 : ℚ), (545/4336 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(529125420819/10000000000000 : ℚ),(26456271041/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1540703702377/10000000000000 : ℚ),(770351851189/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(12154590489/2500000000000 : ℚ),(48618361957/10000000000000 : ℚ)⟩, ⟨(819773379/5000000000000 : ℚ),(1639546759/10000000000000 : ℚ)⟩, ⟨(705943163/1000000000 : ℚ),(7059431630001/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(648725569939/10000000000000 : ℚ),(32436278497/500000000000 : ℚ)⟩, ⟨(33349926341/10000000000000 : ℚ),(16674963171/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-175768007044333/200000000000000 : ℚ), (-17/10 : ℚ), (-8538193398663/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (71286986339451/40000000000000 : ℚ), (27/10 : ℚ), (2123123415687/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1214640288105683/219770000000000000 : ℚ), (464432655774939/395965000000000000 : ℚ), (-1111819215489095151/1063238000000000000 : ℚ)]
          pairSlope := ![(13948260426727/107309570312500 : ℚ), (731047806089793/49495625000000000 : ℚ), (41523724272152667/20766367187500000 : ℚ)]
          pairLower := ![(133/3008 : ℚ), (-11/204 : ℚ), (4517/5872 : ℚ)]
          pairUpper := ![(26233/96256 : ℚ), (1055/9232 : ℚ), (9621/10624 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(646205908251/1250000000000 : ℚ),(5169647266009/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(251123335253/10000000000000 : ℚ),(125561667627/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(3300323441641/5000000000000 : ℚ),(6600646883283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(491463753631/5000000000000 : ℚ),(982927507263/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(550794117/2500000000000 : ℚ),(2203176469/10000000000000 : ℚ)⟩, ⟨(3764946401/10000000000000 : ℚ),(1882473201/5000000000000 : ℚ)⟩, ⟨(2462311096171/5000000000000 : ℚ),(4924622192343/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(298974674909/10000000000000 : ℚ),(29897467491/1000000000000 : ℚ)⟩, ⟨(1430385163/500000000000 : ℚ),(28607703261/10000000000000 : ℚ)⟩, ⟨(1912743878609/2500000000000 : ℚ),(7650975514437/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-71496151912357/80000000000000 : ℚ), (-7/4 : ℚ), (-3283850562199/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (143450775764263/80000000000000 : ℚ), (11/4 : ℚ), (20198189799887/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-57145394431993/10988500000000000 : ℚ), (826695371593923/791930000000000000 : ℚ), (-2836097943686123227/2658095000000000000 : ℚ)]
          pairSlope := ![(2615779962211/21461914062500 : ℚ), (659572860589479/49495625000000000 : ℚ), (20962400256514213/10383183593750000 : ℚ)]
          pairLower := ![(133/3008 : ℚ), (-11/204 : ℚ), (4517/5872 : ℚ)]
          pairUpper := ![(26233/96256 : ℚ), (1055/9232 : ℚ), (9621/10624 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(2553433996869/5000000000000 : ℚ),(5106867993739/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234560754441/10000000000000 : ℚ),(117280377221/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(3260244903733/5000000000000 : ℚ),(6520489807467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(459049768179/5000000000000 : ℚ),(918099536359/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1885072139/10000000000000 : ℚ),(94253607/500000000000 : ℚ)⟩, ⟨(1626735439/5000000000000 : ℚ),(3253470879/10000000000000 : ℚ)⟩, ⟨(4860445973197/10000000000000 : ℚ),(2430222986599/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(70039884051/2500000000000 : ℚ),(56031907241/2000000000000 : ℚ)⟩, ⟨(5133467551/2000000000000 : ℚ),(6416834439/2500000000000 : ℚ)⟩, ⟨(7613133049329/10000000000000 : ℚ),(761313304933/1000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-277666041195021/200000000000000 : ℚ), (-17/10 : ℚ), (-13019041625687/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (475350508170819/200000000000000 : ℚ), (27/10 : ℚ), (69226376436783/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-37960085009209/2277500000000000 : ℚ), (464432655774939/395965000000000000 : ℚ), (-610766077245463/423437500000000 : ℚ)]
          pairSlope := ![(6991023338129/35585937500000 : ℚ), (731047806089793/49495625000000000 : ℚ), (1034203577245463/423437500000000 : ℚ)]
          pairLower := ![(561/6016 : ℚ), (-11/204 : ℚ), (10389/11744 : ℚ)]
          pairUpper := ![(3855/12032 : ℚ), (1055/9232 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(382912988989/10000000000000 : ℚ),(38291298899/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(2200696797087/2500000000000 : ℚ),(8802787188349/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(640984967007/5000000000000 : ℚ),(256393986803/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(16522227237/10000000000000 : ℚ),(8261113619/5000000000000 : ℚ)⟩, ⟨(3764946401/10000000000000 : ℚ),(1882473201/5000000000000 : ℚ)⟩, ⟨(718200660151/1000000000000 : ℚ),(7182006601511/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(231378879729/5000000000000 : ℚ),(462757759459/10000000000000 : ℚ)⟩, ⟨(1430385163/500000000000 : ℚ),(28607703261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-113905073719357/80000000000000 : ℚ), (-7/4 : ℚ), (-5046488026213/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (192936353439797/80000000000000 : ℚ), (11/4 : ℚ), (26549823211461/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-28928146271727/1822000000000000 : ℚ), (826695371593923/791930000000000000 : ℚ), (-313436711066169/211718750000000 : ℚ)]
          pairSlope := ![(6618908309249/35585937500000 : ℚ), (659572860589479/49495625000000000 : ℚ), (525155461066169/211718750000000 : ℚ)]
          pairLower := ![(561/6016 : ℚ), (-11/204 : ℚ), (10389/11744 : ℚ)]
          pairUpper := ![(3855/12032 : ℚ), (1055/9232 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180231715221/5000000000000 : ℚ),(360463430443/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(8769834247263/10000000000000 : ℚ),(274057320227/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48272405839/400000000000 : ℚ),(150851268247/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3668523887/2500000000000 : ℚ),(14674095549/10000000000000 : ℚ)⟩, ⟨(1626735439/5000000000000 : ℚ),(3253470879/10000000000000 : ℚ)⟩, ⟨(1427623475677/2000000000000 : ℚ),(3569058689193/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(437157604649/10000000000000 : ℚ),(8743152093/200000000000 : ℚ)⟩, ⟨(5133467551/2000000000000 : ℚ),(6416834439/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.cell
      { offset := ![(-29347693599/200000000000000 : ℚ), (-239951688093347/200000000000000 : ℚ), (-17/10 : ℚ), (-34668985787203/200000000000000 : ℚ)]
        slope := ![(1491553366587/200000000000000 : ℚ), (433606815189819/200000000000000 : ℚ), (27/10 : ℚ), (5130411328557/8000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-10882739940909911/123390000000000000 : ℚ), (-17973469217403623/1036432500000000000 : ℚ), (-56816137851561/45156250000000 : ℚ)]
        pairSlope := ![(28411296006323/60249023437500 : ℚ), (45806612512614763/259108125000000000 : ℚ), (101972387851561/45156250000000 : ℚ)]
        pairLower := ![(10813/48128 : ℚ), (1055/9232 : ℚ), (3421/4288 : ℚ)]
        pairUpper := ![(1447/3008 : ℚ), (607/2168 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1019676052563/10000000000000 : ℚ),(254919013141/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(501859739803/625000000000 : ℚ),(8029755836849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2375190429887/10000000000000 : ℚ),(37112350467/156250000000 : ℚ)⟩]
        lowerPowers := ![⟨(22186595307/1250000000000 : ℚ),(177492762457/10000000000000 : ℚ)⟩, ⟨(1430385163/500000000000 : ℚ),(28607703261/10000000000000 : ℚ)⟩, ⟨(21736288743/40000000000 : ℚ),(5434072185751/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(693242040937/5000000000000 : ℚ),(2218374531/16000000000 : ℚ)⟩, ⟨(321550667649/10000000000000 : ℚ),(6431013353/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2032336381/16000000000000 : ℚ), (-19633605098427/16000000000000 : ℚ), (-7/4 : ℚ), (-13684484588163/80000000000000 : ℚ)]
        slope := ![(510987432219/80000000000000 : ℚ), (35103639337877/16000000000000 : ℚ), (11/4 : ℚ), (50090954201981/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-10639719610025989/123390000000000000 : ℚ), (-68284206189017987/4145730000000000000 : ℚ), (-8726868370337/6773437500000 : ℚ)]
        pairSlope := ![(27540736454773/60249023437500 : ℚ), (8633144159320829/51821625000000000 : ℚ), (15500305870337/6773437500000 : ℚ)]
        pairLower := ![(10813/48128 : ℚ), (1055/9232 : ℚ), (3421/4288 : ℚ)]
        pairUpper := ![(1447/3008 : ℚ), (607/2168 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(977463184867/10000000000000 : ℚ),(244365796217/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(7978099849517/10000000000000 : ℚ),(3989049924759/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(455372310927/2000000000000 : ℚ),(569215388659/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(82362225377/5000000000000 : ℚ),(32944890151/2000000000000 : ℚ)⟩, ⟨(5133467551/2000000000000 : ℚ),(6416834439/2500000000000 : ℚ)⟩, ⟨(5373043023779/10000000000000 : ℚ),(268652151189/500000000000 : ℚ)⟩]
        upperPowers := ![⟨(167083835359/1250000000000 : ℚ),(1336670682873/10000000000000 : ℚ)⟩, ⟨(30172124169/1000000000000 : ℚ),(301721241691/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-197891839006781/200000000000000 : ℚ), (-17/10 : ℚ), (-24275233394241/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (384059635326297/200000000000000 : ℚ), (27/10 : ℚ), (102480103247121/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-34679109669049/641687500000000 : ℚ), (-169751482965153/11522500000000000 : ℚ), (-655883988482622799/577025000000000000 : ℚ)]
          pairSlope := ![(8678792649767/25065917968750 : ℚ), (234504965229699/1440312500000000 : ℚ), (18969172655607503/9016015625000000 : ℚ)]
          pairLower := ![(2257/12032 : ℚ), (5/48 : ℚ), (18881/23488 : ℚ)]
          pairUpper := ![(19295/48128 : ℚ), (1249/4616 : ℚ), (4899/5312 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1136786759/1953125000 : ℚ),(5820348206081/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71397745277/1000000000000 : ℚ),(713977452771/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(1422443093801/2000000000000 : ℚ),(3556107734503/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1897779689761/10000000000000 : ℚ),(948889844881/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(872394811/80000000000 : ℚ),(6815584461/625000000000 : ℚ)⟩, ⟨(22277562501/10000000000000 : ℚ),(11138781251/5000000000000 : ℚ)⟩, ⟨(5546042276531/10000000000000 : ℚ),(1386510569133/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(847670002419/10000000000000 : ℚ),(42383500121/500000000000 : ℚ)⟩, ⟨(293224951559/10000000000000 : ℚ),(7330623789/250000000000 : ℚ)⟩, ⟨(8036987768223/10000000000000 : ℚ),(251155867757/312500000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-80672256741563/80000000000000 : ℚ), (-7/4 : ℚ), (-9518849665091/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (154908336163801/80000000000000 : ℚ), (11/4 : ℚ), (39759453874679/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1343922556813547/25667500000000000 : ℚ), (-643334591312629/46090000000000000 : ℚ), (-268093156044977557/230810000000000000 : ℚ)]
          pairSlope := ![(33346818968931/100263671875000 : ℚ), (88203935123553/576125000000000 : ℚ), (3836108597287937/1803203125000000 : ℚ)]
          pairLower := ![(2257/12032 : ℚ), (5/48 : ℚ), (18881/23488 : ℚ)]
          pairUpper := ![(19295/48128 : ℚ), (1249/4616 : ℚ), (4899/5312 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(5762304052967/10000000000000 : ℚ),(720288006621/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(679917833219/10000000000000 : ℚ),(33995891661/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1408257601489/2000000000000 : ℚ),(3520644003723/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(903623951697/5000000000000 : ℚ),(361449580679/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(100295806167/10000000000000 : ℚ),(12536975771/1250000000000 : ℚ)⟩, ⟨(19895465693/10000000000000 : ℚ),(9947732847/5000000000000 : ℚ)⟩, ⟨(171432100007/312500000000 : ℚ),(219433088009/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(40490129637/500000000000 : ℚ),(809802592741/10000000000000 : ℚ)⟩, ⟨(68668215877/2500000000000 : ℚ),(274672863509/10000000000000 : ℚ)⟩, ⟨(2001132220641/2500000000000 : ℚ),(1600905776513/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-287237890530729/200000000000000 : ℚ), (-17/10 : ℚ), (-6221816614151/40000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (485603106114231/200000000000000 : ℚ), (27/10 : ℚ), (119802435865479/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21030229106381/264531250000000 : ℚ), (-169751482965153/11522500000000000 : ℚ), (-532725967681929/359921875000000 : ℚ)]
          pairSlope := ![(42509615477237/99199218750000 : ℚ), (234504965229699/1440312500000000 : ℚ), (892647842681929/359921875000000 : ℚ)]
          pairLower := ![(5517/24064 : ℚ), (5/48 : ℚ), (42369/46976 : ℚ)]
          pairUpper := ![(2649/6016 : ℚ), (1249/4616 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(914973031491/10000000000000 : ℚ),(228743257873/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(4496325056613/5000000000000 : ℚ),(8992650113227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1109281813569/5000000000000 : ℚ),(2218563627139/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(23432302143/1250000000000 : ℚ),(37491683429/2000000000000 : ℚ)⟩, ⟨(22277562501/10000000000000 : ℚ),(11138781251/5000000000000 : ℚ)⟩, ⟨(945964631239/1250000000000 : ℚ),(7567717049913/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(218383664183/2000000000000 : ℚ),(272979580229/2500000000000 : ℚ)⟩, ⟨(293224951559/10000000000000 : ℚ),(7330623789/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-117905646248093/80000000000000 : ℚ), (-7/4 : ℚ), (-12254713135081/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (197221443323201/80000000000000 : ℚ), (11/4 : ℚ), (46694033399871/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-65612735809057/846500000000000 : ℚ), (-643334591312629/46090000000000000 : ℚ), (-27351146956159/17996093750000 : ℚ)]
          pairSlope := ![(13690992328687/33066406250000 : ℚ), (88203935123553/576125000000000 : ℚ), (45347240706159/17996093750000 : ℚ)]
          pairLower := ![(5517/24064 : ℚ), (5/48 : ℚ), (42369/46976 : ℚ)]
          pairUpper := ![(2649/6016 : ℚ), (1249/4616 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109417081563/1250000000000 : ℚ),(175067330501/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1792922212029/2000000000000 : ℚ),(4482305530073/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(212245606363/1000000000000 : ℚ),(2122456063631/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(43537322067/2500000000000 : ℚ),(174149288269/10000000000000 : ℚ)⟩, ⟨(19895465693/10000000000000 : ℚ),(9947732847/5000000000000 : ℚ)⟩, ⟨(7528760724459/10000000000000 : ℚ),(376438036223/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1048042415631/10000000000000 : ℚ),(65502650977/625000000000 : ℚ)⟩, ⟨(68668215877/2500000000000 : ℚ),(274672863509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 3 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1,-1/4,1/2] : Fin 4 → ℝ) i) ((![3/4,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/2,1,-1/4,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![3/4,1,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,1,-1/4,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![3/4,1,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace2Part012
end

section
namespace HlawkaHalfMinSixRelativeFace2Part015
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 3 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 2 (-1/16 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (15/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (15/16 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 2 (1/32 : ℚ)
    (.cell
      { offset := ![(-4516406177/200000000000000 : ℚ), (-18635456080571/40000000000000 : ℚ), (-17/10 : ℚ), (-5061936650779/200000000000000 : ℚ)]
        slope := ![(-459079398603/200000000000000 : ℚ), (47804146382943/40000000000000 : ℚ), (27/10 : ℚ), (7638151867767/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-3197840548117/1555400000000000 : ℚ), (-387177108975971/73910000000000000 : ℚ), (-1501151926582527627/1872992500000000000 : ℚ)]
        pairSlope := ![(5393254137363/75947265625000 : ℚ), (91536087534089/1154843750000000 : ℚ), (49923533670442517/29265507812500000 : ℚ)]
        pairLower := ![(723/24064 : ℚ), (305/3824 : ℚ), (2781/4192 : ℚ)]
        pairUpper := ![(9223/48128 : ℚ), (59/352 : ℚ), (24995/29056 : ℚ)]
        anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(2740508247141/10000000000000 : ℚ),(1370254123571/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(148880489727/10000000000000 : ℚ),(581564413/39062500000 : ℚ)⟩]
        anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(138322182821/312500000000 : ℚ),(4426309850273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(176809071013/2500000000000 : ℚ),(707236284053/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(776211891/10000000000000 : ℚ),(194052973/2500000000000 : ℚ)⟩, ⟨(5417280019/5000000000000 : ℚ),(10834560039/10000000000000 : ℚ)⟩, ⟨(3302214120923/10000000000000 : ℚ),(825553530231/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(1444078749/125000000000 : ℚ),(115526299921/10000000000000 : ℚ)⟩, ⟨(1005877869/125000000000 : ℚ),(80470229521/10000000000000 : ℚ)⟩, ⟨(1331977056561/2000000000000 : ℚ),(3329942641403/5000000000000 : ℚ)⟩] }
      { offset := ![(-1510543073/80000000000000 : ℚ), (-37458347484723/80000000000000 : ℚ), (-7/4 : ℚ), (-1928099700321/80000000000000 : ℚ)]
        slope := ![(-151917472531/80000000000000 : ℚ), (3802891627469/3200000000000 : ℚ), (11/4 : ℚ), (14392985146331/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-147797704396957/77770000000000000 : ℚ), (-359192558505051/73910000000000000 : ℚ), (-3049044144745946199/3745985000000000000 : ℚ)]
        pairSlope := ![(2484302465549/37973632812500 : ℚ), (84190663337583/1154843750000000 : ℚ), (12544527460427003/7316376953125000 : ℚ)]
        pairLower := ![(723/24064 : ℚ), (305/3824 : ℚ), (2781/4192 : ℚ)]
        pairUpper := ![(9223/48128 : ℚ), (59/352 : ℚ), (24995/29056 : ℚ)]
        anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(2675596248907/10000000000000 : ℚ),(668899062227/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34430351791/2500000000000 : ℚ),(27544281433/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(4321467758487/10000000000000 : ℚ),(540183469811/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16355664939/250000000000 : ℚ),(654226597561/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(65143159/1000000000000 : ℚ),(651431591/10000000000000 : ℚ)⟩, ⟨(4773867739/5000000000000 : ℚ),(9547735479/10000000000000 : ℚ)⟩, ⟨(3235148466233/10000000000000 : ℚ),(1617574233117/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(26591607531/2500000000000 : ℚ),(850931441/80000000000 : ℚ)⟩, ⟨(18398851583/2500000000000 : ℚ),(73595406333/10000000000000 : ℚ)⟩, ⟨(1321988294877/2000000000000 : ℚ),(3304970737193/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-348346939337/200000000000000 : ℚ), (-108161076590741/200000000000000 : ℚ), (-17/10 : ℚ), (-11295397706019/200000000000000 : ℚ)]
        slope := ![(7081688365533/200000000000000 : ℚ), (262549380647889/200000000000000 : ℚ), (27/10 : ℚ), (63304943461929/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-309149525594597/18557500000000000 : ℚ), (-12693863830043141/568602500000000000 : ℚ), (-1491205543460112939/1719085000000000000 : ℚ)]
        pairSlope := ![(12295238716391/72490234375000 : ℚ), (13043232343634141/71075312500000000 : ℚ), (96041416479610551/53721406250000000 : ℚ)]
        pairLower := ![(5565/48128 : ℚ), (1231/7648 : ℚ), (5811/8384 : ℚ)]
        pairUpper := ![(3247/12032 : ℚ), (677/2728 : ℚ), (6347/7264 : ℚ)]
        anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(159060406751/500000000000 : ℚ),(3181208135021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(332217579587/10000000000000 : ℚ),(83054394897/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(4862025567553/10000000000000 : ℚ),(2431012783777/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1172313767813/10000000000000 : ℚ),(586156883907/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(14765625879/5000000000000 : ℚ),(29531251759/10000000000000 : ℚ)⟩, ⟨(9016281903/1250000000000 : ℚ),(2885210209/400000000000 : ℚ)⟩, ⟨(464589027601/1250000000000 : ℚ),(3716712220809/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(291132075511/10000000000000 : ℚ),(36391509439/1250000000000 : ℚ)⟩, ⟨(232171879583/10000000000000 : ℚ),(7255371237/312500000000 : ℚ)⟩, ⟨(6946406422631/10000000000000 : ℚ),(868300802829/1250000000000 : ℚ)⟩] }
      { offset := ![(-126270127561/80000000000000 : ℚ), (-8720449230351/16000000000000 : ℚ), (-7/4 : ℚ), (-4366863156121/80000000000000 : ℚ)]
        slope := ![(2539833422621/80000000000000 : ℚ), (104719765597689/80000000000000 : ℚ), (11/4 : ℚ), (24215056319641/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1173111122217761/74230000000000000 : ℚ), (-48290210168601421/2274410000000000000 : ℚ), (-1516521132912256467/1719085000000000000 : ℚ)]
        pairSlope := ![(5784869814889/36245117187500 : ℚ), (12282708043998139/71075312500000000 : ℚ), (24164906054294139/13430351562500000 : ℚ)]
        pairLower := ![(5565/48128 : ℚ), (1231/7648 : ℚ), (5811/8384 : ℚ)]
        pairUpper := ![(3247/12032 : ℚ), (677/2728 : ℚ), (6347/7264 : ℚ)]
        anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(622889230739/2000000000000 : ℚ),(97326442303/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4873731201/156250000000 : ℚ),(62383759373/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(4759989345349/10000000000000 : ℚ),(95199786907/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(220136875633/2000000000000 : ℚ),(550342189083/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(13255778181/5000000000000 : ℚ),(26511556363/10000000000000 : ℚ)⟩, ⟨(65834414509/10000000000000 : ℚ),(6583441451/1000000000000 : ℚ)⟩, ⟨(729842100241/2000000000000 : ℚ),(1824605250603/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(34084528667/1250000000000 : ℚ),(272676229337/10000000000000 : ℚ)⟩, ⟨(21654433787/1000000000000 : ℚ),(216544337871/10000000000000 : ℚ)⟩, ⟨(6899693879393/10000000000000 : ℚ),(3449846939697/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (29/32 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 0 (29/32 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (1/32 : ℚ)
    (.cell
      { offset := ![(-4516406177/200000000000000 : ℚ), (-9426279787539/8000000000000 : ℚ), (-17/10 : ℚ), (-9342143549273/200000000000000 : ℚ)]
        slope := ![(-459079398603/200000000000000 : ℚ), (428704078769937/200000000000000 : ℚ), (27/10 : ℚ), (56172211201521/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-820822204000333/72305000000000000 : ℚ), (-2295524821166119/415110000000000000 : ℚ), (-293030913376993/220468750000000 : ℚ)]
        pairSlope := ![(9738055955159/70610351562500 : ℚ), (21015311765063/259443750000000 : ℚ), (513499663376993/220468750000000 : ℚ)]
        pairLower := ![(9131/96256 : ℚ), (1865/22384 : ℚ), (6973/8384 : ℚ)]
        pairUpper := ![(2949/12032 : ℚ), (59/352 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(6931088079071/10000000000000 : ℚ),(216596502471/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(137384463959/5000000000000 : ℚ),(274768927919/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(1587792884333/2000000000000 : ℚ),(3969482210833/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1040226133361/10000000000000 : ℚ),(520113066681/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(865195879/500000000000 : ℚ),(17303917581/10000000000000 : ℚ)⟩, ⟨(1218992617/1000000000000 : ℚ),(12189926171/10000000000000 : ℚ)⟩, ⟨(1520038810349/2500000000000 : ℚ),(6080155241397/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(224496597477/10000000000000 : ℚ),(112248298739/5000000000000 : ℚ)⟩, ⟨(1005877869/125000000000 : ℚ),(80470229521/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-1510543073/80000000000000 : ℚ), (-96378759378213/80000000000000 : ℚ), (-7/4 : ℚ), (-3599048074941/80000000000000 : ℚ)]
        slope := ![(-151917472531/80000000000000 : ℚ), (173475606525397/80000000000000 : ℚ), (11/4 : ℚ), (21411270294997/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-77391510017763/7230500000000000 : ℚ), (-355169391911981/69185000000000000 : ℚ), (-452313469763/332031250000 : ℚ)]
        pairSlope := ![(9112071403973/70610351562500 : ℚ), (322295976843907/4324062500000000 : ℚ), (784344719763/332031250000 : ℚ)]
        pairLower := ![(9131/96256 : ℚ), (1865/22384 : ℚ), (6973/8384 : ℚ)]
        pairUpper := ![(2949/12032 : ℚ), (59/352 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(3442098549221/5000000000000 : ℚ),(6884197098443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(128537431247/5000000000000 : ℚ),(51414972499/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(7885254842063/10000000000000 : ℚ),(492828427629/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(973239558863/10000000000000 : ℚ),(60827472429/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(480672179/312500000000 : ℚ),(15381509729/10000000000000 : ℚ)⟩, ⟨(10765597343/10000000000000 : ℚ),(336424917/312500000000 : ℚ)⟩, ⟨(6024390122727/10000000000000 : ℚ),(753048765341/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(209255369387/10000000000000 : ℚ),(52313842347/2500000000000 : ℚ)⟩, ⟨(18398851583/2500000000000 : ℚ),(73595406333/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-17329829100967/200000000000000 : ℚ)]
        slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (82886005538649/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-9759230523231621/276110000000000000 : ℚ), (-14679367585041379/640900500000000000 : ℚ), (-273501695585359/201015625000000 : ℚ)]
        pairSlope := ![(17109516116647/67409667968750 : ℚ), (74443964254470503/400562812500000000 : ℚ), (474517320585359/201015625000000 : ℚ)]
        pairLower := ![(33637/192512 : ℚ), (7351/44768 : ℚ), (14195/16768 : ℚ)]
        pairUpper := ![(957/3008 : ℚ), (677/2728 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(509700855909/10000000000000 : ℚ),(50970085591/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1534926028493/10000000000000 : ℚ),(767463014247/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(18005306091/2000000000000 : ℚ),(11253316307/1250000000000 : ℚ)⟩, ⟨(38062085033/5000000000000 : ℚ),(76124170067/10000000000000 : ℚ)⟩, ⟨(637773037721/1000000000000 : ℚ),(6377730377211/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(14189337133/312500000000 : ℚ),(454058788257/10000000000000 : ℚ)⟩, ⟨(232171879583/10000000000000 : ℚ),(7255371237/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-1350625017411/16000000000000 : ℚ)]
        slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (31957406513307/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-9369818907643981/276110000000000000 : ℚ), (-279323538158413837/12818010000000000000 : ℚ), (-7010790894571/5025390625000 : ℚ)]
        pairSlope := ![(8137640924032/33704833984375 : ℚ), (70125401721623941/400562812500000000 : ℚ), (12036181519571/5025390625000 : ℚ)]
        pairLower := ![(33637/192512 : ℚ), (7351/44768 : ℚ), (14195/16768 : ℚ)]
        pairUpper := ![(957/3008 : ℚ), (677/2728 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(96473215529/2000000000000 : ℚ),(241183038823/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181576173371/1250000000000 : ℚ),(1452609386969/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(10313320129/1250000000000 : ℚ),(82506561033/10000000000000 : ℚ)⟩, ⟨(69549098871/10000000000000 : ℚ),(8693637359/1250000000000 : ℚ)⟩, ⟨(6324830070359/10000000000000 : ℚ),(158120751759/250000000000 : ℚ)⟩]
        upperPowers := ![⟨(53598644193/1250000000000 : ℚ),(85757830709/2000000000000 : ℚ)⟩, ⟨(21654433787/1000000000000 : ℚ),(216544337871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 2 (1/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-1368054647891/40000000000000 : ℚ)]
          slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (46162212309243/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-751138725031153/117742500000000000 : ℚ), (-45928486141118459/9034990000000000000 : ℚ), (-5269721271933479731/4331105000000000000 : ℚ)]
          pairSlope := ![(5530355799208/57491455078125 : ℚ), (5457574824643027/70585859375000000 : ℚ), (37089433427027027/16918378906250000 : ℚ)]
          pairLower := ![(3673/48128 : ℚ), (305/3824 : ℚ), (8749/10432 : ℚ)]
          pairUpper := ![(76481/385024 : ℚ), (7351/44768 : ℚ), (54051/58112 : ℚ)]
          anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201184507041/10000000000000 : ℚ),(100592253521/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53428486469/625000000000 : ℚ),(170971156701/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9617947611/10000000000000 : ℚ),(2404486903/2500000000000 : ℚ)⟩, ⟨(5417280019/5000000000000 : ℚ),(10834560039/10000000000000 : ℚ)⟩, ⟨(1243727561717/2000000000000 : ℚ),(3109318904293/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(5091403691/400000000000 : ℚ),(31821273069/2500000000000 : ℚ)⟩, ⟨(38062085033/5000000000000 : ℚ),(76124170067/10000000000000 : ℚ)⟩, ⟨(8223417864639/10000000000000 : ℚ),(25698180827/31250000000 : ℚ)⟩] }
        { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-2620038377919/80000000000000 : ℚ)]
          slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (3498892622951/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2802987044142583/470970000000000000 : ℚ), (-42578194048411249/9034990000000000000 : ℚ), (-2156618861540390867/1732442000000000000 : ℚ)]
          pairSlope := ![(5120485306219/57491455078125 : ℚ), (20062115865446873/282343437500000000 : ℚ), (37546987205525149/16918378906250000 : ℚ)]
          pairLower := ![(3673/48128 : ℚ), (305/3824 : ℚ), (8749/10432 : ℚ)]
          pairUpper := ![(76481/385024 : ℚ), (7351/44768 : ℚ), (54051/58112 : ℚ)]
          anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187145598421/10000000000000 : ℚ),(93572799211/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198800717213/2500000000000 : ℚ),(795202868853/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1057118263/1250000000000 : ℚ),(1691389221/2000000000000 : ℚ)⟩, ⟨(4773867739/5000000000000 : ℚ),(9547735479/10000000000000 : ℚ)⟩, ⟨(308208640083/500000000000 : ℚ),(6164172801661/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(117403441981/10000000000000 : ℚ),(58701720991/5000000000000 : ℚ)⟩, ⟨(69549098871/10000000000000 : ℚ),(8693637359/1250000000000 : ℚ)⟩, ⟨(4096842412979/5000000000000 : ℚ),(8193684825959/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-8608750971041/200000000000000 : ℚ)]
          slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (53353835332857/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-617530282013099/59245000000000000 : ℚ), (-45928486141118459/9034990000000000000 : ℚ), (-19964314011911/13148437500000 : ℚ)]
          pairSlope := ![(1801847293949/14464111328125 : ℚ), (5457574824643027/70585859375000000 : ℚ), (33112751511911/13148437500000 : ℚ)]
          pairLower := ![(9573/96256 : ℚ), (305/3824 : ℚ), (19181/20864 : ℚ)]
          pairUpper := ![(10711/48128 : ℚ), (7351/44768 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25319855797/1000000000000 : ℚ),(253198557971/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(197606797529/2000000000000 : ℚ),(494016993823/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19659599733/10000000000000 : ℚ),(9829799867/5000000000000 : ℚ)⟩, ⟨(5417280019/5000000000000 : ℚ),(10834560039/10000000000000 : ℚ)⟩, ⟨(7968542852029/10000000000000 : ℚ),(796854285203/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(173008305601/10000000000000 : ℚ),(86504152801/5000000000000 : ℚ)⟩, ⟨(38062085033/5000000000000 : ℚ),(76124170067/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-3311492157061/80000000000000 : ℚ)]
          slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (20306217437319/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-72568236815587/7405625000000000 : ℚ), (-42578194048411249/9034990000000000000 : ℚ), (-102546876855703/65742187500000 : ℚ)]
          pairSlope := ![(1679893791183/14464111328125 : ℚ), (20062115865446873/282343437500000000 : ℚ), (168289064355703/65742187500000 : ℚ)]
          pairLower := ![(9573/96256 : ℚ), (305/3824 : ℚ), (19181/20864 : ℚ)]
          pairUpper := ![(10711/48128 : ℚ), (7351/44768 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(118267577037/5000000000000 : ℚ),(9461406163/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(461504941757/5000000000000 : ℚ),(184601976703/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(17516836803/10000000000000 : ℚ),(4379209201/2500000000000 : ℚ)⟩, ⟨(4773867739/5000000000000 : ℚ),(9547735479/10000000000000 : ℚ)⟩, ⟨(7935103504837/10000000000000 : ℚ),(3967551752419/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(160486521159/10000000000000 : ℚ),(4012163029/250000000000 : ℚ)⟩, ⟨(69549098871/10000000000000 : ℚ),(8693637359/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-15083009941293/200000000000000 : ℚ)]
        slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (75946996039077/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-1269680440051067/44910000000000000 : ℚ), (-197428046350542309/9001390000000000000 : ℚ), (-27455872425467/19980468750000 : ℚ)]
        pairSlope := ![(4878659498381/21928710937500 : ℚ), (6367071203887687/35161679687500000 : ℚ), (47436341175467/19980468750000 : ℚ)]
        pairLower := ![(15191/96256 : ℚ), (1231/7648 : ℚ), (17795/20864 : ℚ)]
        pairUpper := ![(3583/12032 : ℚ), (2743/11192 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55452242431/1250000000000 : ℚ),(443617939449/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56257034103/400000000000 : ℚ),(43950807893/312500000000 : ℚ)⟩]
        lowerPowers := ![⟨(13679117817/2000000000000 : ℚ),(34197794543/5000000000000 : ℚ)⟩, ⟨(9016281903/1250000000000 : ℚ),(2885210209/400000000000 : ℚ)⟩, ⟨(6507754023891/10000000000000 : ℚ),(1626938505973/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(189899693427/5000000000000 : ℚ),(75959877371/2000000000000 : ℚ)⟩, ⟨(2805878747/125000000000 : ℚ),(224470299761/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-5862485059071/80000000000000 : ℚ)]
        slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (29206810621813/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-3642842990299663/134730000000000000 : ℚ), (-23461500286679113/1125173750000000000 : ℚ), (-112625258188717/79921875000000 : ℚ)]
        pairSlope := ![(13870359152017/65786132812500 : ℚ), (23973013076488993/140646718750000000 : ℚ), (192547133188717/79921875000000 : ℚ)]
        pairLower := ![(15191/96256 : ℚ), (1231/7648 : ℚ), (17795/20864 : ℚ)]
        pairUpper := ![(3583/12032 : ℚ), (2743/11192 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(418748932789/10000000000000 : ℚ),(41874893279/1000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1327582300991/10000000000000 : ℚ),(20743473453/156250000000 : ℚ)⟩]
        lowerPowers := ![⟨(12472859141/2000000000000 : ℚ),(31182147853/5000000000000 : ℚ)⟩, ⟨(65834414509/10000000000000 : ℚ),(6583441451/1000000000000 : ℚ)⟩, ⟨(3228093866361/5000000000000 : ℚ),(6456187732723/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(44684790027/1250000000000 : ℚ),(357478320217/10000000000000 : ℚ)⟩, ⟨(41846080627/2000000000000 : ℚ),(3269225049/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (1/32 : ℚ)
    (.cell
      { offset := ![(-4516406177/200000000000000 : ℚ), (-18635456080571/40000000000000 : ℚ), (-17/10 : ℚ), (-707128890379/40000000000000 : ℚ)]
        slope := ![(-459079398603/200000000000000 : ℚ), (47804146382943/40000000000000 : ℚ), (27/10 : ℚ), (30467140769349/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-2909045819977/12232500000000000 : ℚ), (-175028724509233/39458750000000000 : ℚ), (-6288130704249847/7186000000000000 : ℚ)]
        pairSlope := ![(535708729901/11945800781250 : ℚ), (713925726644991/9864687500000000 : ℚ), (50487023138347/28070312500000 : ℚ)]
        pairLower := ![(1/188 : ℚ), (55/752 : ℚ), (5037/7264 : ℚ)]
        pairUpper := ![(15191/96256 : ℚ), (1231/7648 : ℚ), (225/256 : ℚ)]
        anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(2740508247141/10000000000000 : ℚ),(1370254123571/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103989542701/10000000000000 : ℚ),(51994771351/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(138322182821/312500000000 : ℚ),(4426309850273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(564206310543/10000000000000 : ℚ),(35262894409/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(7240587/10000000000000 : ℚ),(1810147/2500000000000 : ℚ)⟩, ⟨(8574150297/10000000000000 : ℚ),(4287075149/5000000000000 : ℚ)⟩, ⟨(930313921891/2500000000000 : ℚ),(744251137513/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(13679117817/2000000000000 : ℚ),(34197794543/5000000000000 : ℚ)⟩, ⟨(9016281903/1250000000000 : ℚ),(2885210209/400000000000 : ℚ)⟩, ⟨(7057402590979/10000000000000 : ℚ),(352870129549/500000000000 : ℚ)⟩] }
      { offset := ![(-1510543073/80000000000000 : ℚ), (-37458347484723/80000000000000 : ℚ), (-7/4 : ℚ), (-1337812626301/80000000000000 : ℚ)]
        slope := ![(-151917472531/80000000000000 : ℚ), (3802891627469/3200000000000 : ℚ), (11/4 : ℚ), (11406127098597/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-995183264219/4587187500000000 : ℚ), (-1295521257585183/315670000000000000 : ℚ), (-3997505586391189/4491250000000000 : ℚ)]
        pairSlope := ![(1465429990547/35837402343750 : ℚ), (655010704046257/9864687500000000 : ℚ), (381161114890007/210527343750000 : ℚ)]
        pairLower := ![(1/188 : ℚ), (55/752 : ℚ), (5037/7264 : ℚ)]
        pairUpper := ![(15191/96256 : ℚ), (1231/7648 : ℚ), (225/256 : ℚ)]
        anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(2675596248907/10000000000000 : ℚ),(668899062227/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47779022367/5000000000000 : ℚ),(19111608947/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(4321467758487/10000000000000 : ℚ),(540183469811/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(518460322663/10000000000000 : ℚ),(64807540333/1250000000000 : ℚ)⟩]
        lowerPowers := ![⟨(5572703/10000000000000 : ℚ),(174147/312500000000 : ℚ)⟩, ⟨(376156299/500000000000 : ℚ),(7523125981/10000000000000 : ℚ)⟩, ⟨(3653754112583/10000000000000 : ℚ),(456719264073/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(12472859141/2000000000000 : ℚ),(31182147853/5000000000000 : ℚ)⟩, ⟨(65834414509/10000000000000 : ℚ),(6583441451/1000000000000 : ℚ)⟩, ⟨(1402400364173/2000000000000 : ℚ),(3506000910433/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-348346939337/200000000000000 : ℚ), (-108161076590741/200000000000000 : ℚ), (-17/10 : ℚ), (-1783021774517/40000000000000 : ℚ)]
        slope := ![(7081688365533/200000000000000 : ℚ), (262549380647889/200000000000000 : ℚ), (27/10 : ℚ), (10908311067621/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-4186855053893/391000000000000 : ℚ), (-6437759727531117/313570000000000000 : ℚ), (-7722919421433251/8240000000000000 : ℚ)]
        pairSlope := ![(1013389170793/7636718750000 : ℚ), (342020481612819/1959812500000000 : ℚ), (241227192339467/128750000000000 : ℚ)]
        pairLower := ![(35/376 : ℚ), (233/1504 : ℚ), (10467/14528 : ℚ)]
        pairUpper := ![(5759/24064 : ℚ), (463/1912 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(159060406751/500000000000 : ℚ),(3181208135021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131104542243/5000000000000 : ℚ),(262209084487/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(4862025567553/10000000000000 : ℚ),(2431012783777/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1010028802557/10000000000000 : ℚ),(505014401279/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(16442828929/10000000000000 : ℚ),(1644282893/1000000000000 : ℚ)⟩, ⟨(65056669883/10000000000000 : ℚ),(16264167471/2500000000000 : ℚ)⟩, ⟨(2063166442709/5000000000000 : ℚ),(4126332885419/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(263120093/12500000000 : ℚ),(210496074401/10000000000000 : ℚ)⟩, ⟨(108647911549/5000000000000 : ℚ),(217295823099/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩] }
      { offset := ![(-126270127561/80000000000000 : ℚ), (-8720449230351/16000000000000 : ℚ), (-7/4 : ℚ), (-3431558987021/80000000000000 : ℚ)]
        slope := ![(2539833422621/80000000000000 : ℚ), (104719765597689/80000000000000 : ℚ), (11/4 : ℚ), (20771704619281/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-354881701032331/35190000000000000 : ℚ), (-1528395059569401/78392500000000000 : ℚ), (-15361140334793/16093750000000 : ℚ)]
        pairSlope := ![(340974181399/2749218750000 : ℚ), (5025235667023/30622070312500 : ℚ), (91165323584773/48281250000000 : ℚ)]
        pairLower := ![(35/376 : ℚ), (233/1504 : ℚ), (10467/14528 : ℚ)]
        pairUpper := ![(5759/24064 : ℚ), (463/1912 : ℚ), (57/64 : ℚ)]
        anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(622889230739/2000000000000 : ℚ),(97326442303/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(122555678107/5000000000000 : ℚ),(49022271243/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(4759989345349/10000000000000 : ℚ),(95199786907/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188833678357/2000000000000 : ℚ),(472084195893/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(292045517/200000000000 : ℚ),(14602275851/10000000000000 : ℚ)⟩, ⟨(59264855947/10000000000000 : ℚ),(14816213987/2500000000000 : ℚ)⟩, ⟨(253702705197/625000000000 : ℚ),(4059243283153/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(7838860851/400000000000 : ℚ),(48992880319/2500000000000 : ℚ)⟩, ⟨(202421217867/10000000000000 : ℚ),(50605304467/2500000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩] }
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (31/32 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 0 (31/32 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (1/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-5584679869649/200000000000000 : ℚ)]
          slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (1625144081391/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-455576494681037/116605000000000000 : ℚ), (-2223177458710963/475164500000000000 : ℚ), (-3309464991392878231/2668816250000000000 : ℚ)]
          pairSlope := ![(429741645267/5693603515625 : ℚ), (4388242790507433/59395562500000000 : ℚ), (184996073067136709/83400507812500000 : ℚ)]
          pairLower := ![(5561/96256 : ℚ), (1795/23504 : ℚ), (12301/14528 : ℚ)]
          pairUpper := ![(34443/192512 : ℚ), (1231/7648 : ℚ), (100227/107264 : ℚ)]
          anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82127645141/5000000000000 : ℚ),(164255290283/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(376190759581/5000000000000 : ℚ),(752381519163/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(181433601/400000000000 : ℚ),(2267920013/5000000000000 : ℚ)⟩, ⟨(9635876409/10000000000000 : ℚ),(963587641/1000000000000 : ℚ)⟩, ⟨(6380921263939/10000000000000 : ℚ),(319046063197/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(19194046527/2000000000000 : ℚ),(23992558159/2500000000000 : ℚ)⟩, ⟨(9016281903/1250000000000 : ℚ),(2885210209/400000000000 : ℚ)⟩, ⟨(260185462701/312500000000 : ℚ),(8325934806433/10000000000000 : ℚ)⟩] }
        { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-2131088394943/80000000000000 : ℚ)]
          slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (15339629230453/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-421955127691229/116605000000000000 : ℚ), (-8232904882316739/1900658000000000000 : ℚ), (-27097163730560083161/21350530000000000000 : ℚ)]
          pairSlope := ![(3953865408193/56936035156250 : ℚ), (4027815073064393/59395562500000000 : ℚ), (7493692868011679/3336020312500000 : ℚ)]
          pairLower := ![(5561/96256 : ℚ), (1795/23504 : ℚ), (12301/14528 : ℚ)]
          pairUpper := ![(34443/192512 : ℚ), (1231/7648 : ℚ), (100227/107264 : ℚ)]
          anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(152220599637/10000000000000 : ℚ),(76110299819/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(697255874111/10000000000000 : ℚ),(10894623033/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(3933181459/10000000000000 : ℚ),(196659073/500000000000 : ℚ)⟩, ⟨(4236501447/5000000000000 : ℚ),(1694600579/2000000000000 : ℚ)⟩, ⟨(3164026552731/5000000000000 : ℚ),(6328053105463/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(44028988689/5000000000000 : ℚ),(88057977379/10000000000000 : ℚ)⟩, ⟨(65834414509/10000000000000 : ℚ),(6583441451/1000000000000 : ℚ)⟩, ⟨(8297734660037/10000000000000 : ℚ),(4148867330019/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-6940595191011/200000000000000 : ℚ)]
          slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (46587341574909/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1552214242823851/235230000000000000 : ℚ), (-2223177458710963/475164500000000000 : ℚ), (-132860012879061/86992187500000 : ℚ)]
          pairSlope := ![(2808948736028/28714599609375 : ℚ), (4388242790507433/59395562500000000 : ℚ), (219852200379061/86992187500000 : ℚ)]
          pairLower := ![(14981/192512 : ℚ), (1795/23504 : ℚ), (26829/29056 : ℚ)]
          pairUpper := ![(4813/24064 : ℚ), (1231/7648 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8165406107/400000000000 : ℚ),(51033788169/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(862728547683/10000000000000 : ℚ),(215682136921/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5068670959/5000000000000 : ℚ),(10137341919/10000000000000 : ℚ)⟩, ⟨(9635876409/10000000000000 : ℚ),(963587641/1000000000000 : ℚ)⟩, ⟨(8062976208113/10000000000000 : ℚ),(4031488104057/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(64833537683/5000000000000 : ℚ),(129667075367/10000000000000 : ℚ)⟩, ⟨(9016281903/1250000000000 : ℚ),(2885210209/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-2659181710357/80000000000000 : ℚ)]
          slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (3532067763389/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-289761010739879/47046000000000000 : ℚ), (-8232904882316739/1900658000000000000 : ℚ), (-136501516535063/86992187500000 : ℚ)]
          pairSlope := ![(2601902249651/28714599609375 : ℚ), (4027815073064393/59395562500000000 : ℚ), (223493704035063/86992187500000 : ℚ)]
          pairLower := ![(14981/192512 : ℚ), (1795/23504 : ℚ), (26829/29056 : ℚ)]
          pairUpper := ![(4813/24064 : ℚ), (1231/7648 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94970775369/5000000000000 : ℚ),(189941550739/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(802742673497/10000000000000 : ℚ),(401371336749/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2230582309/2500000000000 : ℚ),(8922329237/10000000000000 : ℚ)⟩, ⟨(4236501447/5000000000000 : ℚ),(1694600579/2000000000000 : ℚ)⟩, ⟨(8030892475461/10000000000000 : ℚ),(4015446237731/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(59820786951/5000000000000 : ℚ),(119641573903/10000000000000 : ℚ)⟩, ⟨(65834414509/10000000000000 : ℚ),(6583441451/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-13029005234227/200000000000000 : ℚ)]
        slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (69259729280121/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-5819457599056623/262810000000000000 : ℚ), (-199170896653268721/9469690000000000000 : ℚ), (-220470207901519/158632812500000 : ℚ)]
        pairSlope := ![(1237617695753/6416259765625 : ℚ), (52257802313630589/295927812500000000 : ℚ), (379103020401519/158632812500000 : ℚ)]
        pairLower := ![(27127/192512 : ℚ), (7421/47008 : ℚ), (24995/29056 : ℚ)]
        pairUpper := ![(1669/6016 : ℚ), (463/1912 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(383206036299/10000000000000 : ℚ),(3832060363/100000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1282587579261/10000000000000 : ℚ),(641293789631/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(25183651473/5000000000000 : ℚ),(50367302947/10000000000000 : ℚ)⟩, ⟨(68451784619/10000000000000 : ℚ),(3422589231/500000000000 : ℚ)⟩, ⟨(1331977056561/2000000000000 : ℚ),(3329942641403/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(39211277117/1250000000000 : ℚ),(313690216937/10000000000000 : ℚ)⟩, ⟨(108647911549/5000000000000 : ℚ),(217295823099/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-5050421704997/80000000000000 : ℚ)]
        slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (26562991068471/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-5542106359393467/262810000000000000 : ℚ), (-23651072217975759/1183711250000000000 : ℚ), (-226138830157189/158632812500000 : ℚ)]
        pairSlope := ![(11681584444971/64162597656250 : ℚ), (49154401644538073/295927812500000000 : ℚ), (384771642657189/158632812500000 : ℚ)]
        pairLower := ![(27127/192512 : ℚ), (7421/47008 : ℚ), (24995/29056 : ℚ)]
        pairUpper := ![(1669/6016 : ℚ), (463/1912 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180372203749/5000000000000 : ℚ),(360744407499/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120740868493/1000000000000 : ℚ),(1207408684931/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(45666307223/10000000000000 : ℚ),(5708288403/1250000000000 : ℚ)⟩, ⟨(7802060633/1250000000000 : ℚ),(12483297013/2000000000000 : ℚ)⟩, ⟨(1321988294877/2000000000000 : ℚ),(3304970737193/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(73552664279/2500000000000 : ℚ),(294210657117/10000000000000 : ℚ)⟩, ⟨(202421217867/10000000000000 : ℚ),(50605304467/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 2 (1/32 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-4516406177/200000000000000 : ℚ), (-192205701663157/200000000000000 : ℚ), (-17/10 : ℚ), (-4485041785283/200000000000000 : ℚ)]
          slope := ![(-459079398603/200000000000000 : ℚ), (377073954415827/200000000000000 : ℚ), (27/10 : ℚ), (35389230770493/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-479831913930697/230935000000000000 : ℚ), (-4035285858378637/935985000000000000 : ℚ), (-37784892363167483/29805000000000000 : ℚ)]
          pairSlope := ![(643092874358/11276123046875 : ℚ), (2067065753246923/29249531250000000 : ℚ), (261807371049829/116425781250000 : ℚ)]
          pairLower := ![(59/1504 : ℚ), (55/752 : ℚ), (22957/26816 : ℚ)]
          pairUpper := ![(61291/385024 : ℚ), (7421/47008 : ℚ), (481/512 : ℚ)]
          anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(1413277218111/2500000000000 : ℚ),(1130621774489/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131912993683/10000000000000 : ℚ),(32978248421/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(69828510077/100000000000 : ℚ),(6982851007701/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(655356125379/10000000000000 : ℚ),(32767806269/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1594891977/10000000000000 : ℚ),(797445989/5000000000000 : ℚ)⟩, ⟨(8574150297/10000000000000 : ℚ),(4287075149/5000000000000 : ℚ)⟩, ⟨(6573657467729/10000000000000 : ℚ),(657365746773/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(70009027547/10000000000000 : ℚ),(17502256887/2500000000000 : ℚ)⟩, ⟨(68451784619/10000000000000 : ℚ),(3422589231/500000000000 : ℚ)⟩, ⟨(4224086625451/5000000000000 : ℚ),(8448173250903/10000000000000 : ℚ)⟩] }
        { offset := ![(-1510543073/80000000000000 : ℚ), (-626495709227/640000000000 : ℚ), (-7/4 : ℚ), (-1704535783521/80000000000000 : ℚ)]
          slope := ![(-151917472531/80000000000000 : ℚ), (152008609097257/80000000000000 : ℚ), (11/4 : ℚ), (13307318591391/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-176289498020123/92374000000000000 : ℚ), (-7461911280118303/1871970000000000000 : ℚ), (-116062097954338949/89415000000000000 : ℚ)]
          pairSlope := ![(2937807927127/56380615234375 : ℚ), (947500547809153/14624765625000000 : ℚ), (795700239764767/349277343750000 : ℚ)]
          pairLower := ![(59/1504 : ℚ), (55/752 : ℚ), (22957/26816 : ℚ)]
          pairUpper := ![(61291/385024 : ℚ), (7421/47008 : ℚ), (481/512 : ℚ)]
          anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(223748467581/400000000000 : ℚ),(2796855844763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30438138991/2500000000000 : ℚ),(24350511193/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(6909482231693/10000000000000 : ℚ),(3454741115847/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60487811779/1000000000000 : ℚ),(604878117791/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(678237013/5000000000000 : ℚ),(1356474027/10000000000000 : ℚ)⟩, ⟨(376156299/500000000000 : ℚ),(7523125981/10000000000000 : ℚ)⟩, ⟨(6522785956569/10000000000000 : ℚ),(652278595657/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(63863025667/10000000000000 : ℚ),(15965756417/2500000000000 : ℚ)⟩, ⟨(7802060633/1250000000000 : ℚ),(12483297013/2000000000000 : ℚ)⟩, ⟨(4210915937431/5000000000000 : ℚ),(8421831874863/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-4516406177/200000000000000 : ℚ), (-284825765637087/200000000000000 : ℚ), (-17/10 : ℚ), (-5492105694681/200000000000000 : ℚ)]
          slope := ![(-459079398603/200000000000000 : ℚ), (483031513729593/200000000000000 : ℚ), (27/10 : ℚ), (8040649731651/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-16764408378081/4490000000000000 : ℚ), (-4035285858378637/935985000000000000 : ℚ), (-92715781225207/60296875000000 : ℚ)]
          pairSlope := ![(421491191101/5700195312500 : ℚ), (2067065753246923/29249531250000000 : ℚ), (153012656225207/60296875000000 : ℚ)]
          pairLower := ![(169/3008 : ℚ), (55/752 : ℚ), (49773/53632 : ℚ)]
          pairUpper := ![(8541/48128 : ℚ), (7421/47008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(8377228401089/10000000000000 : ℚ),(837722840109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16153252043/1000000000000 : ℚ),(161532520431/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(8945028032029/10000000000000 : ℚ),(894502803203/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(372252302391/5000000000000 : ℚ),(744504604783/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(420672339/1000000000000 : ℚ),(4206723391/10000000000000 : ℚ)⟩, ⟨(8574150297/10000000000000 : ℚ),(4287075149/5000000000000 : ℚ)⟩, ⟨(4087036657367/5000000000000 : ℚ),(1634814662947/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4694285011/500000000000 : ℚ),(93885700221/10000000000000 : ℚ)⟩, ⟨(68451784619/10000000000000 : ℚ),(3422589231/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1510543073/80000000000000 : ℚ), (-116897258103189/80000000000000 : ℚ), (-7/4 : ℚ), (-2095113881137/80000000000000 : ℚ)]
          slope := ![(-151917472531/80000000000000 : ℚ), (196146389881453/80000000000000 : ℚ), (11/4 : ℚ), (15174336064393/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3103535719881/898000000000000 : ℚ), (-7461911280118303/1871970000000000000 : ℚ), (-224161232513/141875000000 : ℚ)]
          pairSlope := ![(1937987904447/28500976562500 : ℚ), (947500547809153/14624765625000000 : ℚ), (366036232513/141875000000 : ℚ)]
          pairLower := ![(169/3008 : ℚ), (55/752 : ℚ), (49773/53632 : ℚ)]
          pairUpper := ![(8541/48128 : ℚ), (7421/47008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(4174902075113/5000000000000 : ℚ),(8349804150227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37412747877/2500000000000 : ℚ),(149650991509/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(8915744994611/10000000000000 : ℚ),(2228936248653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(689742548381/10000000000000 : ℚ),(344871274191/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1821354169/5000000000000 : ℚ),(3642708339/10000000000000 : ℚ)⟩, ⟨(376156299/500000000000 : ℚ),(7523125981/10000000000000 : ℚ)⟩, ⟨(508975687039/625000000000 : ℚ),(65148887941/80000000000 : ℚ)⟩]
          upperPowers := ![⟨(4305513937/500000000000 : ℚ),(86110278741/10000000000000 : ℚ)⟩, ⟨(7802060633/1250000000000 : ℚ),(12483297013/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.cell
      { offset := ![(-348346939337/200000000000000 : ℚ), (-244295331604559/200000000000000 : ℚ), (-17/10 : ℚ), (-11160633147189/200000000000000 : ℚ)]
        slope := ![(7081688365533/200000000000000 : ℚ), (438532484625459/200000000000000 : ℚ), (27/10 : ℚ), (12565667232441/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-270645425939357/16010000000000000 : ℚ), (-37678390730000561/1865670000000000000 : ℚ), (-387086797046991/274882812500000 : ℚ)]
        pairSlope := ![(5162249315587/31269531250000 : ℚ), (10048684410436451/58302187500000000 : ℚ), (661969609546991/274882812500000 : ℚ)]
        pairLower := ![(373/3008 : ℚ), (233/1504 : ℚ), (46595/53632 : ℚ)]
        pairUpper := ![(3093/12032 : ℚ), (2813/11752 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(7185156811897/10000000000000 : ℚ),(3592578405949/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82063479023/2500000000000 : ℚ),(328253916093/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(2030242984377/2500000000000 : ℚ),(8120971937509/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1163487706707/10000000000000 : ℚ),(290871926677/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(17833381653/5000000000000 : ℚ),(35666763307/10000000000000 : ℚ)⟩, ⟨(65056669883/10000000000000 : ℚ),(16264167471/2500000000000 : ℚ)⟩, ⟨(6840240527221/10000000000000 : ℚ),(3420120263611/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(63834236737/2500000000000 : ℚ),(255336946949/10000000000000 : ℚ)⟩, ⟨(10529953847/500000000000 : ℚ),(210599076941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-126270127561/80000000000000 : ℚ), (-99978288641361/80000000000000 : ℚ), (-7/4 : ℚ), (-4313803490203/80000000000000 : ℚ)]
        slope := ![(2539833422621/80000000000000 : ℚ), (177571025426707/80000000000000 : ℚ), (11/4 : ℚ), (24027405929681/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-128281342609427/8005000000000000 : ℚ), (-17884055806017481/932835000000000000 : ℚ), (-794258839663099/549765625000000 : ℚ)]
        pairSlope := ![(9702593058507/62539062500000 : ℚ), (4722690913324501/29151093750000000 : ℚ), (1344024464663099/549765625000000 : ℚ)]
        pairLower := ![(373/3008 : ℚ), (233/1504 : ℚ), (46595/53632 : ℚ)]
        pairUpper := ![(3093/12032 : ℚ), (2813/11752 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(1785326582881/2500000000000 : ℚ),(285652253261/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(308128820727/10000000000000 : ℚ),(38516102591/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(2017852561667/2500000000000 : ℚ),(8071410246669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(218430962997/2000000000000 : ℚ),(546077407493/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(32131814397/10000000000000 : ℚ),(16065907199/5000000000000 : ℚ)⟩, ⟨(59264855947/10000000000000 : ℚ),(14816213987/2500000000000 : ℚ)⟩, ⟨(3396152190139/5000000000000 : ℚ),(6792304380279/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(119284982289/5000000000000 : ℚ),(238569964579/10000000000000 : ℚ)⟩, ⟨(196069192761/10000000000000 : ℚ),(98034596381/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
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
      (∀ i, u i ∈ Set.Icc ((![7/8,1,-1/16,1/2] : Fin 4 → ℝ) i) ((![1,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![7/8,1,-1/16,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,1/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![7/8,1,-1/16,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,1/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace2Part015
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1,-1/4,1/2] : Fin 4 → ℝ) i) ((![3/4,1,1/8,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![7/8,1,-1/16,1/2] : Fin 4 → ℝ) i) ((![1,1,1/8,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfMinSixRelativeFace2Part012.checkedPacket, HlawkaHalfMinSixRelativeFace2Part015.checkedPacket⟩

#print axioms solution
