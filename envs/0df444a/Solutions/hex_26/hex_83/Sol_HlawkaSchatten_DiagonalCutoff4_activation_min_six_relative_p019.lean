-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_min_six_relative_p019
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T01:50:56.126026+00:00
-- url     : https://prove2.me/submissions/a9381ece-9454-4ebd-a076-a985a192b30e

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
namespace HlawkaHalfMinSixRelativeFace0Part001
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 3 (1/2 : ℚ)) 1 (1/2 : ℚ)) 1 (1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (1/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (1/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/8 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 1 (1/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-262099851297/200000000000000 : ℚ), (-17/10 : ℚ), (-159358788924671/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (236814924429/8000000000000 : ℚ), (27/10 : ℚ), (335104936082001/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(39458176612629/1655000000000000 : ℚ), (-7076433711019449/6252500000000000 : ℚ), (-21050435498921/19375000000000 : ℚ)]
          pairSlope := ![(1313467627/2068750000000 : ℚ), (2615686388125893/1250500000000000 : ℚ), (128935420573981/62968750000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (199/239 : ℚ), (2353/3008 : ℚ)]
          pairUpper := ![(1825/7264 : ℚ), (167/188 : ℚ), (689/752 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(937404640733/2000000000000 : ℚ),(2343511601833/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(109636539087/10000000000000 : ℚ),(6852283693/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6205646964481/10000000000000 : ℚ),(3102823482241/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(6098583490463/10000000000000 : ℚ),(190580734077/312500000000 : ℚ)⟩, ⟨(161019724363/312500000000 : ℚ),(5152631179617/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(240013124067/10000000000000 : ℚ),(60003281017/2500000000000 : ℚ)⟩, ⟨(907858767571/1250000000000 : ℚ),(7262870140569/10000000000000 : ℚ)⟩, ⟨(7895938000339/10000000000000 : ℚ),(394796900017/500000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-94507770977/80000000000000 : ℚ), (-7/4 : ℚ), (-12940785446209/16000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (422434734953/16000000000000 : ℚ), (11/4 : ℚ), (26924350999403/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(32401908361857/1456400000000000 : ℚ), (-1807515341291093/1563125000000000 : ℚ), (-343899661549153/310000000000000 : ℚ)]
          pairSlope := ![(171649205527/284453125000000 : ℚ), (6610595650054109/3126250000000000 : ℚ), (130270975768289/62968750000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (199/239 : ℚ), (2353/3008 : ℚ)]
          pairUpper := ![(1825/7264 : ℚ), (167/188 : ℚ), (689/752 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(462170908793/1000000000000 : ℚ),(4621709087931/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(96007894307/10000000000000 : ℚ),(24001973577/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3059585340841/5000000000000 : ℚ),(6119170681683/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(6042988009463/10000000000000 : ℚ),(755373501183/1250000000000 : ℚ)⟩, ⟨(5089747783973/10000000000000 : ℚ),(2544873891987/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(55998881181/2500000000000 : ℚ),(8959820989/400000000000 : ℚ)⟩, ⟨(7219983585009/10000000000000 : ℚ),(721998358501/1000000000000 : ℚ)⟩, ⟨(393073533633/500000000000 : ℚ),(7861470672661/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-17880383488231/200000000000000 : ℚ), (-17/10 : ℚ), (-180431451218683/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (84534343823727/200000000000000 : ℚ), (27/10 : ℚ), (362360348148429/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(178863821925519/11410000000000000 : ℚ), (-7076433711019449/6252500000000000 : ℚ), (-16007013100825793/12930000000000000 : ℚ)]
          pairSlope := ![(1597385292151/10696875000000 : ℚ), (2615686388125893/1250500000000000 : ℚ), (112032731695103/50507812500000 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (199/239 : ℚ), (10067/12032 : ℚ)]
          pairUpper := ![(1371/3632 : ℚ), (167/188 : ℚ), (355/376 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5306807388783/10000000000000 : ℚ),(331675461799/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(31309016231/200000000000 : ℚ),(1565450811551/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6710376817563/10000000000000 : ℚ),(1677594204391/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩, ⟨(6098583490463/10000000000000 : ℚ),(190580734077/312500000000 : ℚ)⟩, ⟨(6178998111529/10000000000000 : ℚ),(617899811153/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(360227915229/5000000000000 : ℚ),(720455830459/10000000000000 : ℚ)⟩, ⟨(907858767571/1250000000000 : ℚ),(7262870140569/10000000000000 : ℚ)⟩, ⟨(4281336626989/5000000000000 : ℚ),(8562673253979/10000000000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-6971702910813/80000000000000 : ℚ), (-7/4 : ℚ), (-73428673326747/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (6522363919203/16000000000000 : ℚ), (11/4 : ℚ), (145906254861939/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(169378124791481/11410000000000000 : ℚ), (-1807515341291093/1563125000000000 : ℚ), (-5460894501703449/4310000000000000 : ℚ)]
          pairSlope := ![(152387605426921/1069687500000000 : ℚ), (6610595650054109/3126250000000000 : ℚ), (9454630218337/4208984375000 : ℚ)]
          pairLower := ![(-3/32 : ℚ), (199/239 : ℚ), (10067/12032 : ℚ)]
          pairUpper := ![(1371/3632 : ℚ), (167/188 : ℚ), (355/376 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5244905237623/10000000000000 : ℚ),(655613154703/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(741177718091/5000000000000 : ℚ),(1482355436183/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1658025623431/2500000000000 : ℚ),(265284099749/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩, ⟨(6042988009463/10000000000000 : ℚ),(755373501183/1250000000000 : ℚ)⟩, ⟨(1531038752677/2500000000000 : ℚ),(6124155010709/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(343100969641/5000000000000 : ℚ),(686201939283/10000000000000 : ℚ)⟩, ⟨(7219983585009/10000000000000 : ℚ),(721998358501/1000000000000 : ℚ)⟩, ⟨(213452578789/250000000000 : ℚ),(8538103151561/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-262099851297/200000000000000 : ℚ), (-17/10 : ℚ), (-138432088167851/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (236814924429/8000000000000 : ℚ), (27/10 : ℚ), (306680202488673/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(10961022146979/430600000000000 : ℚ), (-6630059879417251/5990000000000000 : ℚ), (-36408260296312467/38890000000000000 : ℚ)]
          pairSlope := ![(4769322643087/672812500000000 : ℚ), (12356404451334647/5990000000000000 : ℚ), (142081360166781/75957031250000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (281/341 : ℚ), (1089/1504 : ℚ)]
          pairUpper := ![(1105/4192 : ℚ), (211/239 : ℚ), (21313/24064 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(814306400987/2000000000000 : ℚ),(508941500617/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(109636539087/10000000000000 : ℚ),(6852283693/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5679263009049/10000000000000 : ℚ),(113585260181/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(5930212289023/10000000000000 : ℚ),(11582445877/19531250000 : ℚ)⟩, ⟨(1045553177291/2500000000000 : ℚ),(836442541833/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(136618878297/5000000000000 : ℚ),(54647551319/2000000000000 : ℚ)⟩, ⟨(7143125767847/10000000000000 : ℚ),(892890720981/1250000000000 : ℚ)⟩, ⟨(7205220372287/10000000000000 : ℚ),(112581568317/156250000000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-94507770977/80000000000000 : ℚ), (-7/4 : ℚ), (-11212157193431/16000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (422434734953/16000000000000 : ℚ), (11/4 : ℚ), (122881910781289/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(512058209741881/21530000000000000 : ℚ), (-5416980870847473/4792000000000000 : ℚ), (-37075918665898017/38890000000000000 : ℚ)]
          pairSlope := ![(2269245532773/336406250000000 : ℚ), (49944809251571729/23960000000000000 : ℚ), (71589876204881/37978515625000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (281/341 : ℚ), (1089/1504 : ℚ)]
          pairUpper := ![(1105/4192 : ℚ), (211/239 : ℚ), (21313/24064 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(800868370959/2000000000000 : ℚ),(1001085463699/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(96007894307/10000000000000 : ℚ),(24001973577/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5585541399149/10000000000000 : ℚ),(111710827983/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(5873105976843/10000000000000 : ℚ),(1468276494211/2500000000000 : ℚ)⟩, ⟨(2057619769591/5000000000000 : ℚ),(4115239539183/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(127807919543/5000000000000 : ℚ),(255615839087/10000000000000 : ℚ)⟩, ⟨(1419752101277/2000000000000 : ℚ),(3549380253193/5000000000000 : ℚ)⟩, ⟨(1790404312507/2500000000000 : ℚ),(7161617250029/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-38140375077/40000000000000 : ℚ), (-17880383488231/200000000000000 : ℚ), (-17/10 : ℚ), (-164040973101381/200000000000000 : ℚ)]
          slope := ![(-4846071185163/200000000000000 : ℚ), (84534343823727/200000000000000 : ℚ), (27/10 : ℚ), (341270891048043/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(29776458390524017/2245040000000000000 : ℚ), (-6630059879417251/5990000000000000 : ℚ), (-169246194715593/151250000000000 : ℚ)]
          pairSlope := ![(25202304434085399/140315000000000000 : ℚ), (12356404451334647/5990000000000000 : ℚ), (16015879720241/7680664062500 : ℚ)]
          pairLower := ![(-253/3632 : ℚ), (281/341 : ℚ), (4771/6016 : ℚ)]
          pairUpper := ![(843/2096 : ℚ), (211/239 : ℚ), (11115/12032 : ℚ)]
          anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(241236725149/500000000000 : ℚ),(4824734502981/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(31309016231/200000000000 : ℚ),(1565450811551/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(789978914463/1250000000000 : ℚ),(1263966263141/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3758388269/5000000000000 : ℚ),(7516776539/10000000000000 : ℚ)⟩, ⟨(5930212289023/10000000000000 : ℚ),(11582445877/19531250000 : ℚ)⟩, ⟨(5347050554631/10000000000000 : ℚ),(668381319329/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(171004679813/2000000000000 : ℚ),(427511699533/5000000000000 : ℚ)⟩, ⟨(7143125767847/10000000000000 : ℚ),(892890720981/1250000000000 : ℚ)⟩, ⟨(1614631548211/2000000000000 : ℚ),(15767886213/19531250000 : ℚ)⟩] }
        { offset := ![(-2734375001/3200000000000 : ℚ), (-6971702910813/80000000000000 : ℚ), (-7/4 : ℚ), (-66640746324317/80000000000000 : ℚ)]
          slope := ![(-1718750000011/80000000000000 : ℚ), (6522363919203/16000000000000 : ℚ), (11/4 : ℚ), (137172345305303/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(28335467699697439/2245040000000000000 : ℚ), (-5416980870847473/4792000000000000 : ℚ), (-125747619213561/110000000000000 : ℚ)]
          pairSlope := ![(24098235844875433/140315000000000000 : ℚ), (49944809251571729/23960000000000000 : ℚ), (1177479482227/558593750000 : ℚ)]
          pairLower := ![(-253/3632 : ℚ), (281/341 : ℚ), (4771/6016 : ℚ)]
          pairUpper := ![(843/2096 : ℚ), (211/239 : ℚ), (11115/12032 : ℚ)]
          anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2380026654439/5000000000000 : ℚ),(4760053308879/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(741177718091/5000000000000 : ℚ),(1482355436183/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3117553302393/5000000000000 : ℚ),(6235106604787/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3289655181/5000000000000 : ℚ),(6579310363/10000000000000 : ℚ)⟩, ⟨(5873105976843/10000000000000 : ℚ),(1468276494211/2500000000000 : ℚ)⟩, ⟨(660677296061/1250000000000 : ℚ),(5285418368489/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(816958159771/10000000000000 : ℚ),(204239539943/2500000000000 : ℚ)⟩, ⟨(1419752101277/2000000000000 : ℚ),(3549380253193/5000000000000 : ℚ)⟩, ⟨(4020610705999/5000000000000 : ℚ),(8041221411999/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-262099851297/200000000000000 : ℚ), (-17/10 : ℚ), (-110433429759629/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (236814924429/8000000000000 : ℚ), (27/10 : ℚ), (266008966579503/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(195505731220503/7045000000000000 : ℚ), (-13452470138393343/12680000000000000 : ℚ), (-10553905156873667/14885000000000000 : ℚ)]
        pairSlope := ![(447788961673/27519531250000 : ℚ), (25483045812233097/12680000000000000 : ℚ), (18554504486071/11628906250000 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (41/51 : ℚ), (457/752 : ℚ)]
        pairUpper := ![(745/2656 : ℚ), (299/341 : ℚ), (10289/12032 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(3854409577/5000000000000 : ℚ),(1541763831/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(406005256469/1250000000000 : ℚ),(3248042051753/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(109636539087/10000000000000 : ℚ),(6852283693/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2463045986847/5000000000000 : ℚ),(985218394739/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(2773619883431/5000000000000 : ℚ),(5547239766863/10000000000000 : ℚ)⟩, ⟨(2606066962137/10000000000000 : ℚ),(1303033481069/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(323151477213/10000000000000 : ℚ),(161575738607/5000000000000 : ℚ)⟩, ⟨(7012540543829/10000000000000 : ℚ),(701254054383/1000000000000 : ℚ)⟩, ⟨(6553833874067/10000000000000 : ℚ),(1638458468517/2500000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-94507770977/80000000000000 : ℚ), (-7/4 : ℚ), (-44535428510927/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (422434734953/16000000000000 : ℚ), (11/4 : ℚ), (106140505915697/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(365982107068513/14090000000000000 : ℚ), (-2745667475001171/2536000000000000 : ℚ), (-334277964285287/465156250000000 : ℚ)]
        pairSlope := ![(1707317264907/110078125000000 : ℚ), (25731236504367801/12680000000000000 : ℚ), (23269592323047/14536132812500 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (41/51 : ℚ), (457/752 : ℚ)]
        pairUpper := ![(745/2656 : ℚ), (299/341 : ℚ), (10289/12032 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1687638767/2500000000000 : ℚ),(6750555069/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3181102036493/10000000000000 : ℚ),(1590551018247/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(96007894307/10000000000000 : ℚ),(24001973577/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4824568450713/10000000000000 : ℚ),(2412284225357/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(2743516813213/5000000000000 : ℚ),(5487033626427/10000000000000 : ℚ)⟩, ⟨(2541970396863/10000000000000 : ℚ),(39718287451/156250000000 : ℚ)⟩]
        upperPowers := ![⟨(75812804809/2500000000000 : ℚ),(303251219237/10000000000000 : ℚ)⟩, ⟨(6966605617937/10000000000000 : ℚ),(3483302808969/5000000000000 : ℚ)⟩, ⟨(6502752068871/10000000000000 : ℚ),(812844008609/1250000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-38140375077/40000000000000 : ℚ), (-17880383488231/200000000000000 : ℚ), (-17/10 : ℚ), (-141267232114053/200000000000000 : ℚ)]
        slope := ![(-4846071185163/200000000000000 : ℚ), (84534343823727/200000000000000 : ℚ), (27/10 : ℚ), (310620003248493/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(4938673421666273/424480000000000000 : ℚ), (-13452470138393343/12680000000000000 : ℚ), (-2765747191419589/2972500000000000 : ℚ)]
        pairSlope := ![(1152258071690163/5306000000000000 : ℚ), (25483045812233097/12680000000000000 : ℚ), (86914743368817/46445312500000 : ℚ)]
        pairLower := ![(-109/2096 : ℚ), (41/51 : ℚ), (2123/3008 : ℚ)]
        pairUpper := ![(579/1328 : ℚ), (299/341 : ℚ), (5435/6016 : ℚ)]
        anchorPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1038729647897/2500000000000 : ℚ),(4154918591589/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11217757373/1250000000000 : ℚ),(17948411797/2000000000000 : ℚ)⟩, ⟨(31309016231/200000000000 : ℚ),(1565450811551/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5752222282379/10000000000000 : ℚ),(287611114119/500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(341424823/1000000000000 : ℚ),(3414248231/10000000000000 : ℚ)⟩, ⟨(2773619883431/5000000000000 : ℚ),(5547239766863/10000000000000 : ℚ)⟩, ⟨(3903146371903/10000000000000 : ℚ),(60986662061/156250000000 : ℚ)⟩]
        upperPowers := ![⟨(53157839777/500000000000 : ℚ),(1063156795541/10000000000000 : ℚ)⟩, ⟨(7012540543829/10000000000000 : ℚ),(701254054383/1000000000000 : ℚ)⟩, ⟨(304065843589/400000000000 : ℚ),(3800823044863/5000000000000 : ℚ)⟩] }
      { offset := ![(-2734375001/3200000000000 : ℚ), (-6971702910813/80000000000000 : ℚ), (-7/4 : ℚ), (-57230415319123/80000000000000 : ℚ)]
        slope := ![(-1718750000011/80000000000000 : ℚ), (6522363919203/16000000000000 : ℚ), (11/4 : ℚ), (124507262302951/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(590669295690059/53060000000000000 : ℚ), (-2745667475001171/2536000000000000 : ℚ), (-11265886729847097/11890000000000000 : ℚ)]
        pairSlope := ![(691106376158157/3316250000000000 : ℚ), (25731236504367801/12680000000000000 : ℚ), (175188172791639/92890625000000 : ℚ)]
        pairLower := ![(-109/2096 : ℚ), (41/51 : ℚ), (2123/3008 : ℚ)]
        pairUpper := ![(579/1328 : ℚ), (299/341 : ℚ), (5435/6016 : ℚ)]
        anchorPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4087886808507/10000000000000 : ℚ),(1021971702127/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(1/128 : ℚ),(78125000001/10000000000000 : ℚ)⟩, ⟨(741177718091/5000000000000 : ℚ),(1482355436183/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(565942101377/1000000000000 : ℚ),(5659421013771/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(589015671/2000000000000 : ℚ),(736269589/2500000000000 : ℚ)⟩, ⟨(2743516813213/5000000000000 : ℚ),(5487033626427/10000000000000 : ℚ)⟩, ⟨(479466710293/1250000000000 : ℚ),(767146736469/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1019932296099/10000000000000 : ℚ),(10199322961/100000000000 : ℚ)⟩, ⟨(6966605617937/10000000000000 : ℚ),(3483302808969/5000000000000 : ℚ)⟩, ⟨(7563141614081/10000000000000 : ℚ),(3781570807041/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (1/16 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (1/16 : ℚ)

private def cell100LeftUpper : Fin 4 → ℚ := Function.update cell10LeftUpper 2 (5/16 : ℚ)
private def cell100RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (5/16 : ℚ)

private def cell1000Data : CertificateTree :=
  (.cell
    { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-207685645817611/200000000000000 : ℚ)]
      slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (395919973206747/200000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-84105247175819/1751875000000000 : ℚ), (-4190362833655603/3301250000000000 : ℚ), (-8367343803462979/6530000000000000 : ℚ)]
      pairSlope := ![(1809804722583/4379687500000 : ℚ), (927185099192047/412656250000000 : ℚ), (23127735765719/10203125000000 : ℚ)]
      pairLower := ![(1/8 : ℚ), (211/239 : ℚ), (5099/6016 : ℚ)]
      pairUpper := ![(3711/7264 : ℚ), (343/376 : ℚ), (719/752 : ℚ)]
      anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(244336053903/400000000000 : ℚ),(763550168447/1250000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45824070973/62500000000 : ℚ),(7331851355681/10000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(7143125767847/10000000000000 : ℚ),(892890720981/1250000000000 : ℚ)⟩, ⟨(6398503293611/10000000000000 : ℚ),(1599625823403/2500000000000 : ℚ)⟩]
      upperPowers := ![⟨(1630988207031/10000000000000 : ℚ),(203873525879/1250000000000 : ℚ)⟩, ⟨(7803455225119/10000000000000 : ℚ),(48771595157/62500000000 : ℚ)⟩, ⟨(1107362589437/1250000000000 : ℚ),(8858900715497/10000000000000 : ℚ)⟩] }
    { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-84740553353089/80000000000000 : ℚ)]
      slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (31967010501151/16000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-1310133886505001/28030000000000000 : ℚ), (-903233974078777/695000000000000 : ℚ), (-107114744137199/81625000000000 : ℚ)]
      pairSlope := ![(87637842154529/218984375000000 : ℚ), (395482086725299/173750000000000 : ℚ), (1171819531103/510156250000 : ℚ)]
      pairLower := ![(1/8 : ℚ), (211/239 : ℚ), (5099/6016 : ℚ)]
      pairUpper := ![(3711/7264 : ℚ), (343/376 : ℚ), (719/752 : ℚ)]
      anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1513224167019/2500000000000 : ℚ),(6052896668077/10000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(908153707419/1250000000000 : ℚ),(7265229659353/10000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1419752101277/2000000000000 : ℚ),(3549380253193/5000000000000 : ℚ)⟩, ⟨(6345812810059/10000000000000 : ℚ),(317290640503/500000000000 : ℚ)⟩]
      upperPowers := ![⟨(197140834141/1250000000000 : ℚ),(1577126673129/10000000000000 : ℚ)⟩, ⟨(3883848322621/5000000000000 : ℚ),(7767696645243/10000000000000 : ℚ)⟩, ⟨(8839045854959/10000000000000 : ℚ),(110488073187/125000000000 : ℚ)⟩] }
  )
private theorem cell1000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell100LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1000Data) reserveBounds (by decide +kernel)

private def cell1001Data : CertificateTree :=
  (.split 1 (1/32 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-46487101883421/40000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (425004744893823/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1448273160985693/8555000000000000 : ℚ), (-615306037259603/449250000000000 : ℚ), (-18463092507044337/13450000000000000 : ℚ)]
          pairSlope := ![(363673948289621/534687500000000 : ℚ), (42354259099992047/17970000000000000 : ℚ), (62041470593387/26269531250000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (1337/1469 : ℚ), (21567/24064 : ℚ)]
          pairUpper := ![(1903/3352 : ℚ), (44/47 : ℚ), (179/188 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3418169256133/5000000000000 : ℚ),(6836338512267/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3935229119387/5000000000000 : ℚ),(314818329551/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(3877626326631/5000000000000 : ℚ),(7755252653263/10000000000000 : ℚ)⟩, ⟨(297576871601/400000000000 : ℚ),(3719710895013/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2168522344501/10000000000000 : ℚ),(1084261172251/5000000000000 : ℚ)⟩, ⟨(8368700201891/10000000000000 : ℚ),(2092175050473/2500000000000 : ℚ)⟩, ⟨(4379726539623/5000000000000 : ℚ),(8759453079247/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-95037011694839/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (34386967040657/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-57255558440497/342200000000000 : ℚ), (-5047012528811839/3594000000000000 : ℚ), (-236642603948669/168125000000000 : ℚ)]
          pairSlope := ![(8902877821751/13367187500000 : ℚ), (21483327724648621/8985000000000000 : ℚ), (12588586689671/5253906250000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (1337/1469 : ℚ), (21567/24064 : ℚ)]
          pairUpper := ![(1903/3352 : ℚ), (44/47 : ℚ), (179/188 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6788357978201/10000000000000 : ℚ),(3394178989101/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7815219781967/10000000000000 : ℚ),(488451236373/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(3859414604021/5000000000000 : ℚ),(7718829208043/10000000000000 : ℚ)⟩, ⟨(3699391401041/5000000000000 : ℚ),(7398782802083/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2108000164369/10000000000000 : ℚ),(210800016437/1000000000000 : ℚ)⟩, ⟨(1042643317317/1250000000000 : ℚ),(8341146538537/10000000000000 : ℚ)⟩, ⟨(8737994152047/10000000000000 : ℚ),(546124634503/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-245922208075777/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (440368989327279/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-11469515816453361/42370000000000000 : ℚ), (-615306037259603/449250000000000 : ℚ), (-32233372956476839/22095000000000000 : ℚ)]
          pairSlope := ![(110305880883709/124130859375000 : ℚ), (42354259099992047/17970000000000000 : ℚ), (26467614289367/10788574218750 : ℚ)]
          pairLower := ![(51/128 : ℚ), (1337/1469 : ℚ), (88765/96256 : ℚ)]
          pairUpper := ![(1065/1676 : ℚ), (44/47 : ℚ), (91/94 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3616503059937/5000000000000 : ℚ),(57864048959/80000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4077490641919/5000000000000 : ℚ),(8154981283839/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(416814253449/5000000000000 : ℚ),(833628506899/10000000000000 : ℚ)⟩, ⟨(3877626326631/5000000000000 : ℚ),(7755252653263/10000000000000 : ℚ)⟩, ⟨(8035217878707/10000000000000 : ℚ),(2008804469677/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1469853689093/5000000000000 : ℚ),(2939707378187/10000000000000 : ℚ)⟩, ⟨(8368700201891/10000000000000 : ℚ),(2092175050473/2500000000000 : ℚ)⟩, ⟨(9161499337829/10000000000000 : ℚ),(916149933783/1000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-100656462053067/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (178336583629721/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5712983422262839/21185000000000000 : ℚ), (-5047012528811839/3594000000000000 : ℚ), (-5514665620394863/3682500000000000 : ℚ)]
          pairSlope := ![(72545199750707/82753906250000 : ℚ), (21483327724648621/8985000000000000 : ℚ), (17921414743067/7192382812500 : ℚ)]
          pairLower := ![(51/128 : ℚ), (1337/1469 : ℚ), (88765/96256 : ℚ)]
          pairUpper := ![(1065/1676 : ℚ), (44/47 : ℚ), (91/94 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7189747289503/10000000000000 : ℚ),(224679602797/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1621241669361/2000000000000 : ℚ),(4053104173403/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(796142059149/10000000000000 : ℚ),(15922841183/200000000000 : ℚ)⟩, ⟨(3859414604021/5000000000000 : ℚ),(7718829208043/10000000000000 : ℚ)⟩, ⟨(400136675069/500000000000 : ℚ),(8002733501381/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(574761775557/2000000000000 : ℚ),(1436904438893/5000000000000 : ℚ)⟩, ⟨(1042643317317/1250000000000 : ℚ),(8341146538537/10000000000000 : ℚ)⟩, ⟨(9146653591363/10000000000000 : ℚ),(2286663397841/2500000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-8990808309337/8000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (416125205945847/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-807171868459169/4715000000000000 : ℚ), (-25538293202337767/18748000000000000 : ℚ), (-10057165423230991/7600000000000000 : ℚ)]
          pairSlope := ![(40445871240437/58937500000000 : ℚ), (44037058227119243/18748000000000000 : ℚ), (68530670993527/29687500000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (217/239 : ℚ), (10591/12032 : ℚ)]
          pairUpper := ![(1039/1816 : ℚ), (1373/1469 : ℚ), (11351/12032 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3305444231373/5000000000000 : ℚ),(6610888462747/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(770602233233/1000000000000 : ℚ),(7706022332331/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(963112372133/1250000000000 : ℚ),(1540979795413/2000000000000 : ℚ)⟩, ⟨(1771567480407/2500000000000 : ℚ),(7086269921629/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2214364952493/10000000000000 : ℚ),(1107182476247/5000000000000 : ℚ)⟩, ⟨(8332044905429/10000000000000 : ℚ),(833204490543/1000000000000 : ℚ)⟩, ⟨(8544369304469/10000000000000 : ℚ),(854436930447/1000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-91845809009847/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (33647625225049/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-79796783331559/471500000000000 : ℚ), (-8181847942322981/5858750000000000 : ℚ), (-644083409016241/475000000000000 : ℚ)]
          pairSlope := ![(198083685534833/294687500000000 : ℚ), (111673246967922627/46870000000000000 : ℚ), (8685003164249/3710937500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (217/239 : ℚ), (10591/12032 : ℚ)]
          pairUpper := ![(1039/1816 : ℚ), (1373/1469 : ℚ), (11351/12032 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6560414929273/10000000000000 : ℚ),(3280207464637/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7647187551147/10000000000000 : ℚ),(1911796887787/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(3833893501529/5000000000000 : ℚ),(7667787003059/10000000000000 : ℚ)⟩, ⟨(880151961507/1250000000000 : ℚ),(7041215692057/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2153397399607/10000000000000 : ℚ),(269174674951/1250000000000 : ℚ)⟩, ⟨(2075984218213/2500000000000 : ℚ),(8303936872853/10000000000000 : ℚ)⟩, ⟨(532469631437/625000000000 : ℚ),(8519514102993/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-240231073829707/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (433924625567799/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4103130472700477727/14527610000000000000 : ℚ), (-25538293202337767/18748000000000000 : ℚ), (-17821667107674351/12535000000000000 : ℚ)]
          pairSlope := ![(25876976415386133/28374238281250000 : ℚ), (44037058227119243/18748000000000000 : ℚ), (7388205523071/3060302734375 : ℚ)]
          pairLower := ![(10877/26816 : ℚ), (217/239 : ℚ), (43805/48128 : ℚ)]
          pairUpper := ![(585/908 : ℚ), (1373/1469 : ℚ), (5789/6016 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7065619818519/10000000000000 : ℚ),(176640495463/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4017820607109/5000000000000 : ℚ),(8035641214219/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(27337630987/312500000000 : ℚ),(174960838317/2000000000000 : ℚ)⟩, ⟨(963112372133/1250000000000 : ℚ),(1540979795413/2000000000000 : ℚ)⟩, ⟨(7756036590173/10000000000000 : ℚ),(3878018295087/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(381416134489/1250000000000 : ℚ),(3051329075913/10000000000000 : ℚ)⟩, ⟨(8332044905429/10000000000000 : ℚ),(833204490543/1000000000000 : ℚ)⟩, ⟨(9013603487717/10000000000000 : ℚ),(4506801743859/5000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-98284444551577/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (175650627162571/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4090679182541475077/14527610000000000000 : ℚ), (-8181847942322981/5858750000000000 : ℚ), (-18285534554945391/12535000000000000 : ℚ)]
          pairSlope := ![(51094116276368983/56748476562500000 : ℚ), (111673246967922627/46870000000000000 : ℚ), (7500387553394/3060302734375 : ℚ)]
          pairLower := ![(10877/26816 : ℚ), (217/239 : ℚ), (43805/48128 : ℚ)]
          pairUpper := ![(585/908 : ℚ), (1373/1469 : ℚ), (5789/6016 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109692460437/156250000000 : ℚ),(7020317467969/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49900746353/62500000000 : ℚ),(7984119416481/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(418106208219/5000000000000 : ℚ),(836212416439/10000000000000 : ℚ)⟩, ⟨(3833893501529/5000000000000 : ℚ),(7667787003059/10000000000000 : ℚ)⟩, ⟨(7719623913013/10000000000000 : ℚ),(3859811956507/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1492493858201/5000000000000 : ℚ),(2984987716403/10000000000000 : ℚ)⟩, ⟨(2075984218213/2500000000000 : ℚ),(8303936872853/10000000000000 : ℚ)⟩, ⟨(8996285624229/10000000000000 : ℚ),(899628562423/1000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell1001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell100RightLower) (realVector cell10LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell1001Data) reserveBounds (by decide +kernel)

private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  covered_rational_split 2 cell1000Proof cell1001Proof

private def cell101Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-191807328746837/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (75316337182629/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-54012109483257/1061875000000000 : ℚ), (-6338564635650691/5072000000000000 : ℚ), (-12536912514026723/10690000000000000 : ℚ)]
        pairSlope := ![(2894114147579/6636718750000 : ℚ), (11285303990043853/5072000000000000 : ℚ), (67266148638971/31318359375000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (299/341 : ℚ), (2427/3008 : ℚ)]
        pairUpper := ![(2223/4192 : ℚ), (217/239 : ℚ), (22623/24064 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1410348005491/2500000000000 : ℚ),(1128278404393/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6973734924317/10000000000000 : ℚ),(3486867462159/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(7012540543829/10000000000000 : ℚ),(701254054383/1000000000000 : ℚ)⟩, ⟨(3501210863/6250000000 : ℚ),(5601937380801/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1803844553951/10000000000000 : ℚ),(56370142311/312500000000 : ℚ)⟩, ⟨(963112372133/1250000000000 : ℚ),(1540979795413/2000000000000 : ℚ)⟩, ⟨(4232163342293/5000000000000 : ℚ),(8464326684587/10000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-78146648660917/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (151804329739227/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-842686490424389/16990000000000000 : ℚ), (-32439811115041013/25360000000000000 : ℚ), (-51275739678543/42760000000000 : ℚ)]
        pairSlope := ![(224623605120967/530937500000000 : ℚ), (57145581705976379/25360000000000000 : ℚ), (136116178731601/62636718750000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (299/341 : ℚ), (2427/3008 : ℚ)]
        pairUpper := ![(2223/4192 : ℚ), (217/239 : ℚ), (22623/24064 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2790951737889/5000000000000 : ℚ),(5581903475779/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(862524600791/1250000000000 : ℚ),(6900196806329/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(6966605617937/10000000000000 : ℚ),(3483302808969/5000000000000 : ℚ)⟩, ⟨(5542144528153/10000000000000 : ℚ),(2771072264077/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1747531524777/10000000000000 : ℚ),(873765762389/5000000000000 : ℚ)⟩, ⟨(3833893501529/5000000000000 : ℚ),(7667787003059/10000000000000 : ℚ)⟩, ⟨(1054779179667/1250000000000 : ℚ),(8438233437337/10000000000000 : ℚ)⟩] }
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-213573948424539/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (402951007088631/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-974067567386609/5590000000000000 : ℚ), (-1491237296073097/1105000000000000 : ℚ), (-6466428803770231/5200000000000000 : ℚ)]
          pairSlope := ![(243179144915893/349375000000000 : ℚ), (5160882724779007/2210000000000000 : ℚ), (90267101026119/40625000000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (28/31 : ℚ), (5103/6016 : ℚ)]
          pairUpper := ![(607/1048 : ℚ), (223/239 : ℚ), (5623/6016 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6281586718367/10000000000000 : ℚ),(196299584949/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3731027843413/5000000000000 : ℚ),(7462055686827/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(7597139678481/10000000000000 : ℚ),(3798569839241/5000000000000 : ℚ)⟩, ⟨(6412064761009/10000000000000 : ℚ),(641206476101/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1144468930343/5000000000000 : ℚ),(2288937860687/10000000000000 : ℚ)⟩, ⟨(32397301109/39062500000 : ℚ),(1658741816781/2000000000000 : ℚ)⟩, ⟨(4166320689293/5000000000000 : ℚ),(8332641378587/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-87188245629671/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (162757762289837/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-14820860085123/86000000000000 : ℚ), (-3057114869626563/2210000000000000 : ℚ), (-1654635983891437/1300000000000000 : ℚ)]
          pairSlope := ![(18331093619553/26875000000000 : ℚ), (209363369219011/88400000000000 : ℚ), (22854107230503/10156250000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (28/31 : ℚ), (5103/6016 : ℚ)]
          pairUpper := ![(607/1048 : ℚ), (223/239 : ℚ), (5623/6016 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6227731830689/10000000000000 : ℚ),(622773183069/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7398080104083/10000000000000 : ℚ),(1849520026021/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1889643756199/2500000000000 : ℚ),(7558575024797/10000000000000 : ℚ)⟩, ⟨(1589877985039/2500000000000 : ℚ),(6359511940157/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(139205178173/625000000000 : ℚ),(2227282850769/10000000000000 : ℚ)⟩, ⟨(8265024509271/10000000000000 : ℚ),(1033128063659/1250000000000 : ℚ)⟩, ⟨(259516948211/312500000000 : ℚ),(8304542342753/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-231851044980071/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (424331555963589/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-278774841601328321/939058000000000000 : ℚ), (-1491237296073097/1105000000000000 : ℚ), (-5751472456927387/4227500000000000 : ℚ)]
          pairSlope := ![(34564898330917807/36681953125000000 : ℚ), (5160882724779007/2210000000000000 : ℚ), (38799462578377/16513671875000 : ℚ)]
          pairLower := ![(5981/14528 : ℚ), (28/31 : ℚ), (21325/24064 : ℚ)]
          pairUpper := ![(345/524 : ℚ), (223/239 : ℚ), (2877/3008 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1363829676353/2000000000000 : ℚ),(3409574190883/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7857991777103/10000000000000 : ℚ),(491124486069/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(227653080313/2500000000000 : ℚ),(910612321253/10000000000000 : ℚ)⟩, ⟨(7597139678481/10000000000000 : ℚ),(3798569839241/5000000000000 : ℚ)⟩, ⟨(7216178983421/10000000000000 : ℚ),(3608089491711/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1617659401737/5000000000000 : ℚ),(129412752139/400000000000 : ℚ)⟩, ⟨(32397301109/39062500000 : ℚ),(1658741816781/2000000000000 : ℚ)⟩, ⟨(8867219944203/10000000000000 : ℚ),(2216804986051/2500000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-94793619192297/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (171654494557293/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-695488405364897689/2347645000000000000 : ℚ), (-3057114869626563/2210000000000000 : ℚ), (-23585816529665121/16910000000000000 : ℚ)]
          pairSlope := ![(13663098381660093/14672781250000000 : ℚ), (209363369219011/88400000000000 : ℚ), (39357537199829/16513671875000 : ℚ)]
          pairLower := ![(5981/14528 : ℚ), (28/31 : ℚ), (21325/24064 : ℚ)]
          pairUpper := ![(345/524 : ℚ), (223/239 : ℚ), (2877/3008 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(846371599931/1250000000000 : ℚ),(6770972799449/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7802477025331/10000000000000 : ℚ),(1950619256333/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(217771944793/2500000000000 : ℚ),(871087779173/10000000000000 : ℚ)⟩, ⟨(1889643756199/2500000000000 : ℚ),(7558575024797/10000000000000 : ℚ)⟩, ⟨(3586355704659/5000000000000 : ℚ),(7172711409319/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3168410707117/10000000000000 : ℚ),(1584205353559/5000000000000 : ℚ)⟩, ⟨(8265024509271/10000000000000 : ℚ),(1033128063659/1250000000000 : ℚ)⟩, ⟨(2211875056583/2500000000000 : ℚ),(8847500226333/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (5/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-156099780036169/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (330773492666817/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-3080174110683/82250000000000 : ℚ), (-48567667516457/40000000000000 : ℚ), (-9084250143599333/9672500000000000 : ℚ)]
        pairSlope := ![(16899737029081/51406250000000 : ℚ), (69932657518341/32000000000000 : ℚ), (70810097582159/37783203125000 : ℚ)]
        pairLower := ![(1/8 : ℚ), (44/51 : ℚ), (1091/1504 : ℚ)]
        pairUpper := ![(2309/5312 : ℚ), (28/31 : ℚ), (21325/24064 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2295585000531/5000000000000 : ℚ),(4591170001063/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1225087009877/2000000000000 : ℚ),(3062717524693/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(6712476079261/10000000000000 : ℚ),(3356238039631/5000000000000 : ℚ)⟩, ⟨(4202983341627/10000000000000 : ℚ),(1050745835407/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(527251524383/5000000000000 : ℚ),(1054503048767/10000000000000 : ℚ)⟩, ⟨(7597139678481/10000000000000 : ℚ),(3798569839241/5000000000000 : ℚ)⟩, ⟨(7216178983421/10000000000000 : ℚ),(3608089491711/5000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-63356434925753/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (132830846948503/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-85110857221241/2350000000000000 : ℚ), (-198744399209953/160000000000000 : ℚ), (-37005435004475989/38690000000000000 : ℚ)]
        pairSlope := ![(11603752941647/36718750000000 : ℚ), (283146559651653/128000000000000 : ℚ), (8920172350572/4722900390625 : ℚ)]
        pairLower := ![(1/8 : ℚ), (44/51 : ℚ), (1091/1504 : ℚ)]
        pairUpper := ![(2309/5312 : ℚ), (28/31 : ℚ), (21325/24064 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(282841227347/625000000000 : ℚ),(4525459637553/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3018882885193/5000000000000 : ℚ),(6037765770387/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(6663108359231/10000000000000 : ℚ),(104111068113/156250000000 : ℚ)⟩, ⟨(2068028496051/5000000000000 : ℚ),(4136056992103/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1011477282383/10000000000000 : ℚ),(63217330149/625000000000 : ℚ)⟩, ⟨(1889643756199/2500000000000 : ℚ),(7558575024797/10000000000000 : ℚ)⟩, ⟨(3586355704659/5000000000000 : ℚ),(7172711409319/10000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-183518224644211/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (366251255968077/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-99877149960441/750250000000000 : ℚ), (-48567667516457/40000000000000 : ℚ), (-1754996962797483/1565000000000000 : ℚ)]
        pairSlope := ![(9704223050471689/15942812500000000 : ℚ), (69932657518341/32000000000000 : ℚ), (6382079588317/3056640625000 : ℚ)]
        pairLower := ![(1105/4192 : ℚ), (44/51 : ℚ), (4777/6016 : ℚ)]
        pairUpper := ![(1479/2656 : ℚ), (28/31 : ℚ), (11119/12032 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(215903793699/400000000000 : ℚ),(1349398710619/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(271297226643/400000000000 : ℚ),(1695607666519/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(136618878297/5000000000000 : ℚ),(54647551319/2000000000000 : ℚ)⟩, ⟨(6712476079261/10000000000000 : ℚ),(3356238039631/5000000000000 : ℚ)⟩, ⟨(5365225956369/10000000000000 : ℚ),(536522595637/1000000000000 : ℚ)⟩]
        upperPowers := ![⟨(102912536689/500000000000 : ℚ),(2058250733781/10000000000000 : ℚ)⟩, ⟨(7597139678481/10000000000000 : ℚ),(3798569839241/5000000000000 : ℚ)⟩, ⟨(8081004504589/10000000000000 : ℚ),(808100450459/1000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-2988333443173/3200000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (147519281898681/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-7870668161285181/60020000000000000 : ℚ), (-198744399209953/160000000000000 : ℚ), (-717193953111183/626000000000000 : ℚ)]
        pairSlope := ![(18954439230778177/31885625000000000 : ℚ), (283146559651653/128000000000000 : ℚ), (25807365278361/12226562500000 : ℚ)]
        pairLower := ![(1105/4192 : ℚ), (44/51 : ℚ), (4777/6016 : ℚ)]
        pairUpper := ![(1479/2656 : ℚ), (28/31 : ℚ), (11119/12032 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106726194399/200000000000 : ℚ),(5336309719951/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1341084380897/2000000000000 : ℚ),(3352710952243/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(127807919543/5000000000000 : ℚ),(255615839087/10000000000000 : ℚ)⟩, ⟨(6663108359231/10000000000000 : ℚ),(104111068113/156250000000 : ℚ)⟩, ⟨(2651858775349/5000000000000 : ℚ),(5303717550699/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(399774675787/2000000000000 : ℚ),(249859172367/1250000000000 : ℚ)⟩, ⟨(1889643756199/2500000000000 : ℚ),(7558575024797/10000000000000 : ℚ)⟩, ⟨(8049181942013/10000000000000 : ℚ),(4024590971007/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 1 (3/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-199201334389943/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (385657827492879/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-190290772089339/1077500000000000 : ℚ), (-30990472739575231/23260000000000000 : ℚ), (-1398891913244123/1215000000000000 : ℚ)]
          pairSlope := ![(47380867812333/67343750000000 : ℚ), (10776557806576881/4652000000000000 : ℚ), (4022120957033/1898437500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (581/647 : ℚ), (9821/12032 : ℚ)]
          pairUpper := ![(463/792 : ℚ), (317/341 : ℚ), (2759/3008 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5858862776173/10000000000000 : ℚ),(2929431388087/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3570905810119/5000000000000 : ℚ),(7141811620239/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(7478835823783/10000000000000 : ℚ),(934854477973/1250000000000 : ℚ)⟩, ⟨(2889869965421/5000000000000 : ℚ),(5779739930843/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2346987007651/10000000000000 : ℚ),(586746751913/2500000000000 : ℚ)⟩, ⟨(2052878249707/2500000000000 : ℚ),(8211512998829/10000000000000 : ℚ)⟩, ⟨(7919165971817/10000000000000 : ℚ),(3959582985909/5000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-16243200472973/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (155571958185919/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-15060548205909/86200000000000 : ℚ), (-3175853692013517/2326000000000000 : ℚ), (-14297925160702103/12150000000000000 : ℚ)]
          pairSlope := ![(928947253707/1346875000000 : ℚ), (42682942659643/18171875000000 : ℚ), (50846180746723/23730468750000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (581/647 : ℚ), (9821/12032 : ℚ)]
          pairUpper := ![(463/792 : ℚ), (317/341 : ℚ), (2759/3008 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(290057151303/500000000000 : ℚ),(5801143026061/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3535726322407/5000000000000 : ℚ),(1414290528963/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1859677347031/2500000000000 : ℚ),(11901935021/16000000000 : ℚ)⟩, ⟨(1430339723641/2500000000000 : ℚ),(1144271778913/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2284827808649/10000000000000 : ℚ),(45696556173/200000000000 : ℚ)⟩, ⟨(2045400875671/2500000000000 : ℚ),(1636320700537/2000000000000 : ℚ)⟩, ⟨(3942513080191/5000000000000 : ℚ),(7885026160383/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-220967444250429/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (411678495254349/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-321876800675801309/1028365000000000000 : ℚ), (-30990472739575231/23260000000000000 : ℚ), (-51293883965333277/39770000000000000 : ℚ)]
          pairSlope := ![(1954083497515677/2008525390625000 : ℚ), (10776557806576881/4652000000000000 : ℚ), (8828254628279/3883789062500 : ℚ)]
          pairLower := ![(3533/8384 : ℚ), (581/647 : ℚ), (41495/48128 : ℚ)]
          pairUpper := ![(265/396 : ℚ), (317/341 : ℚ), (1421/1504 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50773769359/78125000000 : ℚ),(6499042477953/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7623675838043/10000000000000 : ℚ),(1905918959511/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(193954289409/2000000000000 : ℚ),(484885723523/5000000000000 : ℚ)⟩, ⟨(7478835823783/10000000000000 : ℚ),(934854477973/1250000000000 : ℚ)⟩, ⟨(418788255753/625000000000 : ℚ),(6700612092049/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3380546060373/10000000000000 : ℚ),(1690273030187/5000000000000 : ℚ)⟩, ⟨(2052878249707/2500000000000 : ℚ),(8211512998829/10000000000000 : ℚ)⟩, ⟨(4289482070309/5000000000000 : ℚ),(8578964140619/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-18052678778601/16000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (166387750450031/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-321510816560980297/1028365000000000000 : ℚ), (-3175853692013517/2326000000000000 : ℚ), (-13133922901145373/9942500000000000 : ℚ)]
          pairSlope := ![(483210069835383/502131347656250 : ℚ), (42682942659643/18171875000000 : ℚ), (44733064632153/19418945312500 : ℚ)]
          pairLower := ![(3533/8384 : ℚ), (581/647 : ℚ), (41495/48128 : ℚ)]
          pairUpper := ![(265/396 : ℚ), (317/341 : ℚ), (1421/1504 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(644738527807/1000000000000 : ℚ),(6447385278071/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(756307956591/1000000000000 : ℚ),(7563079565911/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(928761087613/10000000000000 : ℚ),(464380543807/5000000000000 : ℚ)⟩, ⟨(1859677347031/2500000000000 : ℚ),(11901935021/16000000000 : ℚ)⟩, ⟨(6651113735933/10000000000000 : ℚ),(3325556867967/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3313327705661/10000000000000 : ℚ),(1656663852831/5000000000000 : ℚ)⟩, ⟨(2045400875671/2500000000000 : ℚ),(1636320700537/2000000000000 : ℚ)⟩, ⟨(8554648401131/10000000000000 : ℚ),(2138662100283/2500000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-9397337125177/40000000000000 : ℚ), (-17/10 : ℚ), (-185453400353189/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (155318972283999/200000000000000 : ℚ), (27/10 : ℚ), (368678204983899/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-654979771050757/3670000000000000 : ℚ), (-3646325739142229/2776250000000000 : ℚ), (-1847577209707467/1737500000000000 : ℚ)]
          pairSlope := ![(162749418857657/229375000000000 : ℚ), (3186893758988187/1388125000000000 : ℚ), (54770720241481/27148437500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (91/102 : ℚ), (2359/3008 : ℚ)]
          pairUpper := ![(391/664 : ℚ), (599/647 : ℚ), (5413/6016 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(86372583871/625000000000 : ℚ),(1381961341937/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1363627943773/2500000000000 : ℚ),(5454511775093/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1438138632259/5000000000000 : ℚ),(2876277264519/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(213355442699/312500000000 : ℚ),(6827374166369/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(7348374738223/10000000000000 : ℚ),(459273421139/625000000000 : ℚ)⟩, ⟨(5188183094247/10000000000000 : ℚ),(648522886781/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1196722440981/5000000000000 : ℚ),(2393444881963/10000000000000 : ℚ)⟩, ⟨(8121025284391/10000000000000 : ℚ),(1015128160549/1250000000000 : ℚ)⟩, ⟨(7518852040693/10000000000000 : ℚ),(3759426020347/5000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-18651217539259/80000000000000 : ℚ), (-7/4 : ℚ), (-75510792496031/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (2440038494333/3200000000000 : ℚ), (11/4 : ℚ), (148525661153683/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-64813764442791/367000000000000 : ℚ), (-29885666867687653/22210000000000000 : ℚ), (-1508534021408729/1390000000000000 : ℚ)]
          pairSlope := ![(39896740983813/57343750000000 : ℚ), (12921929303552709/5552500000000000 : ℚ), (11062538249703/5429687500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (91/102 : ℚ), (2359/3008 : ℚ)]
          pairUpper := ![(391/664 : ℚ), (599/647 : ℚ), (5413/6016 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1332229824231/10000000000000 : ℚ),(166528728029/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5393628035429/10000000000000 : ℚ),(539362803543/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(2772771016287/10000000000000 : ℚ),(86649094259/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1687791604019/2500000000000 : ℚ),(6751166416077/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(913320844473/1250000000000 : ℚ),(1461313351157/2000000000000 : ℚ)⟩, ⟨(640689804033/1250000000000 : ℚ),(1025103686453/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2330901195293/10000000000000 : ℚ),(1165450597647/5000000000000 : ℚ)⟩, ⟨(4044892593989/5000000000000 : ℚ),(8089785187979/10000000000000 : ℚ)⟩, ⟨(3739624987377/5000000000000 : ℚ),(1495849994951/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-97198793902021/200000000000000 : ℚ), (-17/10 : ℚ), (-210411244731401/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (245465130964707/200000000000000 : ℚ), (27/10 : ℚ), (399183578084943/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-38775371064867891/118990000000000000 : ℚ), (-3646325739142229/2776250000000000 : ℚ), (-4652930383642303/3810000000000000 : ℚ)]
          pairSlope := ![(463405652697447/464804687500000 : ℚ), (3186893758988187/1388125000000000 : ℚ), (32708976345193/14882812500000 : ℚ)]
          pairLower := ![(247/576 : ℚ), (91/102 : ℚ), (10085/12032 : ℚ)]
          pairUpper := ![(225/332 : ℚ), (599/647 : ℚ), (2807/3008 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(142939402797/500000000000 : ℚ),(2858788055941/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(618856602151/1000000000000 : ℚ),(6188566021511/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(227282528671/500000000000 : ℚ),(4545650573421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3696144241527/5000000000000 : ℚ),(1478457696611/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(508289423393/5000000000000 : ℚ),(1016578846787/10000000000000 : ℚ)⟩, ⟨(7348374738223/10000000000000 : ℚ),(459273421139/625000000000 : ℚ)⟩, ⟨(6208873536051/10000000000000 : ℚ),(1552218384013/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(349800135119/1000000000000 : ℚ),(3498001351191/10000000000000 : ℚ)⟩, ⟨(8121025284391/10000000000000 : ℚ),(1015128160549/1250000000000 : ℚ)⟩, ⟨(1037085067101/1250000000000 : ℚ),(8296680536809/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-39105630297311/80000000000000 : ℚ), (-7/4 : ℚ), (-85873392469631/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (97712027433141/80000000000000 : ℚ), (11/4 : ℚ), (161191502601547/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2422452445577353/7436875000000000 : ℚ), (-29885666867687653/22210000000000000 : ℚ), (-357063511118423/285750000000000 : ℚ)]
          pairSlope := ![(1834764499847349/1859218750000000 : ℚ), (12921929303552709/5552500000000000 : ℚ), (4967255104681/2232421875000 : ℚ)]
          pairLower := ![(247/576 : ℚ), (91/102 : ℚ), (10085/12032 : ℚ)]
          pairUpper := ![(225/332 : ℚ), (599/647 : ℚ), (2807/3008 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2793259306949/10000000000000 : ℚ),(55865186139/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6133813747829/10000000000000 : ℚ),(613381374783/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(888291158483/2000000000000 : ℚ),(138795493513/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(228965202559/312500000000 : ℚ),(7326886481889/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3045122819/31250000000 : ℚ),(974439302081/10000000000000 : ℚ)⟩, ⟨(913320844473/1250000000000 : ℚ),(1461313351157/2000000000000 : ℚ)⟩, ⟨(6154314955259/10000000000000 : ℚ),(307715747763/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3430616678047/10000000000000 : ℚ),(107206771189/312500000000 : ℚ)⟩, ⟨(4044892593989/5000000000000 : ℚ),(8089785187979/10000000000000 : ℚ)⟩, ⟨(8268040531719/10000000000000 : ℚ),(206701013293/250000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 2 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1/4,0] : Fin 4 → ℝ) i) ((![0,1/4,1/2,1/2] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,0,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![0,1/4,1/2,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,0,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![0,1/4,1/2,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace0Part001
end

section
namespace HlawkaHalfMinSixRelativeFace1Part004
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (6/53 : ℚ)
private def reserve : ℚ := (1/50 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 0 (3/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (0 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 2 (-5/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (7/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (7/8 : ℚ)

private def cell0Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-34752916799221/200000000000000 : ℚ), (-17/10 : ℚ), (-28734343261143/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (-128455701024501/200000000000000 : ℚ), (27/10 : ℚ), (-22791991670199/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10541573296687/10507812500000 : ℚ), (-287386506262719/2367500000000000 : ℚ), (-600850661213681/2925000000000000 : ℚ)]
          pairSlope := ![(-21049385796687/10507812500000 : ℚ), (-43564815791301/73984375000000 : ℚ), (11196175046586557/12796875000000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-105/188 : ℚ), (35/131 : ℚ)]
          pairUpper := ![(-547/816 : ℚ), (-733/3008 : ℚ), (245/332 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(845127742973/10000000000000 : ℚ),(422563871487/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2378809278231/10000000000000 : ℚ),(297351159779/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(527592399773/2500000000000 : ℚ),(2110369599093/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2074841445131/10000000000000 : ℚ),(518710361283/2500000000000 : ℚ)⟩, ⟨(283368271773/10000000000000 : ℚ),(141684135887/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3396271122607/10000000000000 : ℚ),(212266945163/625000000000 : ℚ)⟩, ⟨(44203899313/2000000000000 : ℚ),(110509748283/5000000000000 : ℚ)⟩, ⟨(4402259119409/10000000000000 : ℚ),(440225911941/1000000000000 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-13718227955877/80000000000000 : ℚ), (-7/4 : ℚ), (-11302605930011/80000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (-50169519381421/80000000000000 : ℚ), (11/4 : ℚ), (-44351610507303/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-17209466469811/16812500000000 : ℚ), (-1131199910967321/9470000000000000 : ℚ), (-9345758572313/45703125000000 : ℚ)]
          pairSlope := ![(-34021966469811/16812500000000 : ℚ), (-85038523148297/147968750000000 : ℚ), (44259695736272201/51187500000000000 : ℚ)]
          pairLower := ![(-1 : ℚ), (-105/188 : ℚ), (35/131 : ℚ)]
          pairUpper := ![(-547/816 : ℚ), (-733/3008 : ℚ), (245/332 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(807328994999/10000000000000 : ℚ),(161465799/2000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(456086539831/2000000000000 : ℚ),(570108174789/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1007991147893/5000000000000 : ℚ),(2015982295787/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503821266899/2500000000000 : ℚ),(2015285067597/10000000000000 : ℚ)⟩, ⟨(265271784491/10000000000000 : ℚ),(66317946123/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(3329026182389/10000000000000 : ℚ),(332902618239/1000000000000 : ℚ)⟩, ⟨(41190957569/2000000000000 : ℚ),(102977393923/5000000000000 : ℚ)⟩, ⟨(1083969370207/2500000000000 : ℚ),(4335877480829/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-11916717773779/200000000000000 : ℚ), (-17/10 : ℚ), (-1841248601031/40000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (-65475638515089/200000000000000 : ℚ), (27/10 : ℚ), (-55656320703669/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-327698452769983/642500000000000 : ℚ), (-112170371367307/3578000000000000 : ℚ), (-523501848914621/1830000000000000 : ℚ)]
          pairSlope := ![(-53420807734779/40156250000000 : ℚ), (-41630536118563/139765625000000 : ℚ), (922499412215389/915000000000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-2481/6016 : ℚ), (44/131 : ℚ)]
          pairUpper := ![(-203/408 : ℚ), (-173/1504 : ℚ), (127/166 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(270771853091/10000000000000 : ℚ),(67692963273/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(1212511824353/10000000000000 : ℚ),(606255912177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1030672605623/10000000000000 : ℚ),(128834075703/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(36594946821/400000000000 : ℚ),(457436835263/5000000000000 : ℚ)⟩, ⟨(131410399899/2500000000000 : ℚ),(525641599597/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1518647089051/10000000000000 : ℚ),(379661772263/2500000000000 : ℚ)⟩, ⟨(1819848931/625000000000 : ℚ),(29117582897/10000000000000 : ℚ)⟩, ⟨(4852641509739/10000000000000 : ℚ),(242632075487/500000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-4611639605647/80000000000000 : ℚ), (-7/4 : ℚ), (-3545730246209/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (-25070226118641/80000000000000 : ℚ), (11/4 : ℚ), (-21208871121361/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-41293525825749/80312500000000 : ℚ), (-422522736451/13976562500000 : ℚ), (-13345717802593999/46665000000000000 : ℚ)]
          pairSlope := ![(-213332965144917/160625000000000 : ℚ), (-39908004402691/139765625000000 : ℚ), (23324552199166823/23332500000000000 : ℚ)]
          pairLower := ![(-13/16 : ℚ), (-2481/6016 : ℚ), (44/131 : ℚ)]
          pairUpper := ![(-203/408 : ℚ), (-173/1504 : ℚ), (127/166 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63316611539/2500000000000 : ℚ),(253266446157/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(227911146533/2000000000000 : ℚ),(569777866333/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(38561583857/400000000000 : ℚ),(482019798213/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(27351244863/312500000000 : ℚ),(875239835617/10000000000000 : ℚ)⟩, ⟨(497735706569/10000000000000 : ℚ),(49773570657/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1466556015961/10000000000000 : ℚ),(733278007981/5000000000000 : ℚ)⟩, ⟨(26133358963/10000000000000 : ℚ),(6533339741/2500000000000 : ℚ)⟩, ⟨(4788097556871/10000000000000 : ℚ),(598512194609/1250000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-13/16 : ℚ)
      (.cell
        { offset := ![(-260644502897461/200000000000000 : ℚ), (-11842515503427/40000000000000 : ℚ), (-17/10 : ℚ), (-12310419136509/200000000000000 : ℚ)]
          slope := ![(-456788743414569/200000000000000 : ℚ), (179665204476771/200000000000000 : ℚ), (27/10 : ℚ), (-66829422949677/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-109817272666990113/184234000000000000 : ℚ), (-287386506262719/2367500000000000 : ℚ), (-223962049114841/240000000000000 : ℚ)]
          pairSlope := ![(-16884962223694323/11514625000000000 : ℚ), (-43564815791301/73984375000000 : ℚ), (463962049114841/240000000000000 : ℚ)]
          pairLower := ![(-293/341 : ℚ), (-105/188 : ℚ), (83/131 : ℚ)]
          pairUpper := ![(-431/816 : ℚ), (-733/3008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1741546397561/10000000000000 : ℚ),(870773198781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11314723471/312500000000 : ℚ),(362071151073/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(831783354059/2500000000000 : ℚ),(3327133416237/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49503276259/400000000000 : ℚ),(309395476619/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3319523565007/5000000000000 : ℚ),(1327809426003/2000000000000 : ℚ)⟩, ⟨(2074841445131/10000000000000 : ℚ),(518710361283/2500000000000 : ℚ)⟩, ⟨(2916609937177/10000000000000 : ℚ),(1458304968589/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1784535536749/10000000000000 : ℚ),(7138142147/40000000000 : ℚ)⟩, ⟨(44203899313/2000000000000 : ℚ),(110509748283/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-106797254831733/80000000000000 : ℚ), (-23605126196397/80000000000000 : ℚ), (-7/4 : ℚ), (-953373228911/16000000000000 : ℚ)]
          slope := ![(-185185387688499/80000000000000 : ℚ), (70865709348621/80000000000000 : ℚ), (11/4 : ℚ), (-5120797785543/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-138778714319296169/230292500000000000 : ℚ), (-1131199910967321/9470000000000000 : ℚ), (-228271765515983/240000000000000 : ℚ)]
          pairSlope := ![(-84527154098359863/57573125000000000 : ℚ), (-85038523148297/147968750000000 : ℚ), (468271765515983/240000000000000 : ℚ)]
          pairLower := ![(-293/341 : ℚ), (-105/188 : ℚ), (83/131 : ℚ)]
          pairUpper := ![(-431/816 : ℚ), (-733/3008 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(843040221299/5000000000000 : ℚ),(1686080442599/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68098087779/2000000000000 : ℚ),(21280652431/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(644233721351/2000000000000 : ℚ),(805292151689/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(290954419633/2500000000000 : ℚ),(1163817678533/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(6588877204123/10000000000000 : ℚ),(1647219301031/2500000000000 : ℚ)⟩, ⟨(503821266899/2500000000000 : ℚ),(2015285067597/10000000000000 : ℚ)⟩, ⟨(2850812740213/10000000000000 : ℚ),(1425406370107/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(172848078653/1000000000000 : ℚ),(1728480786531/10000000000000 : ℚ)⟩, ⟨(41190957569/2000000000000 : ℚ),(102977393923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-74642077975883/200000000000000 : ℚ), (-17/10 : ℚ), (-2640639461639/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (207867060019737/200000000000000 : ℚ), (27/10 : ℚ), (-25352464135833/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-60127611130752923/219012500000000000 : ℚ), (-112170371367307/3578000000000000 : ℚ), (-217191859485767/217500000000000 : ℚ)]
          pairSlope := ![(-50721261113544681/54753125000000000 : ℚ), (-41630536118563/139765625000000 : ℚ), (434691859485767/217500000000000 : ℚ)]
          pairLower := ![(-3737/5456 : ℚ), (-2481/6016 : ℚ), (175/262 : ℚ)]
          pairUpper := ![(-151/408 : ℚ), (-173/1504 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77665866517/10000000000000 : ℚ),(38832933259/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(769878000073/2000000000000 : ℚ),(1924695000183/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(469490076589/10000000000000 : ℚ),(46949007659/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(899894497771/2500000000000 : ℚ),(719915598217/2000000000000 : ℚ)⟩, ⟨(36594946821/400000000000 : ℚ),(457436835263/5000000000000 : ℚ)⟩, ⟨(672696612257/2000000000000 : ℚ),(1681741530643/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(683054437893/10000000000000 : ℚ),(341527218947/5000000000000 : ℚ)⟩, ⟨(1819848931/625000000000 : ℚ),(29117582897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-29883983261241/80000000000000 : ℚ), (-7/4 : ℚ), (-993775799237/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (82341777753037/80000000000000 : ℚ), (11/4 : ℚ), (-9440158513357/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-119937037489713639/438025000000000000 : ℚ), (-422522736451/13976562500000 : ℚ), (-73864224000163/72500000000000 : ℚ)]
          pairSlope := ![(-6265480711003503/6844140625000000 : ℚ), (-39908004402691/139765625000000 : ℚ), (146364224000163/72500000000000 : ℚ)]
          pairLower := ![(-3737/5456 : ℚ), (-2481/6016 : ℚ), (175/262 : ℚ)]
          pairUpper := ![(-151/408 : ℚ), (-173/1504 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35491992829/5000000000000 : ℚ),(70983985659/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3742808079683/10000000000000 : ℚ),(935702019921/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(429098114243/10000000000000 : ℚ),(107274528561/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3532108408097/10000000000000 : ℚ),(1766054204049/5000000000000 : ℚ)⟩, ⟨(27351244863/312500000000 : ℚ),(875239835617/10000000000000 : ℚ)⟩, ⟨(3296295083961/10000000000000 : ℚ),(1648147541981/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(649936843033/10000000000000 : ℚ),(324968421517/5000000000000 : ℚ)⟩, ⟨(26133358963/10000000000000 : ℚ),(6533339741/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell0Data) reserveBounds (by decide +kernel)

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (-13/16 : ℚ)
    (.cell
      { offset := ![(-260644502897461/200000000000000 : ℚ), (-34752916799221/200000000000000 : ℚ), (-17/10 : ℚ), (-14061856434199/40000000000000 : ℚ)]
        slope := ![(-456788743414569/200000000000000 : ℚ), (-128455701024501/200000000000000 : ℚ), (27/10 : ℚ), (-200185919141499/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-221633781008003/214875000000000 : ℚ), (-1418871973860577/3998000000000000 : ℚ), (0 : ℚ)]
        pairSlope := ![(-436508781008003/214875000000000 : ℚ), (-169040725443033/156171875000000 : ℚ), (220308140514233/437500000000000 : ℚ)]
        pairLower := ![(-1 : ℚ), (-35/47 : ℚ), (0 : ℚ)]
        pairUpper := ![(-3737/5456 : ℚ), (-2481/6016 : ℚ), (175/262 : ℚ)]
        anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(51107230587/500000000000 : ℚ),(1022144611741/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2067920063851/10000000000000 : ℚ),(516980015963/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(2378809278231/10000000000000 : ℚ),(297351159779/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(231696665673/625000000000 : ℚ),(3707146650769/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1127871212541/2500000000000 : ℚ),(902296970033/2000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
        upperPowers := ![⟨(899894497771/2500000000000 : ℚ),(719915598217/2000000000000 : ℚ)⟩, ⟨(36594946821/400000000000 : ℚ),(457436835263/5000000000000 : ℚ)⟩, ⟨(672696612257/2000000000000 : ℚ),(1681741530643/5000000000000 : ℚ)⟩] }
      { offset := ![(-106797254831733/80000000000000 : ℚ), (-13718227955877/80000000000000 : ℚ), (-7/4 : ℚ), (-28118133052503/80000000000000 : ℚ)]
        slope := ![(-185185387688499/80000000000000 : ℚ), (-50169519381421/80000000000000 : ℚ), (11/4 : ℚ), (-3168452040369/3200000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-565588016419291/537187500000000 : ℚ), (-7108144958069837/19990000000000000 : ℚ), (0 : ℚ)]
        pairSlope := ![(-1102775516419291/537187500000000 : ℚ), (-8390048796957/7808593750000 : ℚ), (215907327999511/437500000000000 : ℚ)]
        pairLower := ![(-1 : ℚ), (-35/47 : ℚ), (0 : ℚ)]
        pairUpper := ![(-3737/5456 : ℚ), (-2481/6016 : ℚ), (175/262 : ℚ)]
        anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(489936712709/5000000000000 : ℚ),(979873425419/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2008438075177/10000000000000 : ℚ),(1004219037589/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(456086539831/2000000000000 : ℚ),(570108174789/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3600513682237/10000000000000 : ℚ),(1800256841119/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1111368341559/2500000000000 : ℚ),(4445473366237/10000000000000 : ℚ)⟩, ⟨(0 : ℚ),(0 : ℚ)⟩]
        upperPowers := ![⟨(3532108408097/10000000000000 : ℚ),(1766054204049/5000000000000 : ℚ)⟩, ⟨(27351244863/312500000000 : ℚ),(875239835617/10000000000000 : ℚ)⟩, ⟨(3296295083961/10000000000000 : ℚ),(1648147541981/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-139392411930381/200000000000000 : ℚ), (-11916717773779/200000000000000 : ℚ), (-17/10 : ℚ), (-29540966096231/200000000000000 : ℚ)]
        slope := ![(-61603603021899/40000000000000 : ℚ), (-65475638515089/200000000000000 : ℚ), (27/10 : ℚ), (-115963838513271/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-271347198462647/514687500000000 : ℚ), (-1358976019576247/9470000000000000 : ℚ), (-732084823978691/12755000000000000 : ℚ)]
        pairSlope := ![(-1738945529387/1286718750000 : ℚ), (-47672748171501/73984375000000 : ℚ), (502309725393997/797187500000000 : ℚ)]
        pairLower := ![(-13/16 : ℚ), (-437/752 : ℚ), (3/32 : ℚ)]
        pairUpper := ![(-1393/2728 : ℚ), (-801/3008 : ℚ), (92/131 : ℚ)]
        anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(350491699227/10000000000000 : ℚ),(87622924807/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(173770388801/2000000000000 : ℚ),(434425972003/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(1212511824353/10000000000000 : ℚ),(606255912177/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1073739245493/5000000000000 : ℚ),(2147478490987/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1154733365021/5000000000000 : ℚ),(2309466730043/10000000000000 : ℚ)⟩, ⟨(8380934579/5000000000000 : ℚ),(16761869159/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(1628876756767/10000000000000 : ℚ),(50902398649/312500000000 : ℚ)⟩, ⟨(70209787069/2500000000000 : ℚ),(280839148277/10000000000000 : ℚ)⟩, ⟨(770237450769/2000000000000 : ℚ),(1925593626923/5000000000000 : ℚ)⟩] }
      { offset := ![(-56456915160139/80000000000000 : ℚ), (-4611639605647/80000000000000 : ℚ), (-7/4 : ℚ), (-11625848535711/80000000000000 : ℚ)]
        slope := ![(-123433752399771/80000000000000 : ℚ), (-25070226118641/80000000000000 : ℚ), (11/4 : ℚ), (-45154636572573/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1459579511307587/2745000000000000 : ℚ), (-1340871710888913/9470000000000000 : ℚ), (-721584091300213/12755000000000000 : ℚ)]
        pairSlope := ![(-92627152310363/68625000000000 : ℚ), (-9328418202457/14796875000000 : ℚ), (246859145668431/398593750000000 : ℚ)]
        pairLower := ![(-13/16 : ℚ), (-437/752 : ℚ), (3/32 : ℚ)]
        pairUpper := ![(-1393/2728 : ℚ), (-801/3008 : ℚ), (92/131 : ℚ)]
        anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(329402828973/10000000000000 : ℚ),(164701414487/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(830417752549/10000000000000 : ℚ),(16608355051/200000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(227911146533/2000000000000 : ℚ),(569777866333/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2052483480571/10000000000000 : ℚ),(513120870143/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(112381518083/500000000000 : ℚ),(2247630361661/10000000000000 : ℚ)⟩, ⟨(14890902159/10000000000000 : ℚ),(186136277/125000000000 : ℚ)⟩]
        upperPowers := ![⟨(1575047166383/10000000000000 : ℚ),(98440447899/625000000000 : ℚ)⟩, ⟨(5257210627/200000000000 : ℚ),(262860531351/10000000000000 : ℚ)⟩, ⟨(3783732820761/10000000000000 : ℚ),(1891866410381/5000000000000 : ℚ)⟩] }
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-13/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (-13/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (15/16 : ℚ)
    (.cell
      { offset := ![(-260644502897461/200000000000000 : ℚ), (-11842515503427/40000000000000 : ℚ), (-17/10 : ℚ), (-30736404920919/200000000000000 : ℚ)]
        slope := ![(-456788743414569/200000000000000 : ℚ), (179665204476771/200000000000000 : ℚ), (27/10 : ℚ), (-118896775786233/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-2599759437796688563/4025930000000000000 : ℚ), (-4218607211084587/14390000000000000 : ℚ), (-31819850163779/38400000000000 : ℚ)]
        pairSlope := ![(-192336451712713891/125810312500000000 : ℚ), (-104856989068787/112421875000000 : ℚ), (70219850163779/38400000000000 : ℚ)]
        pairLower := ![(-207/239 : ℚ), (-245/376 : ℚ), (131/227 : ℚ)]
        pairUpper := ![(-3041/5456 : ℚ), (-2481/6016 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1741546397561/10000000000000 : ℚ),(870773198781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(904011909437/10000000000000 : ℚ),(452005954719/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(831783354059/2500000000000 : ℚ),(3327133416237/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2201792144189/10000000000000 : ℚ),(220179214419/1000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(67833714651/100000000000 : ℚ),(6783371465101/10000000000000 : ℚ)⟩, ⟨(1572936718973/5000000000000 : ℚ),(3145873437947/10000000000000 : ℚ)⟩, ⟨(1133268162787/5000000000000 : ℚ),(90661453023/400000000000 : ℚ)⟩]
        upperPowers := ![⟨(1031700312941/5000000000000 : ℚ),(2063400625883/10000000000000 : ℚ)⟩, ⟨(36594946821/400000000000 : ℚ),(457436835263/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-106797254831733/80000000000000 : ℚ), (-23605126196397/80000000000000 : ℚ), (-7/4 : ℚ), (-12105203069047/80000000000000 : ℚ)]
        slope := ![(-185185387688499/80000000000000 : ℚ), (70865709348621/80000000000000 : ℚ), (11/4 : ℚ), (-46330703038103/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-2631575691310184469/4025930000000000000 : ℚ), (-210429740281583/719500000000000 : ℚ), (-404723071038121/480000000000000 : ℚ)]
        pairSlope := ![(-385557515149184521/251620625000000000 : ℚ), (-103586880962101/112421875000000 : ℚ), (884723071038121/480000000000000 : ℚ)]
        pairLower := ![(-207/239 : ℚ), (-245/376 : ℚ), (131/227 : ℚ)]
        pairUpper := ![(-3041/5456 : ℚ), (-2481/6016 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(843040221299/5000000000000 : ℚ),(1686080442599/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(864657362073/10000000000000 : ℚ),(432328681037/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(644233721351/2000000000000 : ℚ),(805292151689/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1052970523593/5000000000000 : ℚ),(2105941047187/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3367396271821/5000000000000 : ℚ),(6734792543643/10000000000000 : ℚ)⟩, ⟨(3079216026299/10000000000000 : ℚ),(30792160263/100000000000 : ℚ)⟩, ⟨(2205083074553/10000000000000 : ℚ),(1102541537277/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2003967439663/10000000000000 : ℚ),(125247964979/625000000000 : ℚ)⟩, ⟨(27351244863/312500000000 : ℚ),(875239835617/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-260644502897461/200000000000000 : ℚ), (-11842515503427/40000000000000 : ℚ), (-17/10 : ℚ), (-49343607099017/200000000000000 : ℚ)]
        slope := ![(-456788743414569/200000000000000 : ℚ), (179665204476771/200000000000000 : ℚ), (27/10 : ℚ), (-160179881304717/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-182442795705284989/271855000000000000 : ℚ), (-2683269952999177/5966000000000000 : ℚ), (-1730534741659/2500000000000 : ℚ)]
        pairSlope := ![(-13270926690944769/8495468750000000 : ℚ), (-140969098932231/116523437500000 : ℚ), (4230534741659/2500000000000 : ℚ)]
        pairLower := ![(-41/47 : ℚ), (-35/47 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(-2179/3824 : ℚ), (-5977/12032 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(1741546397561/10000000000000 : ℚ),(870773198781/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(725641280867/5000000000000 : ℚ),(290256512347/2000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(8459050803973/10000000000000 : ℚ),(4229525401987/5000000000000 : ℚ)⟩, ⟨(831783354059/2500000000000 : ℚ),(3327133416237/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(593258819647/2000000000000 : ℚ),(741573524559/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(6915955603969/10000000000000 : ℚ),(691595560397/1000000000000 : ℚ)⟩, ⟨(1127871212541/2500000000000 : ℚ),(902296970033/2000000000000 : ℚ)⟩, ⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2190262844797/10000000000000 : ℚ),(1095131422399/5000000000000 : ℚ)⟩, ⟨(1512142319691/10000000000000 : ℚ),(378035579923/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-106797254831733/80000000000000 : ℚ), (-23605126196397/80000000000000 : ℚ), (-7/4 : ℚ), (-156836408319/640000000000 : ℚ)]
        slope := ![(-185185387688499/80000000000000 : ℚ), (70865709348621/80000000000000 : ℚ), (11/4 : ℚ), (-12593422464381/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-11549616405530613/16990937500000000 : ℚ), (-13487575997738709/29830000000000000 : ℚ), (-1756745553123/2500000000000 : ℚ)]
        pairSlope := ![(-13309312540563319/8495468750000000 : ℚ), (-70154904202763/58261718750000 : ℚ), (4256745553123/2500000000000 : ℚ)]
        pairLower := ![(-41/47 : ℚ), (-35/47 : ℚ), (1/2 : ℚ)]
        pairUpper := ![(-2179/3824 : ℚ), (-5977/12032 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(843040221299/5000000000000 : ℚ),(1686080442599/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56013002971/400000000000 : ℚ),(350081268569/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2104379405551/2500000000000 : ℚ),(1683503524441/2000000000000 : ℚ)⟩, ⟨(644233721351/2000000000000 : ℚ),(805292151689/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2862141469177/10000000000000 : ℚ),(1431070734589/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(6868888973791/10000000000000 : ℚ),(214652780431/312500000000 : ℚ)⟩, ⟨(1111368341559/2500000000000 : ℚ),(4445473366237/10000000000000 : ℚ)⟩, ⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(2129527257219/10000000000000 : ℚ),(106476362861/500000000000 : ℚ)⟩, ⟨(730079146889/5000000000000 : ℚ),(1460158293779/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 0 (15/16 : ℚ)
    (.cell
      { offset := ![(-139392411930381/200000000000000 : ℚ), (-74642077975883/200000000000000 : ℚ), (-17/10 : ℚ), (-10094878836679/200000000000000 : ℚ)]
        slope := ![(-61603603021899/40000000000000 : ℚ), (207867060019737/200000000000000 : ℚ), (27/10 : ℚ), (-58980905714043/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-1165688242239771447/3845450000000000000 : ℚ), (-3166328403041539/27730000000000000 : ℚ), (-784395566213471/870000000000000 : ℚ)]
        pairSlope := ![(-233676446443420871/240340625000000000 : ℚ), (-246260634283/460937500000 : ℚ), (1654395566213471/870000000000000 : ℚ)]
        pairLower := ![(-2643/3824 : ℚ), (-5977/12032 : ℚ), (140/227 : ℚ)]
        pairUpper := ![(-1081/2728 : ℚ), (-801/3008 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(296908201077/10000000000000 : ℚ),(148454100539/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(769878000073/2000000000000 : ℚ),(1924695000183/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68264937169/625000000000 : ℚ),(218447798941/2000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3688621172243/10000000000000 : ℚ),(922155293061/2500000000000 : ℚ)⟩, ⟨(1512142319691/10000000000000 : ℚ),(378035579923/2500000000000 : ℚ)⟩, ⟨(1355956902613/5000000000000 : ℚ),(2711913805227/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(410695164807/5000000000000 : ℚ),(164278065923/2000000000000 : ℚ)⟩, ⟨(70209787069/2500000000000 : ℚ),(280839148277/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-56456915160139/80000000000000 : ℚ), (-29883983261241/80000000000000 : ℚ), (-7/4 : ℚ), (-3894623276863/80000000000000 : ℚ)]
        slope := ![(-123433752399771/80000000000000 : ℚ), (82341777753037/80000000000000 : ℚ), (11/4 : ℚ), (-22514151497453/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1164292376378694611/3845450000000000000 : ℚ), (-3107229777382989/27730000000000000 : ℚ), (-99886696799903/108750000000000 : ℚ)]
        pairSlope := ![(-115601500929658029/120170312500000000 : ℚ), (-299324440607/576171875000 : ℚ), (208636696799903/108750000000000 : ℚ)]
        pairLower := ![(-2643/3824 : ℚ), (-5977/12032 : ℚ), (140/227 : ℚ)]
        pairUpper := ![(-1081/2728 : ℚ), (-801/3008 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(278187376917/10000000000000 : ℚ),(139093688459/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(3742808079683/10000000000000 : ℚ),(935702019921/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1023370522611/10000000000000 : ℚ),(255842630653/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1810560423551/5000000000000 : ℚ),(3621120847103/10000000000000 : ℚ)⟩, ⟨(730079146889/5000000000000 : ℚ),(1460158293779/10000000000000 : ℚ)⟩, ⟨(2647164870487/10000000000000 : ℚ),(330895608811/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(9802992377/125000000000 : ℚ),(784239390161/10000000000000 : ℚ)⟩, ⟨(5257210627/200000000000 : ℚ),(262860531351/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-20827769847971/200000000000000 : ℚ), (-17/10 : ℚ), (-22718621210789/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (93058529533839/200000000000000 : ℚ), (27/10 : ℚ), (-98291939494797/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-15743734655320399/42234000000000000 : ℚ), (-2822280719213459/14390000000000000 : ℚ), (-1208673538273351/2043500000000000 : ℚ)]
          pairSlope := ![(-28404803605549087/26396250000000000 : ℚ), (-82621097584677/112421875000000 : ℚ), (114945572495017/79824218750000 : ℚ)]
          pairLower := ![(-131/188 : ℚ), (-437/752 : ℚ), (35/64 : ℚ)]
          pairUpper := ![(-883/1912 : ℚ), (-2057/6016 : ℚ), (188/227 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(122516293223/2000000000000 : ℚ),(153145366529/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(167048685373/2500000000000 : ℚ),(668194741493/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(861653051239/5000000000000 : ℚ),(1723306102479/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(364044220351/2000000000000 : ℚ),(455055275439/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(377056390047/1000000000000 : ℚ),(3770563900471/10000000000000 : ℚ)⟩, ⟨(1154733365021/5000000000000 : ℚ),(2309466730043/10000000000000 : ℚ)⟩, ⟨(1960188288019/10000000000000 : ℚ),(98009414401/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1241871333431/10000000000000 : ℚ),(155233916679/1250000000000 : ℚ)⟩, ⟨(551571036751/10000000000000 : ℚ),(34473189797/625000000000 : ℚ)⟩, ⟨(6011133574187/10000000000000 : ℚ),(1502783393547/2500000000000 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-8143891143189/80000000000000 : ℚ), (-7/4 : ℚ), (-8897541752649/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (36001879841697/80000000000000 : ℚ), (11/4 : ℚ), (-38087789747601/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-985803438503033/2639625000000000 : ℚ), (-2795825937567293/14390000000000000 : ℚ), (-24426529593962089/40870000000000000 : ℚ)]
          pairSlope := ![(-14087623422907171/13198125000000000 : ℚ), (-20267291427051/28105468750000 : ℚ), (57499420903317/39912109375000 : ℚ)]
          pairLower := ![(-131/188 : ℚ), (-437/752 : ℚ), (35/64 : ℚ)]
          pairUpper := ![(-883/1912 : ℚ), (-2057/6016 : ℚ), (188/227 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(290853255113/5000000000000 : ℚ),(581706510227/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79442337077/1250000000000 : ℚ),(635538696617/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1636449083713/10000000000000 : ℚ),(818224541857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(346252634069/2000000000000 : ℚ),(865631585173/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(148122819059/400000000000 : ℚ),(925767619119/2500000000000 : ℚ)⟩, ⟨(112381518083/500000000000 : ℚ),(2247630361661/10000000000000 : ℚ)⟩, ⟨(118869985807/625000000000 : ℚ),(1901919772913/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1194813835701/10000000000000 : ℚ),(597406917851/5000000000000 : ℚ)⟩, ⟨(65344311941/1250000000000 : ℚ),(522754495529/10000000000000 : ℚ)⟩, ⟨(186085699739/312500000000 : ℚ),(5954742391649/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-139392411930381/200000000000000 : ℚ), (-176953992476517/200000000000000 : ℚ), (-17/10 : ℚ), (-15477322677981/200000000000000 : ℚ)]
          slope := ![(-61603603021899/40000000000000 : ℚ), (357947321041089/200000000000000 : ℚ), (27/10 : ℚ), (-77191126003413/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-58410679546097101/208067500000000000 : ℚ), (-2822280719213459/14390000000000000 : ℚ), (-171058064423/141601562500 : ℚ)]
          pairSlope := ![(-23572559288021673/26008437500000000 : ℚ), (-82621097584677/112421875000000 : ℚ), (312659626923/141601562500 : ℚ)]
          pairLower := ![(-961/1504 : ℚ), (-437/752 : ℚ), (99/128 : ℚ)]
          pairUpper := ![(-779/1912 : ℚ), (-2057/6016 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5690192161/125000000000 : ℚ),(455215372881/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2852018658421/5000000000000 : ℚ),(5704037316843/10000000000000 : ℚ)⟩, ⟨(6628654093353/10000000000000 : ℚ),(3314327046677/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1429465296359/10000000000000 : ℚ),(35736632409/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(372987263273/1250000000000 : ℚ),(596779621237/2000000000000 : ℚ)⟩, ⟨(1154733365021/5000000000000 : ℚ),(2309466730043/10000000000000 : ℚ)⟩, ⟨(4997445969231/10000000000000 : ℚ),(312340373077/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(885388421503/10000000000000 : ℚ),(6917097043/78125000000 : ℚ)⟩, ⟨(551571036751/10000000000000 : ℚ),(34473189797/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-56456915160139/80000000000000 : ℚ), (-14397506545399/16000000000000 : ℚ), (-7/4 : ℚ), (-6018622728759/80000000000000 : ℚ)]
          slope := ![(-123433752399771/80000000000000 : ℚ), (144077393147941/80000000000000 : ℚ), (11/4 : ℚ), (-237595630393/640000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-232892394700362971/832270000000000000 : ℚ), (-2795825937567293/14390000000000000 : ℚ), (-2800713278353/2265625000000 : ℚ)]
          pairSlope := ![(-23266877623965431/26008437500000000 : ℚ), (-20267291427051/28105468750000 : ℚ), (5066338278353/2265625000000 : ℚ)]
          pairLower := ![(-961/1504 : ℚ), (-437/752 : ℚ), (99/128 : ℚ)]
          pairUpper := ![(-779/1912 : ℚ), (-2057/6016 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(429901623481/10000000000000 : ℚ),(214950811741/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(140265627727/250000000000 : ℚ),(5610625109081/10000000000000 : ℚ)⟩, ⟨(1309794483163/2000000000000 : ℚ),(818621551977/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1349975172687/10000000000000 : ℚ),(84373448293/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(583563018533/2000000000000 : ℚ),(1458907546333/5000000000000 : ℚ)⟩, ⟨(112381518083/500000000000 : ℚ),(2247630361661/10000000000000 : ℚ)⟩, ⟨(2466830860823/5000000000000 : ℚ),(4933661721647/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(423259116529/5000000000000 : ℚ),(846518233059/10000000000000 : ℚ)⟩, ⟨(65344311941/1250000000000 : ℚ),(522754495529/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  HlawkaDualHalfClosedTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-1,0] : Fin 4 → ℝ) i) ((![1,0,-5/8,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![3/4,0,-1,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,0,-5/8,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![3/4,0,-1,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,0,-5/8,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(6/53:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(1/50:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfMinSixRelativeFace1Part004
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,0,-1/4,0] : Fin 4 → ℝ) i) ((![0,1/4,1/2,1/2] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![3/4,0,-1,0] : Fin 4 → ℝ) i) ((![1,0,-5/8,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfMinSixRelativeFace0Part001.checkedPacket, HlawkaHalfMinSixRelativeFace1Part004.checkedPacket⟩

#print axioms solution
