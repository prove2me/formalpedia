-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_005
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:11:07.684723+00:00
-- url     : https://prove2.me/submissions/70d0a693-25e0-4165-b7e1-0500e1a22c55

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
namespace HlawkaHalfFarEta12CoverPart008
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 0 (1/2 : ℚ)) 3 (1/2 : ℚ)) 2 (-5/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (-1/4 : ℚ)) 0 (3/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (5/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (5/8 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (1/4 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 1 (1/4 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-3121311371481/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (28167539281173/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-105306907891/3175000000000 : ℚ), (13317931447619/4090000000000000 : ℚ), (-1917678299740481/2040000000000000 : ℚ)]
          pairSlope := ![(-433951792559/1240234375000 : ℚ), (13312357034139/127812500000000 : ℚ), (30139580141377/15937500000000 : ℚ)]
          pairLower := ![(-121/256 : ℚ), (-5/164 : ℚ), (89/128 : ℚ)]
          pairUpper := ![(-103/1024 : ℚ), (9/32 : ℚ), (827/896 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9180327563/1000000000000 : ℚ),(91803275631/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(521621097799/10000000000000 : ℚ),(2608105489/50000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1322125231827/10000000000000 : ℚ),(330531307957/2500000000000 : ℚ)⟩, ⟨(16149929/200000000000 : ℚ),(807496451/10000000000000 : ℚ)⟩, ⟨(3748746729617/10000000000000 : ℚ),(1874373364809/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(405397083/200000000000 : ℚ),(20269854151/10000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(1006800129441/1250000000000 : ℚ),(8054401035529/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-1178314886977/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (10520902140837/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-61212253412287/1905000000000000 : ℚ), (779378719057/255625000000000 : ℚ), (-65114472579601/68000000000000 : ℚ)]
          pairSlope := ![(-627715938517/1860351562500 : ℚ), (12497499704237/127812500000000 : ℚ), (5064435980499/2656250000000 : ℚ)]
          pairLower := ![(-121/256 : ℚ), (-5/164 : ℚ), (89/128 : ℚ)]
          pairUpper := ![(-103/1024 : ℚ), (9/32 : ℚ), (827/896 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21041337267/2500000000000 : ℚ),(84165349069/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(478222824583/10000000000000 : ℚ),(59777853073/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1273502681521/10000000000000 : ℚ),(636751340761/5000000000000 : ℚ)⟩, ⟨(678183047/10000000000000 : ℚ),(84772881/1250000000000 : ℚ)⟩, ⟨(1840624108329/5000000000000 : ℚ),(3681248216659/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(18070804487/10000000000000 : ℚ),(2258850561/1250000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(20055483357/25000000000 : ℚ),(8022193342801/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-6839395750999/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (46158483672639/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(4948248185249/2090000000000000 : ℚ), (13317931447619/4090000000000000 : ℚ), (-1038182505779/761718750000 : ℚ)]
          pairSlope := ![(-411290008333/2041015625000 : ℚ), (13312357034139/127812500000000 : ℚ), (1799901255779/761718750000 : ℚ)]
          pairLower := ![(-203/512 : ℚ), (-5/164 : ℚ), (217/256 : ℚ)]
          pairUpper := ![(3/256 : ℚ), (9/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201158698557/10000000000000 : ℚ),(100579349279/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(427393367339/5000000000000 : ℚ),(854786734679/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(411320553991/5000000000000 : ℚ),(822641107983/10000000000000 : ℚ)⟩, ⟨(16149929/200000000000 : ℚ),(807496451/10000000000000 : ℚ)⟩, ⟨(6400197488441/10000000000000 : ℚ),(3200098744221/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-2619696048659/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (17493008484303/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(590332961791/261250000000000 : ℚ), (779378719057/255625000000000 : ℚ), (-2183629053/1562500000 : ℚ)]
          pairSlope := ![(-392703407907/2041015625000 : ℚ), (12497499704237/127812500000000 : ℚ), (3746129053/1562500000 : ℚ)]
          pairLower := ![(-203/512 : ℚ), (-5/164 : ℚ), (217/256 : ℚ)]
          pairUpper := ![(3/256 : ℚ), (9/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(187121146331/10000000000000 : ℚ),(46780286583/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(397568374643/5000000000000 : ℚ),(795136749287/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(785455728729/10000000000000 : ℚ),(78545572873/1000000000000 : ℚ)⟩, ⟨(678183047/10000000000000 : ℚ),(84772881/1250000000000 : ℚ)⟩, ⟨(1586881043331/2500000000000 : ℚ),(253900966933/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 1 (1/8 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-11547539905073/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (64191049963839/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(0 : ℚ), (-24800763126189/865000000000000 : ℚ), (-1555331490097183/1412500000000000 : ℚ)]
            pairSlope := ![(-397069647597/3027343750000 : ℚ), (458782820223/1730000000000 : ℚ), (2853959636297/1379394531250 : ℚ)]
            pairLower := ![(-155/512 : ℚ), (41/340 : ℚ), (397/512 : ℚ)]
            pairUpper := ![(0 : ℚ), (3/8 : ℚ), (209/224 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169816763309/5000000000000 : ℚ),(339633526619/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(594361573739/5000000000000 : ℚ),(1188723147479/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(99267411899/2500000000000 : ℚ),(397069647597/10000000000000 : ℚ)⟩, ⟨(33076788563/10000000000000 : ℚ),(8269197141/2500000000000 : ℚ)⟩, ⟨(1006318529023/2000000000000 : ℚ),(1257898161279/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(8293260800883/10000000000000 : ℚ),(2073315200221/2500000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-4466168273417/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (24564045445291/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(0 : ℚ), (-9534113966143/346000000000000 : ℚ), (-3177124975640867/2825000000000000 : ℚ)]
            pairSlope := ![(-187020744543/1513671875000 : ℚ), (10950181842713/43250000000000 : ℚ), (5768998358823/2758789062500 : ℚ)]
            pairLower := ![(-155/512 : ℚ), (41/340 : ℚ), (397/512 : ℚ)]
            pairUpper := ![(0 : ℚ), (3/8 : ℚ), (209/224 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39876502441/1250000000000 : ℚ),(319012019529/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13956844003/125000000000 : ℚ),(1116547520241/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(74808297817/2000000000000 : ℚ),(187020744543/5000000000000 : ℚ)⟩, ⟨(2975696157/1000000000000 : ℚ),(29756961571/10000000000000 : ℚ)⟩, ⟨(198719960533/400000000000 : ℚ),(2483999506663/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(0 : ℚ),(0 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(8264569504081/10000000000000 : ℚ),(4132284752041/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-17306676634639/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (82816266356721/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(60325737608761/9790000000000000 : ℚ), (-24800763126189/865000000000000 : ℚ), (-1627377213757/1123046875000 : ℚ)]
            pairSlope := ![(-567023906337/9560546875000 : ℚ), (458782820223/1730000000000 : ℚ), (2750424088757/1123046875000 : ℚ)]
            pairLower := ![(-241/1024 : ℚ), (41/340 : ℚ), (909/1024 : ℚ)]
            pairUpper := ![(1/12 : ℚ), (3/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(509019901017/10000000000000 : ℚ),(254509950509/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1533634562161/10000000000000 : ℚ),(766817281081/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(201203778381/10000000000000 : ℚ),(100601889191/5000000000000 : ℚ)⟩, ⟨(33076788563/10000000000000 : ℚ),(8269197141/2500000000000 : ℚ)⟩, ⟨(3624787955621/5000000000000 : ℚ),(7249575911243/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6097904801/5000000000000 : ℚ),(12195809603/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-6743936021911/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (31929727480057/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(55701300546367/9790000000000000 : ℚ), (-9534113966143/346000000000000 : ℚ), (-334085955119/224609375000 : ℚ)]
            pairSlope := ![(-2645894511/47802734375 : ℚ), (10950181842713/43250000000000 : ℚ), (558695330119/224609375000 : ℚ)]
            pairLower := ![(-241/1024 : ℚ), (41/340 : ℚ), (909/1024 : ℚ)]
            pairUpper := ![(1/12 : ℚ), (3/8 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(481709715849/10000000000000 : ℚ),(9634194317/200000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1451351249093/10000000000000 : ℚ),(725675624547/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(46790964243/2500000000000 : ℚ),(187163856973/10000000000000 : ℚ)⟩, ⟨(2975696157/1000000000000 : ℚ),(29756961571/10000000000000 : ℚ)⟩, ⟨(1801630837351/2500000000000 : ℚ),(1441304669881/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2692722393/2500000000000 : ℚ),(10770889573/10000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-1944491675371/40000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (11520271594197/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(238977350456723/54810000000000000 : ℚ), (-10715495124091/610000000000000 : ℚ), (-23377686320757/23750000000000 : ℚ)]
            pairSlope := ![(-10354506522959/107050781250000 : ℚ), (475122597953199/2211250000000000 : ℚ), (24399460045849/12617187500000 : ℚ)]
            pairLower := ![(-593/2144 : ℚ), (29/328 : ℚ), (187/256 : ℚ)]
            pairUpper := ![(11/256 : ℚ), (29/84 : ℚ), (51/56 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(285954658141/10000000000000 : ℚ),(142977329071/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1066691814277/10000000000000 : ℚ),(533345907139/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(155564596789/5000000000000 : ℚ),(311129193579/10000000000000 : ℚ)⟩, ⟨(14309195467/10000000000000 : ℚ),(3577298867/2500000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(63732707/312500000000 : ℚ),(16315573/80000000000 : ℚ)⟩, ⟨(283067836963/5000000000000 : ℚ),(566135673927/10000000000000 : ℚ)⟩, ⟨(7768403988263/10000000000000 : ℚ),(971050498533/1250000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-749666523037/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (4394450223229/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(44659341827683/10962000000000000 : ℚ), (-10233827771139/610000000000000 : ℚ), (-190636781655099/190000000000000 : ℚ)]
            pairSlope := ![(-9715733107769/107050781250000 : ℚ), (451286635960713/2211250000000000 : ℚ), (1538303994647/788574218750 : ℚ)]
            pairLower := ![(-593/2144 : ℚ), (29/328 : ℚ), (187/256 : ℚ)]
            pairUpper := ![(11/256 : ℚ), (29/84 : ℚ), (51/56 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13386902197/500000000000 : ℚ),(267738043941/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(998738687097/10000000000000 : ℚ),(499369343549/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5835287451/200000000000 : ℚ),(291764372551/10000000000000 : ℚ)⟩, ⟨(12674809013/10000000000000 : ℚ),(6337404507/5000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(54452773/312500000000 : ℚ),(1742488737/10000000000000 : ℚ)⟩, ⟨(268408621673/5000000000000 : ℚ),(536817243347/10000000000000 : ℚ)⟩, ⟨(3866080692451/5000000000000 : ℚ),(7732161384903/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-16491408961557/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (80338030458903/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(116288934768877/14440000000000000 : ℚ), (-10715495124091/610000000000000 : ℚ), (-629149032961/449218750000 : ℚ)]
            pairSlope := ![(-4884000872537/225625000000000 : ℚ), (475122597953199/2211250000000000 : ℚ), (1078367782961/449218750000 : ℚ)]
            pairLower := ![(-841/4288 : ℚ), (29/328 : ℚ), (443/512 : ℚ)]
            pairUpper := ![(9/64 : ℚ), (29/84 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(121260360011/2500000000000 : ℚ),(97008288009/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(743870652397/5000000000000 : ℚ),(297548260959/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(122987590061/10000000000000 : ℚ),(61493795031/5000000000000 : ℚ)⟩, ⟨(14309195467/10000000000000 : ℚ),(3577298867/2500000000000 : ℚ)⟩, ⟨(1691224162779/2500000000000 : ℚ),(6764896651117/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(283067836963/5000000000000 : ℚ),(566135673927/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-6420508887643/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (30946580846951/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(106552178467497/14440000000000000 : ℚ), (-10233827771139/610000000000000 : ℚ), (-322705486333/224609375000 : ℚ)]
            pairSlope := ![(-4553005292893/225625000000000 : ℚ), (451286635960713/2211250000000000 : ℚ), (547314861333/224609375000 : ℚ)]
            pairLower := ![(-841/4288 : ℚ), (29/328 : ℚ), (443/512 : ℚ)]
            pairUpper := ![(9/64 : ℚ), (29/84 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(458607777687/10000000000000 : ℚ),(57325972211/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140666276577/1000000000000 : ℚ),(1406662765771/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(113367443343/10000000000000 : ℚ),(7085465209/625000000000 : ℚ)⟩, ⟨(12674809013/10000000000000 : ℚ),(6337404507/5000000000000 : ℚ)⟩, ⟨(6716110832001/10000000000000 : ℚ),(3358055416001/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(268408621673/5000000000000 : ℚ),(536817243347/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-1549940554287/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (3625414035759/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-28555749601877/6683750000000000 : ℚ), (44710711344461/6510000000000000 : ℚ), (-879961426615759/1245000000000000 : ℚ)]
          pairSlope := ![(-19673392263/83546875000 : ℚ), (758294086387/20343750000000 : ℚ), (31175793279911/19453125000000 : ℚ)]
          pairLower := ![(-233/560 : ℚ), (-17/152 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(-7/384 : ℚ), (67/320 : ℚ), (781/896 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45586486889/10000000000000 : ℚ),(4558648689/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41960810599/1250000000000 : ℚ),(335686484793/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(937029608071/10000000000000 : ℚ),(117128701009/1250000000000 : ℚ)⟩, ⟨(2699195867/1000000000000 : ℚ),(26991958671/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(201405071/10000000000000 : ℚ),(12587817/625000000000 : ℚ)⟩, ⟨(146722603889/10000000000000 : ℚ),(14672260389/1000000000000 : ℚ)⟩, ⟨(3450612329027/5000000000000 : ℚ),(1380244931611/2000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-577576179681/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (1336692915239/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-54700566675871/13367500000000000 : ℚ), (3969810966743/630000000000000 : ℚ), (-17839727388941/24900000000000 : ℚ)]
          pairSlope := ![(-18830036556471/83546875000000 : ℚ), (34168425173/984375000000 : ℚ), (6257185562047/3890625000000 : ℚ)]
          pairLower := ![(-233/560 : ℚ), (-17/152 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(-7/384 : ℚ), (67/320 : ℚ), (781/896 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10313860351/2500000000000 : ℚ),(8251088281/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75948461093/2500000000000 : ℚ),(303793844373/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(896833264963/10000000000000 : ℚ),(224208316241/2500000000000 : ℚ)⟩, ⟨(604790103/250000000000 : ℚ),(24191604121/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(20607189/1250000000000 : ℚ),(164857513/10000000000000 : ℚ)⟩, ⟨(67844285237/5000000000000 : ℚ),(5427542819/400000000000 : ℚ)⟩, ⟨(1713496908711/2500000000000 : ℚ),(1370797526969/2000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-1468834946477/40000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (48275079526557/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(118306067410399/12340000000000000 : ℚ), (-143236579663/60000000000000 : ℚ), (-74091176281213/92500000000000 : ℚ)]
          pairSlope := ![(-4513505248833/77125000000000 : ℚ), (2738887640767/18750000000000 : ℚ), (9940149336733/5781250000000 : ℚ)]
          pairLower := ![(-283/1120 : ℚ), (5/304 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(11/96 : ℚ), (5/16 : ℚ), (199/224 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(108002569593/5000000000000 : ℚ),(216005139187/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(178796590839/2000000000000 : ℚ),(223495738549/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(243744438213/10000000000000 : ℚ),(121872219107/5000000000000 : ℚ)⟩, ⟨(19070863/1250000000000 : ℚ),(30513381/2000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(7264967182029/10000000000000 : ℚ),(726496718203/1000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-563350725089/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (18319290989747/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(10955687465173/1234000000000000 : ℚ), (-405806109853/180000000000000 : ℚ), (-903127458114839/1110000000000000 : ℚ)]
          pairSlope := ![(-423539488743/7712500000000 : ℚ), (7752806530753/56250000000000 : ℚ), (14991795518147/8671875000000 : ℚ)]
          pairLower := ![(-283/1120 : ℚ), (5/304 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(11/96 : ℚ), (5/16 : ℚ), (199/224 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20119668753/1000000000000 : ℚ),(201196687531/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(208173761247/2500000000000 : ℚ),(832695044989/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(227542819599/10000000000000 : ℚ),(568857049/25000000000 : ℚ)⟩, ⟨(62120531/5000000000000 : ℚ),(124241063/10000000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(3611053427053/5000000000000 : ℚ),(7222106854107/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-5838229196137/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (41780433091383/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(631961468811843/43660000000000000 : ℚ), (44710711344461/6510000000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
          pairSlope := ![(-24916633315497/272875000000000 : ℚ), (758294086387/20343750000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
          pairLower := ![(-349/1120 : ℚ), (-17/152 : ℚ), (51/64 : ℚ)]
          pairUpper := ![(35/288 : ℚ), (67/320 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85856311707/5000000000000 : ℚ),(34342524683/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(386855861957/5000000000000 : ℚ),(154742344783/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(107319835979/2500000000000 : ℚ),(429279343917/10000000000000 : ℚ)⟩, ⟨(2699195867/1000000000000 : ℚ),(26991958671/10000000000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(33777227797/10000000000000 : ℚ),(16888613899/5000000000000 : ℚ)⟩, ⟨(146722603889/10000000000000 : ℚ),(14672260389/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-2229674214317/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (15787487176351/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(295784165472697/21830000000000000 : ℚ), (3969810966743/630000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
          pairSlope := ![(-11798916697701/136437500000000 : ℚ), (34168425173/984375000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
          pairLower := ![(-349/1120 : ℚ), (-17/152 : ℚ), (51/64 : ℚ)]
          pairUpper := ![(35/288 : ℚ), (67/320 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(79631221939/5000000000000 : ℚ),(159262443879/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71761305347/1000000000000 : ℚ),(717613053471/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(404967677887/10000000000000 : ℚ),(6327619967/156250000000 : ℚ)⟩, ⟨(604790103/250000000000 : ℚ),(24191604121/10000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(30398893833/10000000000000 : ℚ),(15199446917/5000000000000 : ℚ)⟩, ⟨(67844285237/5000000000000 : ℚ),(5427542819/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-15314558867347/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (76679015629167/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(497577190595651/39955000000000000 : ℚ), (-143236579663/60000000000000 : ℚ), (-2345194841993/1796875000000 : ℚ)]
          pairSlope := ![(2073684433401/62429687500000 : ℚ), (2738887640767/18750000000000 : ℚ), (4142069841993/1796875000000 : ℚ)]
          pairLower := ![(-359/2240 : ℚ), (5/304 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(17/72 : ℚ), (5/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(450428201979/10000000000000 : ℚ),(22521410099/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(141998177091/1000000000000 : ℚ),(1419981770911/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(71299315693/10000000000000 : ℚ),(35649657847/5000000000000 : ℚ)⟩, ⟨(19070863/1250000000000 : ℚ),(30513381/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(202961819401/10000000000000 : ℚ),(101480909701/5000000000000 : ℚ)⟩, ⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-1190832684543/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (29496642884951/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(114975485869667/9988750000000000 : ℚ), (-405806109853/180000000000000 : ℚ), (-150182656463/112304687500 : ℚ)]
          pairSlope := ![(779735882961/24971875000000 : ℚ), (7752806530753/56250000000000 : ℚ), (262487343963/112304687500 : ℚ)]
          pairLower := ![(-359/2240 : ℚ), (5/304 : ℚ), (105/128 : ℚ)]
          pairUpper := ![(17/72 : ℚ), (5/16 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85059477467/2000000000000 : ℚ),(53162173417/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134075649477/1000000000000 : ℚ),(1340756494771/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2602481641/400000000000 : ℚ),(32531020513/5000000000000 : ℚ)⟩, ⟨(62120531/5000000000000 : ℚ),(124241063/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(37765928299/2000000000000 : ℚ),(23603705187/1250000000000 : ℚ)⟩, ⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 1 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (1/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-33001640271/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (4424028577641/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1331265999228647/22130000000000000 : ℚ), (25253104472391/3835000000000000 : ℚ), (-333686669839017/376250000000000 : ℚ)]
          pairSlope := ![(-29034428117037/69156250000000 : ℚ), (-111626482583/29960937500000 : ℚ), (4295207278891/2351562500000 : ℚ)]
          pairLower := ![(-47/96 : ℚ), (-9/56 : ℚ), (27/40 : ℚ)]
          pairUpper := ![(-359/2240 : ℚ), (53/352 : ℚ), (233/256 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4853182391/10000000000000 : ℚ),(606647799/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81926455141/10000000000000 : ℚ),(40963227571/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(145389113079/1000000000000 : ℚ),(1453891130791/10000000000000 : ℚ)⟩, ⟨(71836820561/10000000000000 : ℚ),(35918410281/5000000000000 : ℚ)⟩, ⟨(3460351263287/10000000000000 : ℚ),(432543907911/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(71299315693/10000000000000 : ℚ),(35649657847/5000000000000 : ℚ)⟩, ⟨(60239263929/10000000000000 : ℚ),(6023926393/1000000000000 : ℚ)⟩, ⟨(3877779271089/5000000000000 : ℚ),(7755558542179/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-58990865959/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (62594612971/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1296857019750497/22130000000000000 : ℚ), (46023457831059/7670000000000000 : ℚ), (-679119389706203/752500000000000 : ℚ)]
          pairSlope := ![(-5618871986511/13831250000000 : ℚ), (-414392428989/119843750000000 : ℚ), (4326127457213/2351562500000 : ℚ)]
          pairLower := ![(-47/96 : ℚ), (-9/56 : ℚ), (27/40 : ℚ)]
          pairUpper := ![(-359/2240 : ℚ), (53/352 : ℚ), (233/256 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4213633281/10000000000000 : ℚ),(2106816641/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17782560503/2500000000000 : ℚ),(71130242013/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8768054403/62500000000 : ℚ),(1402888704481/10000000000000 : ℚ)⟩, ⟨(16390410677/2500000000000 : ℚ),(65561642709/10000000000000 : ℚ)⟩, ⟨(3393011841219/10000000000000 : ℚ),(169650592061/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2602481641/400000000000 : ℚ),(32531020513/5000000000000 : ℚ)⟩, ⟨(27399101497/5000000000000 : ℚ),(10959640599/2000000000000 : ℚ)⟩, ⟨(60305775769/78125000000 : ℚ),(7719139298433/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-983493001799/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (13612823285373/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-70619048154611/3965000000000000 : ℚ), (25253104472391/3835000000000000 : ℚ), (-1089873815659/812500000000 : ℚ)]
          pairSlope := ![(-1352029562569/4956250000000 : ℚ), (-111626482583/29960937500000 : ℚ), (1902373815659/812500000000 : ℚ)]
          pairLower := ![(-27/64 : ℚ), (-9/56 : ℚ), (67/80 : ℚ)]
          pairUpper := ![(-19/280 : ℚ), (53/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28926264757/10000000000000 : ℚ),(14463132379/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(252089320099/10000000000000 : ℚ),(2520893201/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(71836820561/10000000000000 : ℚ),(35918410281/5000000000000 : ℚ)⟩, ⟨(6195252368681/10000000000000 : ℚ),(3097626184341/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1400677117/2000000000000 : ℚ),(3501692793/5000000000000 : ℚ)⟩, ⟨(60239263929/10000000000000 : ℚ),(6023926393/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-363418714719/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (4976958543997/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-67913221239183/3965000000000000 : ℚ), (46023457831059/7670000000000000 : ℚ), (-2234436268047/1625000000000 : ℚ)]
          pairSlope := ![(-6478736107179/24781250000000 : ℚ), (-414392428989/119843750000000 : ℚ), (3859436268047/1625000000000 : ℚ)]
          pairLower := ![(-27/64 : ℚ), (-9/56 : ℚ), (67/80 : ℚ)]
          pairUpper := ![(-19/280 : ℚ), (53/352 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(25958479621/10000000000000 : ℚ),(12979239811/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226225388363/10000000000000 : ℚ),(56556347091/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(16390410677/2500000000000 : ℚ),(65561642709/10000000000000 : ℚ)⟩, ⟨(383785233247/625000000000 : ℚ),(6140563731953/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1224384469/2000000000000 : ℚ),(3060961173/5000000000000 : ℚ)⟩, ⟨(27399101497/5000000000000 : ℚ),(10959640599/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.split 0 (11/16 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-4411092332717/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (35020712663163/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1444156583183/1149000000000000 : ℚ), (-28627488961333/8445000000000000 : ℚ), (-1385906440056197/1405000000000000 : ℚ)]
            pairSlope := ![(-50663376507037/359062500000000 : ℚ), (243085942595639/2111250000000000 : ℚ), (21303889647513/10976562500000 : ℚ)]
            pairLower := ![(-169/544 : ℚ), (5/166 : ℚ), (1017/1408 : ℚ)]
            pairUpper := ![(-1/112 : ℚ), (23/88 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16217251223/1250000000000 : ℚ),(25947601957/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40533232249/625000000000 : ℚ),(129706343197/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(42577197617/1000000000000 : ℚ),(425771976171/10000000000000 : ℚ)⟩, ⟨(156299349/2000000000000 : ℚ),(390748373/5000000000000 : ℚ)⟩, ⟨(4154697464187/10000000000000 : ℚ),(1038674366047/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(29316447/10000000000000 : ℚ),(916139/312500000000 : ℚ)⟩, ⟨(16689447503/625000000000 : ℚ),(267031160049/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-1675915307399/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (13164691950399/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1362693683191/1149000000000000 : ℚ), (-13420627129049/4222500000000000 : ℚ), (-1412840201355869/1405000000000000 : ℚ)]
            pairSlope := ![(-23893698979339/179531250000000 : ℚ), (227380188540131/2111250000000000 : ℚ), (429866839963/219531250000 : ℚ)]
            pairLower := ![(-169/544 : ℚ), (5/166 : ℚ), (1017/1408 : ℚ)]
            pairUpper := ![(-1/112 : ℚ), (23/88 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(119708236241/10000000000000 : ℚ),(59854118121/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(299197544327/5000000000000 : ℚ),(119679017731/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(401597928063/10000000000000 : ℚ),(3137483813/78125000000 : ℚ)⟩, ⟨(131189859/2000000000000 : ℚ),(40996831/625000000000 : ℚ)⟩, ⟨(4087665219801/10000000000000 : ℚ),(2043832609901/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(23155301/10000000000000 : ℚ),(11577651/5000000000000 : ℚ)⟩, ⟨(124851626641/5000000000000 : ℚ),(249703253283/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-1984501815599/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (21179213626149/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-98428556505127/20045000000000000 : ℚ), (1563213780573/950000000000000 : ℚ), (-853105579470407/890000000000000 : ℚ)]
            pairSlope := ![(-98869145741529/626406250000000 : ℚ), (440163087749/7421875000000 : ℚ), (10609492600377/5562500000000 : ℚ)]
            pairLower := ![(-61/192 : ℚ), (-3/112 : ℚ), (57/80 : ℚ)]
            pairUpper := ![(-37/1168 : ℚ), (9/44 : ℚ), (161/176 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58367700457/10000000000000 : ℚ),(29183850229/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(392207659743/10000000000000 : ℚ),(12256489367/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(5654409403/125000000000 : ℚ),(452352752241/10000000000000 : ℚ)⟩, ⟨(284648389/5000000000000 : ℚ),(569296779/10000000000000 : ℚ)⟩, ⟨(2002115600969/5000000000000 : ℚ),(4004231201939/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(895465749/10000000000000 : ℚ),(3581863/40000000000 : ℚ)⟩, ⟨(68881493233/5000000000000 : ℚ),(137762986467/10000000000000 : ℚ)⟩, ⟨(3931114255583/5000000000000 : ℚ),(7862228511167/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-742905279729/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (7844613979763/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-186298474851637/40090000000000000 : ℚ), (719849814293/475000000000000 : ℚ), (-869237974071489/890000000000000 : ℚ)]
            pairSlope := ![(-46690228296777/313203125000000 : ℚ), (1626998850477/29687500000000 : ℚ), (10698467592439/5562500000000 : ℚ)]
            pairLower := ![(-61/192 : ℚ), (-3/112 : ℚ), (57/80 : ℚ)]
            pairUpper := ![(-37/1168 : ℚ), (9/44 : ℚ), (161/176 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13266165709/2500000000000 : ℚ),(53064662837/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89143340679/2500000000000 : ℚ),(356573362717/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26696767833/625000000000 : ℚ),(427148285329/10000000000000 : ℚ)⟩, ⟨(95008811/2000000000000 : ℚ),(59380507/1250000000000 : ℚ)⟩, ⟨(984234077153/2500000000000 : ℚ),(3936936308613/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(376753181/5000000000000 : ℚ),(753506363/10000000000000 : ℚ)⟩, ⟨(127254175261/10000000000000 : ℚ),(63627087631/5000000000000 : ℚ)⟩, ⟨(978411020051/1250000000000 : ℚ),(7827288160409/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (11/16 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-8017471977281/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (51016233542049/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(140181359276587/24270000000000000 : ℚ), (-28627488961333/8445000000000000 : ℚ), (-1328575387267/954589843750 : ℚ)]
            pairSlope := ![(-26394237087659/379218750000000 : ℚ), (243085942595639/2111250000000000 : ℚ), (2283165231017/954589843750 : ℚ)]
            pairLower := ![(-269/1088 : ℚ), (5/166 : ℚ), (2425/2816 : ℚ)]
            pairUpper := ![(1/14 : ℚ), (23/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23580799933/1000000000000 : ℚ),(235807999331/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(944745065593/10000000000000 : ℚ),(472372532797/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(229843982749/10000000000000 : ℚ),(919375931/40000000000 : ℚ)⟩, ⟨(156299349/2000000000000 : ℚ),(390748373/5000000000000 : ℚ)⟩, ⟨(6679032391247/10000000000000 : ℚ),(417439524453/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(16689447503/625000000000 : ℚ),(267031160049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-3079986155509/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (19390968825899/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(21645185561833/4045000000000000 : ℚ), (-13420627129049/4222500000000000 : ℚ), (-436085816137/305468750000 : ℚ)]
            pairSlope := ![(-8222257391789/126406250000000 : ℚ), (227380188540131/2111250000000000 : ℚ), (741554566137/305468750000 : ℚ)]
            pairLower := ![(-269/1088 : ℚ), (5/166 : ℚ), (2425/2816 : ℚ)]
            pairUpper := ![(1/14 : ℚ), (23/88 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109999505553/5000000000000 : ℚ),(219999011107/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(55087979619/625000000000 : ℚ),(176281534781/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(21433313077/1000000000000 : ℚ),(214333130771/10000000000000 : ℚ)⟩, ⟨(131189859/2000000000000 : ℚ),(40996831/625000000000 : ℚ)⟩, ⟨(6629297426649/10000000000000 : ℚ),(132585948533/200000000000 : ℚ)⟩]
            upperPowers := ![⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(124851626641/5000000000000 : ℚ),(249703253283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 1 (1/8 : ℚ)
          (.split 0 (23/32 : ℚ)
            (.cell
              { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-5153435042593/200000000000000 : ℚ)]
                slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (7724793362679/40000000000000 : ℚ)]
                radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
                pairOffset := ![(136810996987577/205115000000000000 : ℚ), (-5566141040709/2669000000000000 : ℚ), (-12189956046189/8535156250000 : ℚ)]
                pairSlope := ![(-30070027678509/320492187500000 : ℚ), (517428781573627/6672500000000000 : ℚ), (20725112296189/8535156250000 : ℚ)]
                pairLower := ![(-283/1120 : ℚ), (19/686 : ℚ), (3147/3584 : ℚ)]
                pairUpper := ![(1/141 : ℚ), (9/44 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75785809449/5000000000000 : ℚ),(151571618899/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(178814661173/2500000000000 : ℚ),(715258644693/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(243744438213/10000000000000 : ℚ),(121872219107/5000000000000 : ℚ)⟩, ⟨(623102667/10000000000000 : ℚ),(155775667/2500000000000 : ℚ)⟩, ⟨(1759817417993/2500000000000 : ℚ),(7039269671973/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(15743757/10000000000000 : ℚ),(7871879/5000000000000 : ℚ)⟩, ⟨(68881493233/5000000000000 : ℚ),(137762986467/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-1963602894439/80000000000000 : ℚ)]
                slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (14561078223571/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(51067694751923/82046000000000000 : ℚ), (-10316899647163/5338000000000000 : ℚ), (-312731931709/213378906250 : ℚ)]
                pairSlope := ![(-44914526009073/512787500000000 : ℚ), (478164979123447/6672500000000000 : ℚ), (526110837959/213378906250 : ℚ)]
                pairLower := ![(-283/1120 : ℚ), (19/686 : ℚ), (3147/3584 : ℚ)]
                pairUpper := ![(1/141 : ℚ), (9/44 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140257349601/10000000000000 : ℚ),(70128674801/5000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33093359599/500000000000 : ℚ),(661867191981/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(227542819599/10000000000000 : ℚ),(568857049/25000000000 : ℚ)⟩, ⟨(260406061/5000000000000 : ℚ),(520812123/10000000000000 : ℚ)⟩, ⟨(6993652354519/10000000000000 : ℚ),(174841308863/250000000000 : ℚ)⟩]
                upperPowers := ![⟨(384147/312500000000 : ℚ),(2458541/2000000000000 : ℚ)⟩, ⟨(127254175261/10000000000000 : ℚ),(63627087631/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
            (.cell
              { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-3584300945081/200000000000000 : ℚ)]
                slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (1229218526619/8000000000000 : ℚ)]
                radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
                pairOffset := ![(-32918911528639/94090000000000000 : ℚ), (2025909695781/13550000000000000 : ℚ), (-1785951372643/1257812500000 : ℚ)]
                pairSlope := ![(-14874580664383/147015625000000 : ℚ), (21757892538657/423437500000000 : ℚ), (3043763872643/1257812500000 : ℚ)]
                pairLower := ![(-33/128 : ℚ), (-1/344 : ℚ), (1119/1280 : ℚ)]
                pairUpper := ![(-1/289 : ℚ), (31/176 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10542061603/1000000000000 : ℚ),(105420616031/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(142270662803/2500000000000 : ℚ),(569082651213/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(708373/5000000000000 : ℚ),(1416747/10000000000000 : ℚ)⟩, ⟨(1739059031839/2500000000000 : ℚ),(6956236127357/10000000000000 : ℚ)⟩]
                upperPowers := ![⟨(4429/19531250000 : ℚ),(2267649/10000000000000 : ℚ)⟩, ⟨(23000240591/2500000000000 : ℚ),(18400192473/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
              { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-271313304673/16000000000000 : ℚ)]
                slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (11507620655971/80000000000000 : ℚ)]
                radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
                pairOffset := ![(-15382821063803/47045000000000000 : ℚ), (464277277701/3387500000000000 : ℚ), (-916274540031/628906250000 : ℚ)]
                pairSlope := ![(-34749669658009/367539062500000 : ℚ), (2493564075761/52929687500000 : ℚ), (1545180790031/628906250000 : ℚ)]
                pairLower := ![(-33/128 : ℚ), (-1/344 : ℚ), (1119/1280 : ℚ)]
                pairUpper := ![(-1/289 : ℚ), (31/176 : ℚ), (1 : ℚ)]
                anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9689760881/1000000000000 : ℚ),(96897608811/10000000000000 : ℚ)⟩]
                anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26153683309/500000000000 : ℚ),(523073666181/10000000000000 : ℚ)⟩]
                lowerPowers := ![⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(1057947/10000000000000 : ℚ),(264487/2500000000000 : ℚ)⟩, ⟨(6909638419937/10000000000000 : ℚ),(3454819209969/5000000000000 : ℚ)⟩]
                upperPowers := ![⟨(1708169/10000000000000 : ℚ),(170817/1000000000000 : ℚ)⟩, ⟨(84349948459/10000000000000 : ℚ),(4217497423/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            )
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-4105517552527/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (33472969277031/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(368170373878313/118682500000000000 : ℚ), (52992367758969/39850000000000000 : ℚ), (-1985594857549/1437500000000 : ℚ)]
              pairSlope := ![(-65910968018999/927207031250000 : ℚ), (59177673443763/1245312500000000 : ℚ), (3423094857549/1437500000000 : ℚ)]
              pairLower := ![(-553/2368 : ℚ), (-3/112 : ℚ), (137/160 : ℚ)]
              pairUpper := ![(3/73 : ℚ), (31/171 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(120750516249/10000000000000 : ℚ),(96600413/8000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(309934900713/5000000000000 : ℚ),(619869801427/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(197027691899/10000000000000 : ℚ),(1970276919/100000000000 : ℚ)⟩, ⟨(284648389/5000000000000 : ℚ),(569296779/10000000000000 : ℚ)⟩, ⟨(131538102849/200000000000 : ℚ),(6576905142451/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1808238307/10000000000000 : ℚ),(452059577/2500000000000 : ℚ)⟩, ⟨(12430743017/1250000000000 : ℚ),(99445944137/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-1557745329193/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (12566160018511/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(681869381604033/237365000000000000 : ℚ), (1939599283733/1594000000000000 : ℚ), (-509107952437/359375000000 : ℚ)]
              pairSlope := ![(-490681205569053/7417656250000000 : ℚ), (21745234714077/498125000000000 : ℚ), (868482952437/359375000000 : ℚ)]
              pairLower := ![(-553/2368 : ℚ), (-3/112 : ℚ), (137/160 : ℚ)]
              pairUpper := ![(3/73 : ℚ), (31/171 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13908440439/1250000000000 : ℚ),(111267523513/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2284756367/40000000000 : ℚ),(571189091751/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(732832013/40000000000 : ℚ),(183208003251/10000000000000 : ℚ)⟩, ⟨(95008811/2000000000000 : ℚ),(59380507/1250000000000 : ℚ)⟩, ⟨(6526068190251/10000000000000 : ℚ),(1631517047563/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(1541507297/10000000000000 : ℚ),(770753649/5000000000000 : ℚ)⟩, ⟨(4565363463/500000000000 : ℚ),(91307269261/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011Data : CertificateTree :=
  (.split 3 (3/4 : ℚ)
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-27551120339/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (1433392371369/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-64868909048021/2170000000000000 : ℚ), (5815827328781/1007500000000000 : ℚ), (-486134202282071/695000000000000 : ℚ)]
          pairSlope := ![(-4435127139021/13562500000000 : ℚ), (-309208985001/6296875000000 : ℚ), (863471349467/542968750000 : ℚ)]
          pairLower := ![(-69/152 : ℚ), (-7/32 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(-59/608 : ℚ), (29/328 : ℚ), (443/512 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(810327067/10000000000000 : ℚ),(202581767/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26544303173/10000000000000 : ℚ),(13272151587/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(592768151823/5000000000000 : ℚ),(1185536303647/10000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(18397582851/10000000000000 : ℚ),(4599395713/2500000000000 : ℚ)⟩, ⟨(14309195467/10000000000000 : ℚ),(3577298867/2500000000000 : ℚ)⟩, ⟨(1691224162779/2500000000000 : ℚ),(6764896651117/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-9528462591/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (490488083569/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-31359812923959/1085000000000000 : ℚ), (10696222304819/2015000000000000 : ℚ), (-61583341203393/86875000000000 : ℚ)]
          pairSlope := ![(-21341960171331/67812500000000 : ℚ), (-5755727238421/125937500000000 : ℚ), (2165770727881/1357421875000 : ℚ)]
          pairLower := ![(-69/152 : ℚ), (-7/32 : ℚ), (19/32 : ℚ)]
          pairUpper := ![(-59/608 : ℚ), (29/328 : ℚ), (443/512 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(680604469/10000000000000 : ℚ),(68060447/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22294912889/10000000000000 : ℚ),(2229491289/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1139633304917/10000000000000 : ℚ),(569816652459/5000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩]
          upperPowers := ![⟨(4093060817/2500000000000 : ℚ),(16372243269/10000000000000 : ℚ)⟩, ⟨(12674809013/10000000000000 : ℚ),(6337404507/5000000000000 : ℚ)⟩, ⟨(6716110832001/10000000000000 : ℚ),(3358055416001/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-1999657247667/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (21280908559203/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1247506069711/252500000000000 : ℚ), (6972024699589/1498000000000000 : ℚ), (-246123699120393/310000000000000 : ℚ)]
          pairSlope := ![(-3217547525343/31562500000000 : ℚ), (2718624533491/58515625000000 : ℚ), (2068754254379/1210937500000 : ℚ)]
          pairLower := ![(-87/304 : ℚ), (-5/64 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(7/152 : ℚ), (17/82 : ℚ), (113/128 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58813448459/10000000000000 : ℚ),(2940672423/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98522724811/2500000000000 : ℚ),(78818179849/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(341148374521/10000000000000 : ℚ),(170574187261/5000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2459161327/10000000000000 : ℚ),(153697583/625000000000 : ℚ)⟩, ⟨(35715332279/2500000000000 : ℚ),(142861329117/10000000000000 : ℚ)⟩, ⟨(714241168933/1000000000000 : ℚ),(7142411689331/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-748684241589/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (7883391569053/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4669887617587/1010000000000000 : ℚ), (639544943463/149800000000000 : ℚ), (-49992369084797/62000000000000 : ℚ)]
          pairSlope := ![(-6048705396039/63125000000000 : ℚ), (1008871813969/23406250000000 : ℚ), (519912627/302734375 : ℚ)]
          pairLower := ![(-87/304 : ℚ), (-5/64 : ℚ), (41/64 : ℚ)]
          pairUpper := ![(7/152 : ℚ), (17/82 : ℚ), (113/128 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26738722913/5000000000000 : ℚ),(53477445827/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(358335980411/10000000000000 : ℚ),(89583995103/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(320461299733/10000000000000 : ℚ),(160230649867/5000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(263548019/1250000000000 : ℚ),(2108384153/10000000000000 : ℚ)⟩, ⟨(132052442869/10000000000000 : ℚ),(13205244287/1000000000000 : ℚ)⟩, ⟨(443627357629/625000000000 : ℚ),(1419607544413/2000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (-7/16 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-777412345483/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (11739525111531/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2354678627/812500000000 : ℚ), (5815827328781/1007500000000000 : ℚ), (-2551815980809/2031250000000 : ℚ)]
          pairSlope := ![(-1424107800109/8125000000000 : ℚ), (-309208985001/6296875000000 : ℚ), (4583065980809/2031250000000 : ℚ)]
          pairLower := ![(-7/19 : ℚ), (-7/32 : ℚ), (51/64 : ℚ)]
          pairUpper := ![(5/304 : ℚ), (29/328 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22865068983/10000000000000 : ℚ),(2858133623/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27174826647/1250000000000 : ℚ),(217398613177/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(674729945903/10000000000000 : ℚ),(42170621619/625000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(541693401919/1000000000000 : ℚ),(5416934019191/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(19070863/1250000000000 : ℚ),(30513381/2000000000000 : ℚ)⟩, ⟨(14309195467/10000000000000 : ℚ),(3577298867/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-286019958319/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (854683329423/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(805816489019/292500000000000 : ℚ), (10696222304819/2015000000000000 : ℚ), (-2612965971429/2031250000000 : ℚ)]
          pairSlope := ![(-12193173056479/73125000000000 : ℚ), (-5755727238421/125937500000000 : ℚ), (4644215971429/2031250000000 : ℚ)]
          pairLower := ![(-7/19 : ℚ), (-7/32 : ℚ), (51/64 : ℚ)]
          pairUpper := ![(5/304 : ℚ), (29/328 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20429997021/10000000000000 : ℚ),(10214998511/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6070194101/312500000000 : ℚ),(194246211233/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(641870191403/10000000000000 : ℚ),(160467547851/2500000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(535578402857/1000000000000 : ℚ),(5355784028571/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(62120531/5000000000000 : ℚ),(124241063/10000000000000 : ℚ)⟩, ⟨(12674809013/10000000000000 : ℚ),(6337404507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 0 (11/16 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-7241246368369/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (47847975983847/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(454797097994423/58794000000000000 : ℚ), (6102421720551/3062000000000000 : ℚ), (-2345194841993/1796875000000 : ℚ)]
            pairSlope := ![(-36826852199689/2296640625000000 : ℚ), (113478706430739/1913750000000000 : ℚ), (4142069841993/1796875000000 : ℚ)]
            pairLower := ![(-871/4672 : ℚ), (-5/156 : ℚ), (105/128 : ℚ)]
            pairUpper := ![(11/76 : ℚ), (17/82 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(106488917181/5000000000000 : ℚ),(212977834363/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88607362933/1000000000000 : ℚ),(886073629331/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(26812133623/2500000000000 : ℚ),(107248534493/10000000000000 : ℚ)⟩, ⟨(462117697/5000000000000 : ℚ),(184847079/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(35715332279/2500000000000 : ℚ),(142861329117/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-2776551108923/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (18152469769577/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(520110668919859/73492500000000000 : ℚ), (14051302558993/7655000000000000 : ℚ), (-150182656463/112304687500 : ℚ)]
            pairSlope := ![(-68588985851231/4593281250000000 : ℚ), (26238445152777/478437500000000 : ℚ), (262487343963/112304687500 : ℚ)]
            pairLower := ![(-871/4672 : ℚ), (-5/156 : ℚ), (105/128 : ℚ)]
            pairUpper := ![(11/76 : ℚ), (17/82 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198325079207/10000000000000 : ℚ),(24790634901/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(825112262253/10000000000000 : ℚ),(412556131127/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12326141401/1250000000000 : ℚ),(98609131209/10000000000000 : ℚ)⟩, ⟨(155634137/2000000000000 : ℚ),(389085343/5000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(132052442869/10000000000000 : ℚ),(13205244287/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.split 1 (3/8 : ℚ)
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-3893990648949/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (32376489071139/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(36245846727329/8130000000000000 : ℚ), (27244290692663/14187500000000000 : ℚ), (-2171944042289/1617187500000 : ℚ)]
              pairSlope := ![(-40288990980253/813000000000000 : ℚ), (216519542947371/7093750000000000 : ℚ), (3789131542289/1617187500000 : ℚ)]
              pairLower := ![(-4/19 : ℚ), (-17/328 : ℚ), (1073/1280 : ℚ)]
              pairUpper := ![(11/151 : ℚ), (13/83 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28632284183/2500000000000 : ℚ),(114529136733/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(149891153107/2500000000000 : ℚ),(599564612429/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(37227790623/2500000000000 : ℚ),(148911162493/10000000000000 : ℚ)⟩, ⟨(67667901/200000000000 : ℚ),(3383395051/10000000000000 : ℚ)⟩, ⟨(621086845771/1000000000000 : ℚ),(6210868457711/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(4241236561/5000000000000 : ℚ),(8482473123/10000000000000 : ℚ)⟩, ⟨(67009472907/10000000000000 : ℚ),(16752368227/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-1476039646001/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (12142627505371/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(832107549007/203250000000000 : ℚ), (24655560057389/14187500000000000 : ℚ), (-2226483528487/1617187500000 : ℚ)]
              pairSlope := ![(-37385681142887/813000000000000 : ℚ), (24739501303661/886718750000000 : ℚ), (3843671028487/1617187500000 : ℚ)]
              pairLower := ![(-4/19 : ℚ), (-17/328 : ℚ), (1073/1280 : ℚ)]
              pairUpper := ![(11/151 : ℚ), (13/83 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26357850821/2500000000000 : ℚ),(21086280657/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13798440347/250000000000 : ℚ),(551937613881/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(137750306399/10000000000000 : ℚ),(172187883/12500000000 : ℚ)⟩, ⟨(2917974307/10000000000000 : ℚ),(729493577/2500000000000 : ℚ)⟩, ⟨(769541121439/1250000000000 : ℚ),(6156328971513/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(7441205169/10000000000000 : ℚ),(744120517/1000000000000 : ℚ)⟩, ⟨(61077248603/10000000000000 : ℚ),(15269312151/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-3689460016661/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (6259018071159/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(7686207550823/1454000000000000 : ℚ), (1333778295539/614000000000000 : ℚ), (-2345194841993/1796875000000 : ℚ)]
              pairSlope := ![(-21803468037/709960937500 : ℚ), (352352352569/23984375000000 : ℚ), (4142069841993/1796875000000 : ℚ)]
              pairLower := ![(-157/832 : ℚ), (-5/64 : ℚ), (105/128 : ℚ)]
              pairUpper := ![(4/39 : ℚ), (3/23 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1085135299/100000000000 : ℚ),(108513529901/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(144884677573/2500000000000 : ℚ),(579538710293/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(27703592421/2500000000000 : ℚ),(22162873937/2000000000000 : ℚ)⟩, ⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(5341061101/2500000000000 : ℚ),(4272848881/2000000000000 : ℚ)⟩, ⟨(2044241661/500000000000 : ℚ),(40884833221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-1397114496327/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (11725333467243/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(8769671265271/1817500000000000 : ℚ), (1947293501/1000000000000 : ℚ), (-150182656463/112304687500 : ℚ)]
              pairSlope := ![(-1616246393541/56796875000000 : ℚ), (2090728037/156250000000 : ℚ), (262487343963/112304687500 : ℚ)]
              pairLower := ![(-157/832 : ℚ), (-5/64 : ℚ), (105/128 : ℚ)]
              pairUpper := ![(4/39 : ℚ), (3/23 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99793892593/10000000000000 : ℚ),(49896946297/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33310606441/625000000000 : ℚ),(532969703057/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(20389890453/2000000000000 : ℚ),(50974726133/5000000000000 : ℚ)⟩, ⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(19065021827/10000000000000 : ℚ),(4766255457/2500000000000 : ℚ)⟩, ⟨(36925969057/10000000000000 : ℚ),(18462984529/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell011Data) reserveBounds (by decide +kernel)

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (5/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (5/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (3/4 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-24034898551/8000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (9981927463131/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(16795406308247/2108125000000000 : ℚ), (122567596459237/16565000000000000 : ℚ), (-94206267232961/191875000000000 : ℚ)]
          pairSlope := ![(-2128103489143/13175781250000 : ℚ), (-1712973050019/51765625000000 : ℚ), (6296542541401/4796875000000 : ℚ)]
          pairLower := ![(-7/19 : ℚ), (-29/140 : ℚ), (107/224 : ℚ)]
          pairUpper := ![(61/1280 : ℚ), (35/288 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17672719521/10000000000000 : ℚ),(8836359761/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5776578393/312500000000 : ℚ),(184850508577/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(674729945903/10000000000000 : ℚ),(42170621619/625000000000 : ℚ)⟩, ⟨(142537421449/10000000000000 : ℚ),(2850748429/200000000000 : ℚ)⟩, ⟨(1360399771291/10000000000000 : ℚ),(340099942823/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(2697265121/10000000000000 : ℚ),(1348632561/5000000000000 : ℚ)⟩, ⟨(33777227797/10000000000000 : ℚ),(16888613899/5000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-220016654883/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (723265022733/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(63723605333743/8432500000000000 : ℚ), (14053973920337/2070625000000000 : ℚ), (-759427929126853/1535000000000000 : ℚ)]
          pairSlope := ![(-4050506802583/26351562500000 : ℚ), (-3192481220229/103531250000000 : ℚ), (3142398118769/2398437500000 : ℚ)]
          pairLower := ![(-7/19 : ℚ), (-29/140 : ℚ), (107/224 : ℚ)]
          pairUpper := ![(61/1280 : ℚ), (35/288 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15715475347/10000000000000 : ℚ),(3928868837/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164378414257/10000000000000 : ℚ),(82189207129/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(641870191403/10000000000000 : ℚ),(160467547851/2500000000000 : ℚ)⟩, ⟨(131747503999/10000000000000 : ℚ),(8234219/625000000 : ℚ)⟩, ⟨(1311062326921/10000000000000 : ℚ),(655531163461/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(579121433/2500000000000 : ℚ),(2316485733/10000000000000 : ℚ)⟩, ⟨(30398893833/10000000000000 : ℚ),(15199446917/5000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-137774939563/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (3949077865887/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(7450214103083/563250000000000 : ℚ), (174038831159/106250000000000 : ℚ), (-2369019030464661/7415000000000000 : ℚ)]
          pairSlope := ![(-965898305209/8800781250000 : ℚ), (-462372629109/3320312500000 : ℚ), (614604027891/579296875000 : ℚ)]
          pairLower := ![(-215/656 : ℚ), (-41/128 : ℚ), (81/224 : ℚ)]
          pairUpper := ![(13/128 : ℚ), (3/256 : ℚ), (397/512 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4052204103/10000000000000 : ℚ),(506525513/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7313107159/1000000000000 : ℚ),(73131071591/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(491975499639/10000000000000 : ℚ),(12299387491/250000000000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(128312774893/2000000000000 : ℚ),(320781937233/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(20805594659/10000000000000 : ℚ),(1040279733/500000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1006318529023/2000000000000 : ℚ),(1257898161279/2500000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-49090653847/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (1392207877401/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2332635569469/187750000000000 : ℚ), (1314548334103/850000000000000 : ℚ), (-4744031695571923/14830000000000000 : ℚ)]
          pairSlope := ![(-6105294296959/58671875000000 : ℚ), (-436796912081/3320312500000 : ℚ), (30507743658273/28964843750000 : ℚ)]
          pairLower := ![(-215/656 : ℚ), (-41/128 : ℚ), (81/224 : ℚ)]
          pairUpper := ![(13/128 : ℚ), (3/256 : ℚ), (397/512 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3506475273/10000000000000 : ℚ),(1753237637/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12656435249/2000000000000 : ℚ),(31641088123/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(465286237039/10000000000000 : ℚ),(5816077963/125000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(304874959643/5000000000000 : ℚ),(609749919287/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9278693021/5000000000000 : ℚ),(18557386043/10000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(198719960533/400000000000 : ℚ),(2483999506663/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-4796204322673/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (36915858999351/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(10633529051753/930000000000000 : ℚ), (9718371385353/1915000000000000 : ℚ), (-814590564791801/1370000000000000 : ℚ)]
          pairSlope := ![(-238628797429/14531250000000 : ℚ), (1543172666301/23937500000000 : ℚ), (31121305173511/21406250000000 : ℚ)]
          pairLower := ![(-4/19 : ℚ), (-19/280 : ℚ), (241/448 : ℚ)]
          pairUpper := ![(11/64 : ℚ), (17/72 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70532416509/5000000000000 : ℚ),(141064833019/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(341813509253/5000000000000 : ℚ),(683627018507/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(37227790623/2500000000000 : ℚ),(148911162493/10000000000000 : ℚ)⟩, ⟨(1400677117/2000000000000 : ℚ),(3501692793/5000000000000 : ℚ)⟩, ⟨(374994909963/2000000000000 : ℚ),(234371818727/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(86114110537/10000000000000 : ℚ),(43057055269/5000000000000 : ℚ)⟩, ⟨(202961819401/10000000000000 : ℚ),(101480909701/5000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-1825058424473/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (13898626254513/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1530529996891/145312500000000 : ℚ), (17966206245843/3830000000000000 : ℚ), (-32933540729381/54800000000000 : ℚ)]
          pairSlope := ![(-1118991089587/72656250000000 : ℚ), (230211726129/3830000000000 : ℚ), (31147653748309/21406250000000 : ℚ)]
          pairLower := ![(-4/19 : ℚ), (-19/280 : ℚ), (241/448 : ℚ)]
          pairUpper := ![(11/64 : ℚ), (17/72 : ℚ), (27/32 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2036895563/156250000000 : ℚ),(130361316033/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(631755738841/10000000000000 : ℚ),(315877869421/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(137750306399/10000000000000 : ℚ),(172187883/12500000000 : ℚ)⟩, ⟨(1224384469/2000000000000 : ℚ),(3060961173/5000000000000 : ℚ)⟩, ⟨(363548472513/2000000000000 : ℚ),(908871181283/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39428019263/5000000000000 : ℚ),(78856038527/10000000000000 : ℚ)⟩, ⟨(37765928299/2000000000000 : ℚ),(23603705187/1250000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-1696432094257/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (3837537138807/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(56067536824379/8270000000000000 : ℚ), (5067487881781/790000000000000 : ℚ), (-1718024443737487/4870000000000000 : ℚ)]
            pairSlope := ![(-813411534889/64609375000000 : ℚ), (-1927457577/192871093750 : ℚ), (10021922050749/9511718750000 : ℚ)]
            pairLower := ![(-229/1312 : ℚ), (-43/256 : ℚ), (195/448 : ℚ)]
            pairUpper := ![(9/64 : ℚ), (9/64 : ℚ), (181/256 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24947530797/5000000000000 : ℚ),(9979012319/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88831878213/2500000000000 : ℚ),(355327512853/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22442666527/2500000000000 : ℚ),(89770666109/10000000000000 : ℚ)⟩, ⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(529191448079/5000000000000 : ℚ),(1058382896159/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-633223516391/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (7086355785157/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(10231110764577/1654000000000000 : ℚ), (923524324767/158000000000000 : ℚ), (-430020852477599/1217500000000000 : ℚ)]
            pairSlope := ![(-151107929537/12921875000000 : ℚ), (-1144513919/123437500000 : ℚ), (19873887232451/19023437500000 : ℚ)]
            pairLower := ![(-229/1312 : ℚ), (-43/256 : ℚ), (195/448 : ℚ)]
            pairUpper := ![(9/64 : ℚ), (9/64 : ℚ), (181/256 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45230251169/10000000000000 : ℚ),(4523025117/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(322107081143/10000000000000 : ℚ),(40263385143/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(41133866517/5000000000000 : ℚ),(16453546607/2000000000000 : ℚ)⟩, ⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(1015267870911/10000000000000 : ℚ),(15863560483/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-4511807977583/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (35522061162219/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1538279230879/214875000000000 : ℚ), (5067487881781/790000000000000 : ℚ), (-2486507855221889/4090000000000000 : ℚ)]
            pairSlope := ![(1435876919521/33574218750000 : ℚ), (-1927457577/192871093750 : ℚ), (23112475641003/15976562500000 : ℚ)]
            pairLower := ![(-571/5248 : ℚ), (-43/256 : ℚ), (1033/1792 : ℚ)]
            pairUpper := ![(7/32 : ℚ), (9/64 : ℚ), (103/128 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132700234633/10000000000000 : ℚ),(66350117317/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82226993431/1250000000000 : ℚ),(657815947449/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(25057293563/10000000000000 : ℚ),(6264323391/2500000000000 : ℚ)⟩, ⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(2259738858051/10000000000000 : ℚ),(564934714513/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-1714897199341/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (13358738340673/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(113142251559929/17190000000000000 : ℚ), (923524324767/158000000000000 : ℚ), (-628237883312177/1022500000000000 : ℚ)]
            pairSlope := ![(5355897799117/134296875000000 : ℚ), (-1144513919/123437500000 : ℚ), (11560759921193/7988281250000 : ℚ)]
            pairLower := ![(-571/5248 : ℚ), (-43/256 : ℚ), (1033/1792 : ℚ)]
            pairUpper := ![(7/32 : ℚ), (9/64 : ℚ), (103/128 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61246328547/5000000000000 : ℚ),(24498531419/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(607215379121/10000000000000 : ℚ),(303607689561/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22426746557/10000000000000 : ℚ),(11213373279/5000000000000 : ℚ)⟩, ⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(2198347629913/10000000000000 : ℚ),(1099173814957/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (3/4 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 1 (3/4 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-4934725252707/200000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (37583613976653/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(161545548876453/9110000000000000 : ℚ), (122567596459237/16565000000000000 : ℚ), (-2600346537067/2285156250000 : ℚ)]
        pairSlope := ![(-416138160189/28468750000000 : ℚ), (-1712973050019/51765625000000 : ℚ), (4885502787067/2285156250000 : ℚ)]
        pairLower := ![(-73/304 : ℚ), (-29/140 : ℚ), (331/448 : ℚ)]
        pairUpper := ![(67/320 : ℚ), (35/288 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(145138978019/10000000000000 : ℚ),(7256948901/500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(695992851419/10000000000000 : ℚ),(34799642571/500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(106214314591/5000000000000 : ℚ),(212428629183/10000000000000 : ℚ)⟩, ⟨(142537421449/10000000000000 : ℚ),(2850748429/200000000000 : ℚ)⟩, ⟨(4416568243351/10000000000000 : ℚ),(552071030419/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(146722603889/10000000000000 : ℚ),(14672260389/1000000000000 : ℚ)⟩, ⟨(33777227797/10000000000000 : ℚ),(16888613899/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-1878758941371/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (14157495226941/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(149970020144749/9110000000000000 : ℚ), (14053973920337/2070625000000000 : ℚ), (-21267124199453/18281250000000 : ℚ)]
        pairSlope := ![(-49174873959/3558593750000 : ℚ), (-3192481220229/103531250000000 : ℚ), (39548374199453/18281250000000 : ℚ)]
        pairLower := ![(-73/304 : ℚ), (-29/140 : ℚ), (331/448 : ℚ)]
        pairUpper := ![(67/320 : ℚ), (35/288 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134197067239/10000000000000 : ℚ),(3354926681/250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(128704502063/2000000000000 : ℚ),(160880627579/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(98902100369/5000000000000 : ℚ),(197804200739/10000000000000 : ℚ)⟩, ⟨(131747503999/10000000000000 : ℚ),(8234219/625000000 : ℚ)⟩, ⟨(217511612861/500000000000 : ℚ),(4350232257221/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(67844285237/5000000000000 : ℚ),(5427542819/400000000000 : ℚ)⟩, ⟨(30398893833/10000000000000 : ℚ),(15199446917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 0 (9/16 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-17071213422171/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (82105036695297/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2651516555669/366250000000000 : ℚ), (30095267852959/12830000000000000 : ℚ), (-6462835999471/5390625000000 : ℚ)]
          pairSlope := ![(659638506491/5722656250000 : ℚ), (121926042232839/1603750000000000 : ℚ), (11853460999471/5390625000000 : ℚ)]
          pairLower := ![(-139/2368 : ℚ), (-2/67 : ℚ), (689/896 : ℚ)]
          pairUpper := ![(5/16 : ℚ), (17/72 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100418902483/2000000000000 : ℚ),(15690453513/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(304092728501/2000000000000 : ℚ),(760231821253/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4734884351/10000000000000 : ℚ),(9247821/19531250000 : ℚ)⟩, ⟨(190686097/2500000000000 : ℚ),(762744389/10000000000000 : ℚ)⟩, ⟨(245997264297/500000000000 : ℚ),(4919945285941/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(202961819401/10000000000000 : ℚ),(101480909701/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-6650495168153/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (31647484241483/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1195517283061/175800000000000 : ℚ), (27920339097187/12830000000000000 : ℚ), (-143752992547/117187500000 : ℚ)]
          pairSlope := ![(2990026564009/27468750000000 : ℚ), (113478401087037/1603750000000000 : ℚ), (260940492547/117187500000 : ℚ)]
          pairLower := ![(-139/2368 : ℚ), (-2/67 : ℚ), (689/896 : ℚ)]
          pairUpper := ![(5/16 : ℚ), (17/72 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7422427643/156250000000 : ℚ),(475035369153/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44953812843/312500000000 : ℚ),(1438522010977/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(513630783/1250000000000 : ℚ),(821809253/2000000000000 : ℚ)⟩, ⟨(39995101/625000000000 : ℚ),(639921617/10000000000000 : ℚ)⟩, ⟨(4855744575501/10000000000000 : ℚ),(2427872287751/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(37765928299/2000000000000 : ℚ),(23603705187/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-11005862830701/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (62278338905577/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(247248256914619/29245000000000000 : ℚ), (92173462035033/26630000000000000 : ℚ), (-2381662500727/1976562500000 : ℚ)]
          pairSlope := ![(12459138953949/182781250000000 : ℚ), (5417517089859/133150000000000 : ℚ), (4358225000727/1976562500000 : ℚ)]
          pairLower := ![(-59/608 : ℚ), (-19/280 : ℚ), (2569/3328 : ℚ)]
          pairUpper := ![(7/27 : ℚ), (7/37 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8092546199/250000000000 : ℚ),(323701847961/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46132102893/400000000000 : ℚ),(576651286163/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18397582851/10000000000000 : ℚ),(4599395713/2500000000000 : ℚ)⟩, ⟨(1400677117/2000000000000 : ℚ),(3501692793/5000000000000 : ℚ)⟩, ⟨(2485639422657/5000000000000 : ℚ),(994255769063/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(261265788581/10000000000000 : ℚ),(130632894291/5000000000000 : ℚ)⟩, ⟨(11158865759/1000000000000 : ℚ),(111588657591/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-4252881777841/80000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (23810912407601/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(458712006254181/58490000000000000 : ℚ), (21044879736737/6657500000000000 : ℚ), (-12185331153023/9882812500000 : ℚ)]
          pairSlope := ![(584412233229/9139062500000 : ℚ), (500145134923/13315000000000 : ℚ), (22068143653023/9882812500000 : ℚ)]
          pairLower := ![(-59/608 : ℚ), (-19/280 : ℚ), (2569/3328 : ℚ)]
          pairUpper := ![(7/27 : ℚ), (7/37 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(75944317461/2500000000000 : ℚ),(60755453969/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216462840069/2000000000000 : ℚ),(541157100173/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4093060817/2500000000000 : ℚ),(16372243269/10000000000000 : ℚ)⟩, ⟨(1224384469/2000000000000 : ℚ),(3060961173/5000000000000 : ℚ)⟩, ⟨(2453675732343/5000000000000 : ℚ),(4907351464687/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(61053317467/2500000000000 : ℚ),(244213269869/10000000000000 : ℚ)⟩, ⟨(20535007439/2000000000000 : ℚ),(25668759299/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 0 (9/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-3613583369329/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (30888297589383/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(12848211963473/1842500000000000 : ℚ), (1945121979701/1330000000000000 : ℚ), (-261297612399139/302500000000000 : ℚ)]
            pairSlope := ![(136637286003/5757812500000 : ℚ), (-96849841727/779296875000 : ℚ), (1056945498427/590820312500 : ℚ)]
            pairLower := ![(-37/288 : ℚ), (-3/10 : ℚ), (305/448 : ℚ)]
            pairUpper := ![(49/256 : ℚ), (3/256 : ℚ), (5897/6656 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53140931901/5000000000000 : ℚ),(106281863803/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(286002755457/5000000000000 : ℚ),(114401102183/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7849010927/2000000000000 : ℚ),(9811263659/2500000000000 : ℚ)⟩, ⟨(24216278639/625000000000 : ℚ),(15498418329/400000000000 : ℚ)⟩, ⟨(3541269087923/10000000000000 : ℚ),(885317271981/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(11515465797/1000000000000 : ℚ),(115154657971/10000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(288461654727/400000000000 : ℚ),(450721335511/625000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-1367855260251/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (462738711083/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(23500347031543/3685000000000000 : ℚ), (915190531119/665000000000000 : ℚ), (-8397276990748033/9559000000000000 : ℚ)]
            pairSlope := ![(317699178219/14394531250000 : ℚ), (-182387564441/1558593750000 : ℚ), (336169900269021/186699218750000 : ℚ)]
            pairLower := ![(-37/288 : ℚ), (-3/10 : ℚ), (305/448 : ℚ)]
            pairUpper := ![(49/256 : ℚ), (3/256 : ℚ), (5897/6656 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97703947159/10000000000000 : ℚ),(2442598679/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131459861103/2500000000000 : ℚ),(525839444413/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(35418111421/10000000000000 : ℚ),(17709055711/5000000000000 : ℚ)⟩, ⟨(364824041797/10000000000000 : ℚ),(182412020899/5000000000000 : ℚ)⟩, ⟨(3473841664609/10000000000000 : ℚ),(347384166461/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(106017928803/10000000000000 : ℚ),(26504482201/2500000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(179200409821/250000000000 : ℚ),(7168016392841/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-259130598528809/200000000000000 : ℚ), (-17/10 : ℚ), (-1772157336929/40000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (455116426637229/200000000000000 : ℚ), (27/10 : ℚ), (54332069619951/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(105024423857/22070312500000 : ℚ), (1945121979701/1330000000000000 : ℚ), (-15054466074521/11171875000000 : ℚ)]
            pairSlope := ![(8723375375031/88281250000000 : ℚ), (-96849841727/779296875000 : ℚ), (26226341074521/11171875000000 : ℚ)]
            pairLower := ![(-79/1728 : ℚ), (-3/10 : ℚ), (753/896 : ℚ)]
            pairUpper := ![(9/32 : ℚ), (3/256 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65152843269/2500000000000 : ℚ),(260611373077/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(8428081974763/10000000000000 : ℚ),(2107020493691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503074718703/5000000000000 : ℚ),(1006149437407/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(150697161/625000000000 : ℚ),(2411154577/10000000000000 : ℚ)⟩, ⟨(24216278639/625000000000 : ℚ),(15498418329/400000000000 : ℚ)⟩, ⟨(195418120203/312500000000 : ℚ),(6253379846497/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(325499131429/10000000000000 : ℚ),(32549913143/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-136410542213/3200000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (4137916369257/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(25138429360639/5650000000000000 : ℚ), (915190531119/665000000000000 : ℚ), (-15433374272231/11171875000000 : ℚ)]
            pairSlope := ![(8192577018177/88281250000000 : ℚ), (-182387564441/1558593750000 : ℚ), (26605249272231/11171875000000 : ℚ)]
            pairLower := ![(-79/1728 : ℚ), (-3/10 : ℚ), (753/896 : ℚ)]
            pairUpper := ![(9/32 : ℚ), (3/256 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4871805079/200000000000 : ℚ),(243590253951/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(940435538467/10000000000000 : ℚ),(235108884617/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2066470553/10000000000000 : ℚ),(1033235277/5000000000000 : ℚ)⟩, ⟨(364824041797/10000000000000 : ℚ),(182412020899/5000000000000 : ℚ)⟩, ⟨(3099625051983/5000000000000 : ℚ),(6199250103967/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(76373812251/2500000000000 : ℚ),(61099049801/2000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-1513351155529/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (714257801793/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1202761129134227/180890000000000000 : ℚ), (-116287773592473/24910000000000000 : ℚ), (-449620725770647/512500000000000 : ℚ)]
            pairSlope := ![(-11744978351953/706601562500000 : ℚ), (-30931955394479/194609375000000 : ℚ), (3613471908567/2001953125000 : ℚ)]
            pairLower := ![(-235/1312 : ℚ), (-41/128 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(189/1408 : ℚ), (-2/67 : ℚ), (909/1024 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22255164051/5000000000000 : ℚ),(44510328103/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(330674908237/10000000000000 : ℚ),(165337454119/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(48131775001/5000000000000 : ℚ),(96263550003/10000000000000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(145444160107/400000000000 : ℚ),(909026000669/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(11044847199/2500000000000 : ℚ),(44179388797/10000000000000 : ℚ)⟩, ⟨(190686097/2500000000000 : ℚ),(762744389/10000000000000 : ℚ)⟩, ⟨(3624787955621/5000000000000 : ℚ),(7249575911243/10000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-563691919193/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (6580772846989/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(274414919495001/45222500000000000 : ℚ), (-110074666517333/24910000000000000 : ℚ), (-1829519645792311/2050000000000000 : ℚ)]
            pairSlope := ![(-5454087704703/353300781250000 : ℚ), (-1461289776323/9730468750000 : ℚ), (454738302038/250244140625 : ℚ)]
            pairLower := ![(-235/1312 : ℚ), (-41/128 : ℚ), (11/16 : ℚ)]
            pairUpper := ![(189/1408 : ℚ), (-2/67 : ℚ), (909/1024 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1258240891/312500000000 : ℚ),(40263708513/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(299126038499/10000000000000 : ℚ),(598252077/20000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17666420791/2000000000000 : ℚ),(22083025989/2500000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(35686169331/100000000000 : ℚ),(3568616933101/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(39958820543/10000000000000 : ℚ),(624356571/156250000000 : ℚ)⟩, ⟨(39995101/625000000000 : ℚ),(639921617/10000000000000 : ℚ)⟩, ⟨(1801630837351/2500000000000 : ℚ),(1441304669881/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-259130598528809/200000000000000 : ℚ), (-17/10 : ℚ), (-4475045092431/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (455116426637229/200000000000000 : ℚ), (27/10 : ℚ), (35339545742283/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(623364266593683/92570000000000000 : ℚ), (-116287773592473/24910000000000000 : ℚ), (-2116624711111/1562500000000 : ℚ)]
            pairSlope := ![(30841549827297/723203125000000 : ℚ), (-30931955394479/194609375000000 : ℚ), (3679124711111/1562500000000 : ℚ)]
            pairLower := ![(-275/2624 : ℚ), (-41/128 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(19/88 : ℚ), (-2/67 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26323794661/2000000000000 : ℚ),(65809486653/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(8428081974763/10000000000000 : ℚ),(2107020493691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81804504033/1250000000000 : ℚ),(130887206453/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5661557717/2500000000000 : ℚ),(22646230869/10000000000000 : ℚ)⟩, ⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(79707926581/5000000000000 : ℚ),(159415853163/10000000000000 : ℚ)⟩, ⟨(190686097/2500000000000 : ℚ),(762744389/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-1700666273821/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (2657617312273/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(572731910840547/92570000000000000 : ℚ), (-110074666517333/24910000000000000 : ℚ), (-2170092816247/1562500000000 : ℚ)]
            pairSlope := ![(2298712424987/57856250000000 : ℚ), (-1461289776323/9730468750000 : ℚ), (3732592816247/1562500000000 : ℚ)]
            pairLower := ![(-275/2624 : ℚ), (-41/128 : ℚ), (27/32 : ℚ)]
            pairUpper := ![(19/88 : ℚ), (-2/67 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60738081207/5000000000000 : ℚ),(24295232483/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(604003934607/10000000000000 : ℚ),(37750245913/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4046172269/2000000000000 : ℚ),(10115430673/5000000000000 : ℚ)⟩, ⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14765394477/1000000000000 : ℚ),(147653944771/10000000000000 : ℚ)⟩, ⟨(39995101/625000000000 : ℚ),(639921617/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (9/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-11524642272111/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (64110878401977/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-188299574463/850000000000000 : ℚ), (1695884959171/310000000000000 : ℚ), (-2526752386391977/2667500000000000 : ℚ)]
            pairSlope := ![(423741411693/3320312500000 : ℚ), (-4767708833/1453125000000 : ℚ), (157452703480527/83359375000000 : ℚ)]
            pairLower := ![(1/576 : ℚ), (-3/20 : ℚ), (643/896 : ℚ)]
            pairUpper := ![(19/64 : ℚ), (9/64 : ℚ), (1499/1664 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13558402673/400000000000 : ℚ),(169480033413/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47489539557/400000000000 : ℚ),(593619244463/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(43/1220703125 : ℚ),(352257/10000000000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(1020652748661/2500000000000 : ℚ),(816522198929/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(47082423109/1250000000000 : ℚ),(376659384873/10000000000000 : ℚ)⟩, ⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(3771554986119/5000000000000 : ℚ),(7543109972239/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-4457148468371/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (24532464370623/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-354424522193/1700000000000000 : ℚ), (12320524173/2480000000000 : ℚ), (-10295241635447627/10670000000000000 : ℚ)]
            pairSlope := ![(3190212919827/26562500000000 : ℚ), (-4409638907/1453125000000 : ℚ), (39680409550509/20839843750000 : ℚ)]
            pairLower := ![(1/576 : ℚ), (-3/20 : ℚ), (643/896 : ℚ)]
            pairUpper := ![(19/64 : ℚ), (9/64 : ℚ), (1499/1664 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(318367747739/10000000000000 : ℚ),(15918387387/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(557556008423/5000000000000 : ℚ),(1115112016847/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8011/312500000000 : ℚ),(256353/10000000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(401544007441/1000000000000 : ℚ),(4015440074411/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(70893671711/2000000000000 : ℚ),(88617089639/2500000000000 : ℚ)⟩, ⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(3751913863601/5000000000000 : ℚ),(7503827727203/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-19935541819853/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (90528213635883/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-171441503164977/10370000000000000 : ℚ), (1695884959171/310000000000000 : ℚ), (-1245931813877/898437500000 : ℚ)]
            pairSlope := ![(235777586913/1012695312500 : ℚ), (-4767708833/1453125000000 : ℚ), (2144369313877/898437500000 : ℚ)]
            pairLower := ![(259/3456 : ℚ), (-3/20 : ℚ), (1539/1792 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (9/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73292433161/1250000000000 : ℚ),(586339465289/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(209556050083/1250000000000 : ℚ),(335289680133/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4578574509/5000000000000 : ℚ),(9157149019/10000000000000 : ℚ)⟩, ⟨(14906868079/2500000000000 : ℚ),(59627472317/10000000000000 : ℚ)⟩, ⟨(3315138396239/5000000000000 : ℚ),(6630276792479/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩, ⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-7788702381667/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (55991332243/128000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-41027670355757/2592500000000000 : ℚ), (12320524173/2480000000000 : ℚ), (-638959229511/449218750000 : ℚ)]
            pairSlope := ![(17977702978701/81015625000000 : ℚ), (-4409638907/1453125000000 : ℚ), (1088177979511/449218750000 : ℚ)]
            pairLower := ![(259/3456 : ℚ), (-3/20 : ℚ), (1539/1792 : ℚ)]
            pairUpper := ![(3/8 : ℚ), (9/64 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(556335884403/10000000000000 : ℚ),(139083971101/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(397665711953/2500000000000 : ℚ),(1590662847813/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2011113549/2500000000000 : ℚ),(8044454197/10000000000000 : ℚ)⟩, ⟨(27115709139/5000000000000 : ℚ),(54231418279/10000000000000 : ℚ)⟩, ⟨(6580012064393/10000000000000 : ℚ),(3290006032197/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩, ⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-7258337601691/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (47919051356787/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(300072135598309/83770000000000000 : ℚ), (41945856316071/9346000000000000 : ℚ), (-81578142895019/85000000000000 : ℚ)]
            pairSlope := ![(51319884859529/654453125000000 : ℚ), (-489718133491/22817382812500 : ℚ), (1263928169179/664062500000 : ℚ)]
            pairLower := ![(-113/2624 : ℚ), (-43/256 : ℚ), (301/416 : ℚ)]
            pairUpper := ![(87/352 : ℚ), (7/67 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42696103539/2000000000000 : ℚ),(3335633089/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44369491997/500000000000 : ℚ),(887389839941/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1025839597/5000000000000 : ℚ),(410335839/2000000000000 : ℚ)⟩, ⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(4174241249377/10000000000000 : ℚ),(2087120624689/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7176072411/312500000000 : ℚ),(229634317153/10000000000000 : ℚ)⟩, ⟨(11228784449/5000000000000 : ℚ),(22457568899/10000000000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-2783225999719/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (18180227880551/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(139337708111863/41885000000000000 : ℚ), (11902710851249/2920625000000000 : ℚ), (-41558121720619/42500000000000 : ℚ)]
            pairSlope := ![(11972971039777/163613281250000 : ℚ), (-451963364419/22817382812500 : ℚ), (1274387340577/664062500000 : ℚ)]
            pairLower := ![(-113/2624 : ℚ), (-43/256 : ℚ), (301/416 : ℚ)]
            pairUpper := ![(87/352 : ℚ), (7/67 : ℚ), (231/256 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198801857121/10000000000000 : ℚ),(99400928561/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82637399457/1000000000000 : ℚ),(826373994571/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1753134293/10000000000000 : ℚ),(876567147/5000000000000 : ℚ)⟩, ⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(4107250618267/10000000000000 : ℚ),(1026812654567/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(214133995309/10000000000000 : ℚ),(21413399531/1000000000000 : ℚ)⟩, ⟨(20059213583/10000000000000 : ℚ),(1253700849/625000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-13048406682549/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (69324647879997/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-41989035211191/12185000000000000 : ℚ), (41945856316071/9346000000000000 : ℚ), (-25032684513531/17968750000000 : ℚ)]
            pairSlope := ![(102334647396839/666367187500000 : ℚ), (-489718133491/22817382812500 : ℚ), (43001434513531/17968750000000 : ℚ)]
            pairLower := ![(119/5248 : ℚ), (-43/256 : ℚ), (717/832 : ℚ)]
            pairUpper := ![(7/22 : ℚ), (7/67 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(95944166783/2500000000000 : ℚ),(383776667133/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(256757955111/2000000000000 : ℚ),(320947443889/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(363072591/10000000000000 : ℚ),(22692037/625000000000 : ℚ)⟩, ⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(836524668139/1250000000000 : ℚ),(6692197345113/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(454175256169/10000000000000 : ℚ),(45417525617/1000000000000 : ℚ)⟩, ⟨(11228784449/5000000000000 : ℚ),(22457568899/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-5058081646461/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (26588621767037/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-15883228244763/4874000000000000 : ℚ), (11902710851249/2920625000000000 : ℚ), (-25677364572437/17968750000000 : ℚ)]
            pairSlope := ![(193298928099343/1332734375000000 : ℚ), (-451963364419/22817382812500 : ℚ), (43646114572437/17968750000000 : ℚ)]
            pairLower := ![(119/5248 : ℚ), (-43/256 : ℚ), (717/832 : ℚ)]
            pairUpper := ![(7/22 : ℚ), (7/67 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180645773087/5000000000000 : ℚ),(14451661847/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1208573716683/10000000000000 : ℚ),(302143429171/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(300449247/10000000000000 : ℚ),(9389039/312500000000 : ℚ)⟩, ⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(132852131427/200000000000 : ℚ),(6642606571351/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21445058837/500000000000 : ℚ),(428901176741/10000000000000 : ℚ)⟩, ⟨(20059213583/10000000000000 : ℚ),(1253700849/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (3/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 1 (3/4 : ℚ)
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-13531789/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (11831936733/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-26912068527427/2485000000000000 : ℚ), (47612617719/26000000000000 : ℚ), (-637466278031/1250000000000 : ℚ)]
          pairSlope := ![(-19899085718633/77656250000000 : ℚ), (-448551465777/4062500000000 : ℚ), (2191532076451/1640625000000 : ℚ)]
          pairLower := ![(-27/64 : ℚ), (-43/152 : ℚ), (63/128 : ℚ)]
          pairUpper := ![(-113/2624 : ℚ), (5/304 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49749/1250000000000 : ℚ),(397993/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(219109939/10000000000000 : ℚ),(10955497/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(48636939371/500000000000 : ℚ),(972738787421/10000000000000 : ℚ)⟩, ⟨(165332086633/5000000000000 : ℚ),(330664173267/10000000000000 : ℚ)⟩, ⟨(92179125319/625000000000 : ℚ),(294973201021/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1025839597/5000000000000 : ℚ),(410335839/2000000000000 : ℚ)⟩, ⟨(19070863/1250000000000 : ℚ),(30513381/2000000000000 : ℚ)⟩, ⟨(2928965079003/5000000000000 : ℚ),(5857930158007/10000000000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-4064113/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (3515972009/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-14762338429443/1420000000000000 : ℚ), (1562851533043/910000000000000 : ℚ), (-10283080891231/20000000000000 : ℚ)]
          pairSlope := ![(-5446571889087/22187500000000 : ℚ), (-2947936632989/28437500000000 : ℚ), (1458899058961/1093750000000 : ℚ)]
          pairLower := ![(-27/64 : ℚ), (-43/152 : ℚ), (63/128 : ℚ)]
          pairUpper := ![(-113/2624 : ℚ), (5/304 : ℚ), (105/128 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72573/2500000000000 : ℚ),(290293/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(159816909/10000000000000 : ℚ),(15981691/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(465827825971/5000000000000 : ℚ),(931655651943/10000000000000 : ℚ)⟩, ⟨(77608340081/2500000000000 : ℚ),(12417334413/400000000000 : ℚ)⟩, ⟨(355876329927/2500000000000 : ℚ),(1423505319709/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1753134293/10000000000000 : ℚ),(876567147/5000000000000 : ℚ)⟩, ⟨(62120531/5000000000000 : ℚ),(124241063/10000000000000 : ℚ)⟩, ⟨(5800202496591/10000000000000 : ℚ),(362512656037/625000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-6781293646711/40000000000000 : ℚ), (-17/10 : ℚ), (-3913827297/40000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (126476798936877/200000000000000 : ℚ), (27/10 : ℚ), (-1155639890907/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(3512021893361/4883750000000000 : ℚ), (-32489376267561/2405000000000000 : ℚ), (-3519318400771/9843750000000 : ℚ)]
          pairSlope := ![(-12358135988737/61046875000000 : ℚ), (-6295153513341/30062500000000 : ℚ), (13751035247/12304687500 : ℚ)]
          pairLower := ![(-11/28 : ℚ), (-17/48 : ℚ), (25/64 : ℚ)]
          pairUpper := ![(5/1408 : ℚ), (-19/280 : ℚ), (251/320 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(997249065691/10000000000000 : ℚ),(249312266423/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(143890709/2500000000000 : ℚ),(575562837/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(93686517731/400000000000 : ℚ),(585540735819/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(133754617/62500000000 : ℚ),(21400738721/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(802478795063/10000000000000 : ℚ),(100309849383/1250000000000 : ℚ)⟩, ⟨(606541815427/10000000000000 : ℚ),(151635453857/2500000000000 : ℚ)⟩, ⟨(790227417311/10000000000000 : ℚ),(24694606791/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(1216079/5000000000000 : ℚ),(2432159/10000000000000 : ℚ)⟩, ⟨(1400677117/2000000000000 : ℚ),(3501692793/5000000000000 : ℚ)⟩, ⟨(5190558696351/10000000000000 : ℚ),(162204959261/312500000000 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-13377994110009/80000000000000 : ℚ), (-7/4 : ℚ), (-6725181033/80000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (49374090974769/80000000000000 : ℚ), (11/4 : ℚ), (-392947603609/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(13405975331189/19535000000000000 : ℚ), (-1192425650313/92500000000000 : ℚ), (-14117131849759/39375000000000 : ℚ)]
          pairSlope := ![(-58970523462389/305234375000000 : ℚ), (-920355160431/4625000000000 : ℚ), (1093490766493/984375000000 : ℚ)]
          pairLower := ![(-11/28 : ℚ), (-17/48 : ℚ), (25/64 : ℚ)]
          pairUpper := ![(5/1408 : ℚ), (-19/280 : ℚ), (251/320 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(59723187991/625000000000 : ℚ),(955571007857/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60046259/1250000000000 : ℚ),(480370073/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(2244276862489/10000000000000 : ℚ),(224427686249/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17861254709/10000000000000 : ℚ),(1786125471/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(30634111541/400000000000 : ℚ),(382926394263/5000000000000 : ℚ)⟩, ⟨(2249474973/39062500000 : ℚ),(575865593089/10000000000000 : ℚ)⟩, ⟨(753945746461/10000000000000 : ℚ),(376972873231/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(458617/2500000000000 : ℚ),(1834469/10000000000000 : ℚ)⟩, ⟨(1224384469/2000000000000 : ℚ),(3060961173/5000000000000 : ℚ)⟩, ⟨(5127908812433/10000000000000 : ℚ),(2563954406217/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (3/4 : ℚ)
      (.split 0 (11/16 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-1836912686371/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (20173329394893/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(573993148826967/83855000000000000 : ℚ), (48097937519649/13730000000000000 : ℚ), (-153209167273687/250000000000000 : ℚ)]
            pairSlope := ![(-36673206452337/655117187500000 : ℚ), (22665304128381/1716250000000000 : ℚ), (1440884488407/976562500000 : ℚ)]
            pairLower := ![(-293/1248 : ℚ), (-15/146 : ℚ), (141/256 : ℚ)]
            pairUpper := ![(61/656 : ℚ), (11/76 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10805368743/2000000000000 : ℚ),(13506710929/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(373580173979/10000000000000 : ℚ),(18679008699/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(39975434253/2000000000000 : ℚ),(99938585633/5000000000000 : ℚ)⟩, ⟨(2682895159/1250000000000 : ℚ),(21463161273/10000000000000 : ℚ)⟩, ⟨(1998221823667/10000000000000 : ℚ),(499555455917/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(16396463561/10000000000000 : ℚ),(8198231781/5000000000000 : ℚ)⟩, ⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-686671339449/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (7461356479423/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(529729535007717/83855000000000000 : ℚ), (21700680264091/6865000000000000 : ℚ), (-30984642880499/50000000000000 : ℚ)]
            pairSlope := ![(-136991690885751/2620468750000000 : ℚ), (20806994396427/1716250000000000 : ℚ), (216394718053/146484375000 : ℚ)]
            pairLower := ![(-293/1248 : ℚ), (-15/146 : ℚ), (141/256 : ℚ)]
            pairUpper := ![(61/656 : ℚ), (11/76 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3065497051/625000000000 : ℚ),(49047952817/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169576283623/5000000000000 : ℚ),(339152567247/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(185907044347/10000000000000 : ℚ),(46476761087/2500000000000 : ℚ)⟩, ⟨(19154931753/10000000000000 : ℚ),(9577465877/5000000000000 : ℚ)⟩, ⟨(484878205673/2500000000000 : ℚ),(1939512822693/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14560339049/10000000000000 : ℚ),(291206781/200000000000 : ℚ)⟩, ⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-51227251738093/200000000000000 : ℚ), (-17/10 : ℚ), (-743775089647/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (164003132938059/200000000000000 : ℚ), (27/10 : ℚ), (11417091123519/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(161153684123629/33230000000000000 : ℚ), (708584029607/225200000000000 : ℚ), (-2504391800891363/4010000000000000 : ℚ)]
            pairSlope := ![(-21030714140391/259609375000000 : ℚ), (-693045982707/70375000000000 : ℚ), (46657988812369/31328125000000 : ℚ)]
            pairLower := ![(-33/128 : ℚ), (-41/304 : ℚ), (787/1408 : ℚ)]
            pairUpper := ![(73/1328 : ℚ), (4/39 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(188335484331/1250000000000 : ℚ),(1506683874649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21875737929/10000000000000 : ℚ),(2187573793/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(379636881801/1250000000000 : ℚ),(3037095054409/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105713806699/5000000000000 : ℚ),(211427613399/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(257347953883/10000000000000 : ℚ),(64336988471/2500000000000 : ℚ)⟩, ⟨(44746362579/10000000000000 : ℚ),(2237318129/500000000000 : ℚ)⟩, ⟨(2079239942309/10000000000000 : ℚ),(207923994231/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1982927903/5000000000000 : ℚ),(3965855807/10000000000000 : ℚ)⟩, ⟨(5341061101/2500000000000 : ℚ),(4272848881/2000000000000 : ℚ)⟩, ⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-20367060980207/80000000000000 : ℚ), (-7/4 : ℚ), (-273420326659/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (64514784837151/80000000000000 : ℚ), (11/4 : ℚ), (4152641487621/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(149838399944263/33230000000000000 : ℚ), (19927523679119/7037500000000000 : ℚ), (-506624255711023/802000000000000 : ℚ)]
            pairSlope := ![(-19675437495981/259609375000000 : ℚ), (-15869379258681/1759375000000000 : ℚ), (46725477400371/31328125000000 : ℚ)]
            pairLower := ![(-33/128 : ℚ), (-41/304 : ℚ), (787/1408 : ℚ)]
            pairUpper := ![(73/1328 : ℚ), (4/39 : ℚ), (27/32 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1454790070013/10000000000000 : ℚ),(727395035007/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19530023331/10000000000000 : ℚ),(4882505833/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(293249021987/1000000000000 : ℚ),(2932490219871/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37751286251/2000000000000 : ℚ),(23594553907/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(240483851131/10000000000000 : ℚ),(60120962783/2500000000000 : ℚ)⟩, ⟨(5060148521/1250000000000 : ℚ),(40481188169/10000000000000 : ℚ)⟩, ⟨(2019636510991/10000000000000 : ℚ),(126227281937/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(857596831/2500000000000 : ℚ),(137215493/400000000000 : ℚ)⟩, ⟨(19065021827/10000000000000 : ℚ),(4766255457/2500000000000 : ℚ)⟩, ⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 0 (11/16 : ℚ)
        (.split 3 (5/8 : ℚ)
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-520583905077/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (1823995616049/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(321622788327571/79845000000000000 : ℚ), (1685705565859/486000000000000 : ℚ), (-23019784662139/60000000000000 : ℚ)]
              pairSlope := ![(-14689265780321/311894531250000 : ℚ), (-11329352570669/303750000000000 : ℚ), (6086525401583/5531250000000 : ℚ)]
              pairLower := ![(-541/2656 : ℚ), (-25/136 : ℚ), (59/128 : ℚ)]
              pairUpper := ![(49/704 : ℚ), (1/14 : ℚ), (1003/1408 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3827822831/2500000000000 : ℚ),(612451653/400000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(168888482967/10000000000000 : ℚ),(21111060371/1250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(27242491281/2000000000000 : ℚ),(68106228203/5000000000000 : ℚ)⟩, ⟨(103248314539/10000000000000 : ℚ),(5162415727/500000000000 : ℚ)⟩, ⟨(247094744859/2000000000000 : ℚ),(154434215537/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(7500379469/10000000000000 : ℚ),(750037947/1000000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(100051904489/250000000000 : ℚ),(4002076179561/10000000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-190112400139/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (3295287453029/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(589743482995339/159690000000000000 : ℚ), (3842204290093/1215000000000000 : ℚ), (-23077296694027/60000000000000 : ℚ)]
              pairSlope := ![(-21771554861617/499031250000000 : ℚ), (-10449987016931/303750000000000 : ℚ), (30208566465847/27656250000000 : ℚ)]
              pairLower := ![(-541/2656 : ℚ), (-25/136 : ℚ), (59/128 : ℚ)]
              pairUpper := ![(49/704 : ℚ), (1/14 : ℚ), (1003/1408 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13579457151/10000000000000 : ℚ),(106089509/78125000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(149785793319/10000000000000 : ℚ),(3744644833/250000000000 : ℚ)⟩]
              lowerPowers := ![⟨(786222199/62500000000 : ℚ),(125795551841/10000000000000 : ℚ)⟩, ⟨(47432173963/5000000000000 : ℚ),(94864347927/10000000000000 : ℚ)⟩, ⟨(1188544961969/10000000000000 : ℚ),(118854496197/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1312938559/2000000000000 : ℚ),(1641173199/2500000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(1967389138523/5000000000000 : ℚ),(3934778277047/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-357388656943/40000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (19826042683401/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(530663548828433/108590000000000000 : ℚ), (1685705565859/486000000000000 : ℚ), (-382081697826449/598500000000000 : ℚ)]
              pairSlope := ![(-3378536891499/848359375000000 : ℚ), (-11329352570669/303750000000000 : ℚ), (17372840065933/11689453125000 : ℚ)]
              pairLower := ![(-1543/10624 : ℚ), (-25/136 : ℚ), (305/512 : ℚ)]
              pairUpper := ![(47/352 : ℚ), (1/14 : ℚ), (569/704 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(52557155431/10000000000000 : ℚ),(6569644429/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(367148938581/10000000000000 : ℚ),(183574469291/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(54652525167/10000000000000 : ℚ),(3415782823/625000000000 : ℚ)⟩, ⟨(103248314539/10000000000000 : ℚ),(5162415727/500000000000 : ℚ)⟩, ⟨(2469338749949/10000000000000 : ℚ),(49386774999/200000000000 : ℚ)⟩]
              upperPowers := ![⟨(21775544799/5000000000000 : ℚ),(43551089599/10000000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(1125607388751/2000000000000 : ℚ),(1407009235939/2500000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-667650788361/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (7329163946643/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(120230929322881/27147500000000000 : ℚ), (3842204290093/1215000000000000 : ℚ), (-3864549388350961/5985000000000000 : ℚ)]
              pairSlope := ![(-48724039958/13255615234375 : ℚ), (-10449987016931/303750000000000 : ℚ), (34784665951057/23378906250000 : ℚ)]
              pairLower := ![(-1543/10624 : ℚ), (-25/136 : ℚ), (305/512 : ℚ)]
              pairUpper := ![(47/352 : ℚ), (1/14 : ℚ), (569/704 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5961167753/1250000000000 : ℚ),(1907573681/400000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83285953939/2500000000000 : ℚ),(333143815757/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(49626554763/10000000000000 : ℚ),(12406638691/2500000000000 : ℚ)⟩, ⟨(47432173963/5000000000000 : ℚ),(94864347927/10000000000000 : ℚ)⟩, ⟨(1203101227389/5000000000000 : ℚ),(2406202454779/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(39380097291/10000000000000 : ℚ),(9845024323/2500000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(1113688962793/2000000000000 : ℚ),(2784222406983/5000000000000 : ℚ)⟩] }
          )
        )
        (.split 3 (5/8 : ℚ)
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-1241860012147/8000000000000 : ℚ), (-17/10 : ℚ), (-152153986221/200000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (119650632895863/200000000000000 : ℚ), (27/10 : ℚ), (4203789738507/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(2113830146351/820000000000000 : ℚ), (144802406513/62500000000000 : ℚ), (-43171291778329/106250000000000 : ℚ)]
              pairSlope := ![(-7422456968157/102500000000000 : ℚ), (-101516322369/1953125000000 : ℚ), (30167450610979/26562500000000 : ℚ)]
              pairLower := ![(-13/56 : ℚ), (-19/96 : ℚ), (21/44 : ℚ)]
              pairUpper := ![(3/88 : ℚ), (3/73 : ℚ), (23/32 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(913132361871/10000000000000 : ℚ),(57070772617/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(111877931/250000000000 : ℚ),(4475117241/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(1107876230517/5000000000000 : ℚ),(443150492207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1946198953/250000000000 : ℚ),(77847958121/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(96941421263/5000000000000 : ℚ),(193882842527/10000000000000 : ℚ)⟩, ⟨(1008306067/80000000000 : ℚ),(15754782297/1250000000000 : ℚ)⟩, ⟨(1357281311391/10000000000000 : ℚ),(42415040981/312500000000 : ℚ)⟩]
              upperPowers := ![⟨(272938111/2500000000000 : ℚ),(218350489/2000000000000 : ℚ)⟩, ⟨(1808238307/10000000000000 : ℚ),(452059577/2500000000000 : ℚ)⟩, ⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-12229604012609/80000000000000 : ℚ), (-7/4 : ℚ), (-54313815539/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (9326625565191/16000000000000 : ℚ), (11/4 : ℚ), (1484730965729/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(3916684184161/1640000000000000 : ℚ), (17806474181307/8375000000000000 : ℚ), (-346558634310921/850000000000000 : ℚ)]
              pairSlope := ![(-13806713860709/205000000000000 : ℚ), (-12558632425041/261718750000000 : ℚ), (29970989655167/26562500000000 : ℚ)]
              pairLower := ![(-13/56 : ℚ), (-19/96 : ℚ), (21/44 : ℚ)]
              pairUpper := ![(3/88 : ℚ), (3/73 : ℚ), (23/32 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(218385785939/2500000000000 : ℚ),(873543143757/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3879558251/10000000000000 : ℚ),(969889563/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(529921907113/2500000000000 : ℚ),(2119687628453/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(67487771169/10000000000000 : ℚ),(6748777117/1000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(180230025677/10000000000000 : ℚ),(90115012839/5000000000000 : ℚ)⟩, ⟨(185971543/16000000000 : ℚ),(14529026797/1250000000000 : ℚ)⟩, ⟨(654000686977/5000000000000 : ℚ),(261600274791/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(46102673/500000000000 : ℚ),(922053461/10000000000000 : ℚ)⟩, ⟨(1541507297/10000000000000 : ℚ),(770753649/5000000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-19025418799297/200000000000000 : ℚ), (-78143423790383/200000000000000 : ℚ), (-17/10 : ℚ), (-151212774277/40000000000000 : ℚ)]
              slope := ![(-87903539264961/200000000000000 : ℚ), (213954187062339/200000000000000 : ℚ), (27/10 : ℚ), (11535500735433/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(11595234399041/2678000000000000 : ℚ), (144802406513/62500000000000 : ℚ), (-118871503269953/180000000000000 : ℚ)]
              pairSlope := ![(-6414616263671/209218750000000 : ℚ), (-101516322369/1953125000000 : ℚ), (17048058599429/11250000000000 : ℚ)]
              pairLower := ![(-81/448 : ℚ), (-19/96 : ℚ), (107/176 : ℚ)]
              pairUpper := ![(1/11 : ℚ), (3/73 : ℚ), (13/16 : ℚ)]
              anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2298335993833/10000000000000 : ℚ),(1149167996917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11118586343/5000000000000 : ℚ),(22237172687/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(990528643807/2500000000000 : ℚ),(3962114575229/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(213620383989/10000000000000 : ℚ),(21362038399/1000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(98732222481/10000000000000 : ℚ),(49366111241/5000000000000 : ℚ)⟩, ⟨(1008306067/80000000000 : ℚ),(15754782297/1250000000000 : ℚ)⟩, ⟨(2608867344289/10000000000000 : ℚ),(260886734429/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(7712758879/5000000000000 : ℚ),(15425517759/10000000000000 : ℚ)⟩, ⟨(1808238307/10000000000000 : ℚ),(452059577/2500000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩] }
            { offset := ![(-1485338626651/16000000000000 : ℚ), (-31312365563623/80000000000000 : ℚ), (-7/4 : ℚ), (-278022182491/80000000000000 : ℚ)]
              slope := ![(-33950597180489/80000000000000 : ℚ), (84825032637917/80000000000000 : ℚ), (11/4 : ℚ), (4196983057817/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(824967172789/209218750000000 : ℚ), (17806474181307/8375000000000000 : ℚ), (-30075351378301/45000000000000 : ℚ)]
              pairSlope := ![(-1185141203631/41843750000000 : ℚ), (-12558632425041/261718750000000 : ℚ), (8538207749951/5625000000000 : ℚ)]
              pairLower := ![(-81/448 : ℚ), (-19/96 : ℚ), (107/176 : ℚ)]
              pairUpper := ![(1/11 : ℚ), (3/73 : ℚ), (13/16 : ℚ)]
              anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2236597540257/10000000000000 : ℚ),(1118298770129/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19858727319/10000000000000 : ℚ),(496468183/250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(3855683301723/10000000000000 : ℚ),(963920825431/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(190771957173/10000000000000 : ℚ),(95385978587/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(45319933899/5000000000000 : ℚ),(90639867799/10000000000000 : ℚ)⟩, ⟨(185971543/16000000000 : ℚ),(14529026797/1250000000000 : ℚ)⟩, ⟨(636188128591/2500000000000 : ℚ),(508950502873/2000000000000 : ℚ)⟩]
              upperPowers := ![⟨(13682646783/10000000000000 : ℚ),(53447839/39062500000 : ℚ)⟩, ⟨(1541507297/10000000000000 : ℚ),(770753649/5000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 1 (3/4 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.cell
      { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-24034898551/8000000000000 : ℚ)]
        slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (9981927463131/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(5423250087713/487500000000000 : ℚ), (47612617719/26000000000000 : ℚ), (-585260814329/507812500000 : ℚ)]
        pairSlope := ![(-835141160149/7617187500000 : ℚ), (-448551465777/4062500000000 : ℚ), (1093073314329/507812500000 : ℚ)]
        pairLower := ![(-41/128 : ℚ), (-43/152 : ℚ), (191/256 : ℚ)]
        pairUpper := ![(29/328 : ℚ), (5/304 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17672719521/10000000000000 : ℚ),(8836359761/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5776578393/312500000000 : ℚ),(184850508577/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(18497348817/400000000000 : ℚ),(231216860213/5000000000000 : ℚ)⟩, ⟨(165332086633/5000000000000 : ℚ),(330664173267/10000000000000 : ℚ)⟩, ⟨(2267316714177/5000000000000 : ℚ),(906926685671/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(14309195467/10000000000000 : ℚ),(3577298867/2500000000000 : ℚ)⟩, ⟨(19070863/1250000000000 : ℚ),(30513381/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-220016654883/80000000000000 : ℚ)]
        slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (723265022733/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(261075543999/25000000000000 : ℚ), (1562851533043/910000000000000 : ℚ), (-748057688939/634765625000 : ℚ)]
        pairSlope := ![(-40538488707/390625000000 : ℚ), (-2947936632989/28437500000000 : ℚ), (1382823313939/634765625000 : ℚ)]
        pairLower := ![(-41/128 : ℚ), (-43/152 : ℚ), (191/256 : ℚ)]
        pairUpper := ![(29/328 : ℚ), (5/304 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15715475347/10000000000000 : ℚ),(3928868837/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164378414257/10000000000000 : ℚ),(82189207129/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(109211456249/2500000000000 : ℚ),(436845824997/10000000000000 : ℚ)⟩, ⟨(77608340081/2500000000000 : ℚ),(12417334413/400000000000 : ℚ)⟩, ⟨(4468706744243/10000000000000 : ℚ),(1117176686061/2500000000000 : ℚ)⟩]
        upperPowers := ![⟨(12674809013/10000000000000 : ℚ),(6337404507/5000000000000 : ℚ)⟩, ⟨(62120531/5000000000000 : ℚ),(124241063/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
    (.split 0 (11/16 : ℚ)
      (.cell
        { offset := ![(-19025418799297/200000000000000 : ℚ), (-206945477516501/200000000000000 : ℚ), (-17/10 : ℚ), (-6514119228367/200000000000000 : ℚ)]
          slope := ![(-87903539264961/200000000000000 : ℚ), (395030969509473/200000000000000 : ℚ), (27/10 : ℚ), (44763835577697/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(957475178778443/116230000000000000 : ℚ), (48097937519649/13730000000000000 : ℚ), (-680578401221/561523437500 : ℚ)]
          pairSlope := ![(52983610351997/1816093750000000 : ℚ), (22665304128381/1716250000000000 : ℚ), (1242101838721/561523437500 : ℚ)]
          pairLower := ![(-111/832 : ℚ), (-15/146 : ℚ), (397/512 : ℚ)]
          pairUpper := ![(17/82 : ℚ), (11/76 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(191591742009/10000000000000 : ℚ),(19159174201/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(7315388324249/10000000000000 : ℚ),(29261553297/40000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(165791983621/2000000000000 : ℚ),(414479959053/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(43454930707/10000000000000 : ℚ),(10863732677/2500000000000 : ℚ)⟩, ⟨(2682895159/1250000000000 : ℚ),(21463161273/10000000000000 : ℚ)⟩, ⟨(1006318529023/2000000000000 : ℚ),(1257898161279/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(35715332279/2500000000000 : ℚ),(142861329117/10000000000000 : ℚ)⟩, ⟨(27072823699/5000000000000 : ℚ),(54145647399/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-1485338626651/16000000000000 : ℚ), (-84432965006569/80000000000000 : ℚ), (-7/4 : ℚ), (-498570961663/16000000000000 : ℚ)]
          slope := ![(-33950597180489/80000000000000 : ℚ), (159465613318869/80000000000000 : ℚ), (11/4 : ℚ), (16949167653957/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(439420217079693/58115000000000000 : ℚ), (21700680264091/6865000000000000 : ℚ), (-1392953618337/1123046875000 : ℚ)]
          pairSlope := ![(49441561547911/1816093750000000 : ℚ), (20806994396427/1716250000000000 : ℚ), (2516000493337/1123046875000 : ℚ)]
          pairLower := ![(-111/832 : ℚ), (-15/146 : ℚ), (397/512 : ℚ)]
          pairUpper := ![(17/82 : ℚ), (11/76 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35612211547/2000000000000 : ℚ),(22257632217/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(7248436969039/10000000000000 : ℚ),(90605462113/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(770416711543/10000000000000 : ℚ),(96302088943/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19645769701/5000000000000 : ℚ),(39291539403/10000000000000 : ℚ)⟩, ⟨(19154931753/10000000000000 : ℚ),(9577465877/5000000000000 : ℚ)⟩, ⟨(198719960533/400000000000 : ℚ),(2483999506663/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(132052442869/10000000000000 : ℚ),(13205244287/1000000000000 : ℚ)⟩, ⟨(9831561519/2000000000000 : ℚ),(12289451899/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-2497477781267/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (24478141049361/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(264849633317071/58170000000000000 : ℚ), (708584029607/225200000000000 : ℚ), (-2186578469586507/2005000000000000 : ℚ)]
            pairSlope := ![(-239451372319/11361328125000 : ℚ), (-693045982707/70375000000000 : ℚ), (16085673409619/7832031250000 : ℚ)]
            pairLower := ![(-43/256 : ℚ), (-41/304 : ℚ), (2195/2816 : ℚ)]
            pairUpper := ![(281/2656 : ℚ), (4/39 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73455228859/10000000000000 : ℚ),(3672761443/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(453298908321/10000000000000 : ℚ),(226649454161/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(40465687941/5000000000000 : ℚ),(80931375883/10000000000000 : ℚ)⟩, ⟨(44746362579/10000000000000 : ℚ),(2237318129/500000000000 : ℚ)⟩, ⟨(1020692810579/2000000000000 : ℚ),(159483251653/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(11616125011/5000000000000 : ℚ),(23232250023/10000000000000 : ℚ)⟩, ⟨(5341061101/2500000000000 : ℚ),(4272848881/2000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-938928786009/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (364207804103/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(240515600740211/58170000000000000 : ℚ), (19927523679119/7037500000000000 : ℚ), (-2232820447714593/2005000000000000 : ℚ)]
            pairSlope := ![(-4420645511983/227226562500000 : ℚ), (-15869379258681/1759375000000000 : ℚ), (4063482348651/1958007812500 : ℚ)]
            pairLower := ![(-43/256 : ℚ), (-41/304 : ℚ), (2195/2816 : ℚ)]
            pairUpper := ![(281/2656 : ℚ), (4/39 : ℚ), (59/64 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2095823183/312500000000 : ℚ),(67066341857/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(206936252331/5000000000000 : ℚ),(413872504663/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(74024988439/10000000000000 : ℚ),(1850624711/250000000000 : ℚ)⟩, ⟨(5060148521/1250000000000 : ℚ),(40481188169/10000000000000 : ℚ)⟩, ⟨(5040285693173/10000000000000 : ℚ),(2520142846587/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(10382099569/5000000000000 : ℚ),(20764199139/10000000000000 : ℚ)⟩, ⟨(19065021827/10000000000000 : ℚ),(4766255457/2500000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-4473871805947/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (35333711642331/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(145720583230759/29712500000000000 : ℚ), (708584029607/225200000000000 : ℚ), (-8814760901743/6064453125000 : ℚ)]
            pairSlope := ![(1331324817071/116064453125000 : ℚ), (-693045982707/70375000000000 : ℚ), (14879214026743/6064453125000 : ℚ)]
            pairLower := ![(-63/512 : ℚ), (-41/304 : ℚ), (5011/5632 : ℚ)]
            pairUpper := ![(13/83 : ℚ), (4/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(131584464879/10000000000000 : ℚ),(1644805811/125000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20447749793/312500000000 : ℚ),(654327993377/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(34929356833/10000000000000 : ℚ),(17464678417/5000000000000 : ℚ)⟩, ⟨(44746362579/10000000000000 : ℚ),(2237318129/500000000000 : ℚ)⟩, ⟨(7294688358773/10000000000000 : ℚ),(3647344179387/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(67009472907/10000000000000 : ℚ),(16752368227/2500000000000 : ℚ)⟩, ⟨(5341061101/2500000000000 : ℚ),(4272848881/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-1700212129767/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (13285828356053/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(132184886998859/29712500000000000 : ℚ), (19927523679119/7037500000000000 : ℚ), (-9048441531409/6064453125000 : ℚ)]
            pairSlope := ![(1229310005111/116064453125000 : ℚ), (-15869379258681/1759375000000000 : ℚ), (15112894656409/6064453125000 : ℚ)]
            pairLower := ![(-63/512 : ℚ), (-41/304 : ℚ), (5011/5632 : ℚ)]
            pairUpper := ![(13/83 : ℚ), (4/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(121443723553/10000000000000 : ℚ),(60721861777/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(603901288911/10000000000000 : ℚ),(37743830557/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(31455320769/10000000000000 : ℚ),(3145532077/1000000000000 : ℚ)⟩, ⟨(5060148521/1250000000000 : ℚ),(40481188169/10000000000000 : ℚ)⟩, ⟨(7252200971561/10000000000000 : ℚ),(3626100485781/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(61077248603/10000000000000 : ℚ),(15269312151/2500000000000 : ℚ)⟩, ⟨(19065021827/10000000000000 : ℚ),(4766255457/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 2 (-7/16 : ℚ)
    (.split 0 (11/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-136345483533559/200000000000000 : ℚ), (-17/10 : ℚ), (-415598466227/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (303761476932633/200000000000000 : ℚ), (27/10 : ℚ), (7914171158937/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(645823476976991/119045000000000000 : ℚ), (-2488361178031/198000000000000 : ℚ), (-1630171625140531/1825000000000000 : ℚ)]
            pairSlope := ![(-13389957370053/232509765625000 : ℚ), (-4839262496957/24750000000000 : ℚ), (3250446493393/1782226562500 : ℚ)]
            pairLower := ![(-607/2656 : ℚ), (-23/68 : ℚ), (89/128 : ℚ)]
            pairUpper := ![(217/2816 : ℚ), (-19/280 : ℚ), (5011/5632 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12223484299/10000000000000 : ℚ),(122234843/100000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(5625212535789/10000000000000 : ℚ),(562521253579/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(29311745033/2000000000000 : ℚ),(73279362583/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(185863313373/10000000000000 : ℚ),(92931656687/5000000000000 : ℚ)⟩, ⟨(16739447307/312500000000 : ℚ),(21426492553/400000000000 : ℚ)⟩, ⟨(3748746729617/10000000000000 : ℚ),(1874373364809/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(9872636001/10000000000000 : ℚ),(4936318001/5000000000000 : ℚ)⟩, ⟨(1400677117/2000000000000 : ℚ),(3501692793/5000000000000 : ℚ)⟩, ⟨(7294688358773/10000000000000 : ℚ),(3647344179387/5000000000000 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-55200246900201/80000000000000 : ℚ), (-7/4 : ℚ), (-151140975801/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (24335639181359/16000000000000 : ℚ), (11/4 : ℚ), (2847695352667/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3573343969661453/714270000000000000 : ℚ), (-1166928029123/97500000000000 : ℚ), (-9952884190958543/10950000000000000 : ℚ)]
            pairSlope := ![(-149690931131797/2790117187500000 : ℚ), (-903822884629/4875000000000 : ℚ), (39280480303933/21386718750000 : ℚ)]
            pairLower := ![(-607/2656 : ℚ), (-23/68 : ℚ), (89/128 : ℚ)]
            pairUpper := ![(217/2816 : ℚ), (-19/280 : ℚ), (5011/5632 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(674736499/625000000000 : ℚ),(2159156797/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(345676692917/625000000000 : ℚ),(5530827086673/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16180087231/1250000000000 : ℚ),(129440697849/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(17264011079/1000000000000 : ℚ),(172640110791/10000000000000 : ℚ)⟩, ⟨(507401841551/10000000000000 : ℚ),(31712615097/625000000000 : ℚ)⟩, ⟨(1840624108329/5000000000000 : ℚ),(3681248216659/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8685093121/10000000000000 : ℚ),(4342546561/5000000000000 : ℚ)⟩, ⟨(1224384469/2000000000000 : ℚ),(3060961173/5000000000000 : ℚ)⟩, ⟨(7252200971561/10000000000000 : ℚ),(3626100485781/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-61629133736619/200000000000000 : ℚ), (-259130598528809/200000000000000 : ℚ), (-17/10 : ℚ), (-1789248223051/200000000000000 : ℚ)]
            slope := ![(-184247652416607/200000000000000 : ℚ), (455116426637229/200000000000000 : ℚ), (27/10 : ℚ), (3968428093101/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(17465779346501/2613000000000000 : ℚ), (-2488361178031/198000000000000 : ℚ), (-1038182505779/761718750000 : ℚ)]
            pairSlope := ![(-44759095513/10207031250000 : ℚ), (-4839262496957/24750000000000 : ℚ), (1799901255779/761718750000 : ℚ)]
            pairLower := ![(-863/5312 : ℚ), (-23/68 : ℚ), (217/256 : ℚ)]
            pairUpper := ![(53/352 : ℚ), (-19/280 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10524989547/2000000000000 : ℚ),(6578118467/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(8428081974763/10000000000000 : ℚ),(2107020493691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(367447045657/10000000000000 : ℚ),(183723522829/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(73966040209/10000000000000 : ℚ),(7396604021/1000000000000 : ℚ)⟩, ⟨(16739447307/312500000000 : ℚ),(21426492553/400000000000 : ℚ)⟩, ⟨(6400197488441/10000000000000 : ℚ),(3200098744221/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(60239263929/10000000000000 : ℚ),(6023926393/1000000000000 : ℚ)⟩, ⟨(1400677117/2000000000000 : ℚ),(3501692793/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-4917338720201/16000000000000 : ℚ), (-106165489937133/80000000000000 : ℚ), (-7/4 : ℚ), (-668527934631/80000000000000 : ℚ)]
            slope := ![(-72727026450001/80000000000000 : ℚ), (184487515990679/80000000000000 : ℚ), (11/4 : ℚ), (1467057994303/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1114428506079137/182910000000000000 : ℚ), (-1166928029123/97500000000000 : ℚ), (-2183629053/1562500000 : ℚ)]
            pairSlope := ![(-2908632844513/714492187500000 : ℚ), (-903822884629/4875000000000 : ℚ), (3746129053/1562500000 : ℚ)]
            pairLower := ![(-863/5312 : ℚ), (-23/68 : ℚ), (217/256 : ℚ)]
            pairUpper := ![(53/352 : ℚ), (-19/280 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47751995329/10000000000000 : ℚ),(4775199533/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(4192898090697/5000000000000 : ℚ),(1677159236279/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41677783929/1250000000000 : ℚ),(333422271433/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(33770695899/5000000000000 : ℚ),(67541391799/10000000000000 : ℚ)⟩, ⟨(507401841551/10000000000000 : ℚ),(31712615097/625000000000 : ℚ)⟩, ⟨(1586881043331/2500000000000 : ℚ),(253900966933/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(27399101497/5000000000000 : ℚ),(10959640599/2000000000000 : ℚ)⟩, ⟨(1224384469/2000000000000 : ℚ),(3060961173/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-61629133736619/200000000000000 : ℚ), (-191580341659739/200000000000000 : ℚ), (-17/10 : ℚ), (-161434021361/200000000000000 : ℚ)]
          slope := ![(-184247652416607/200000000000000 : ℚ), (376301029142313/200000000000000 : ℚ), (27/10 : ℚ), (4363448485293/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(20824706453/2500000000000 : ℚ), (-191719270414287/8810000000000000 : ℚ), (-17384304415481/16250000000000 : ℚ)]
          pairSlope := ![(-3223921393/39062500000 : ℚ), (-25626445051989/110125000000000 : ℚ), (33634304415481/16250000000000 : ℚ)]
          pairLower := ![(-31/112 : ℚ), (-17/48 : ℚ), (31/44 : ℚ)]
          pairUpper := ![(15/176 : ℚ), (-15/146 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(1812621580487/10000000000000 : ℚ),(226577697561/1250000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(94961189/200000000000 : ℚ),(4748059451/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(341199356327/1000000000000 : ℚ),(3411993563271/10000000000000 : ℚ)⟩, ⟨(6968537576709/10000000000000 : ℚ),(696853757671/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80804601579/10000000000000 : ℚ),(4040230079/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(62347336903/2000000000000 : ℚ),(77934171129/2500000000000 : ℚ)⟩, ⟨(606541815427/10000000000000 : ℚ),(151635453857/2500000000000 : ℚ)⟩, ⟨(3884671924457/10000000000000 : ℚ),(1942335962229/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(12958722691/10000000000000 : ℚ),(3239680673/2500000000000 : ℚ)⟩, ⟨(2682895159/1250000000000 : ℚ),(21463161273/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-4917338720201/16000000000000 : ℚ), (-78052457428033/80000000000000 : ℚ), (-7/4 : ℚ), (-11537937507/16000000000000 : ℚ)]
          slope := ![(-72727026450001/80000000000000 : ℚ), (151687867575761/80000000000000 : ℚ), (11/4 : ℚ), (1542811178183/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(17301601605511/2230000000000000 : ℚ), (-91770171602663/4405000000000000 : ℚ), (-17755163967049/16250000000000 : ℚ)]
          pairSlope := ![(-10814152574533/139375000000000 : ℚ), (-24383926966473/110125000000000 : ℚ), (34005163967049/16250000000000 : ℚ)]
          pairLower := ![(-31/112 : ℚ), (-17/48 : ℚ), (31/44 : ℚ)]
          pairUpper := ![(15/176 : ℚ), (-15/146 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175619240007/1000000000000 : ℚ),(1756192400071/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(824138393/2000000000000 : ℚ),(2060345983/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(661154785909/2000000000000 : ℚ),(1652886964773/5000000000000 : ℚ)⟩, ⟨(55159224573/80000000000 : ℚ),(3447451535813/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35063890413/5000000000000 : ℚ),(70127780827/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(292344613099/10000000000000 : ℚ),(2923446131/100000000000 : ℚ)⟩, ⟨(2249474973/39062500000 : ℚ),(575865593089/10000000000000 : ℚ)⟩, ⟨(3817242915081/10000000000000 : ℚ),(1908621457541/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(11457533241/10000000000000 : ℚ),(5728766621/5000000000000 : ℚ)⟩, ⟨(19154931753/10000000000000 : ℚ),(9577465877/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (11/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-4153483371549/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (33718670713539/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(6336127929689/1328640000000000 : ℚ), (1685705565859/486000000000000 : ℚ), (-31767780120817/32600000000000 : ℚ)]
            pairSlope := ![(101907001903531/2595000000000000 : ℚ), (-11329352570669/303750000000000 : ℚ), (12227165779543/6367187500000 : ℚ)]
            pairLower := ![(-461/5312 : ℚ), (-25/136 : ℚ), (187/256 : ℚ)]
            pairUpper := ![(139/704 : ℚ), (1/14 : ℚ), (1273/1408 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7635079727/625000000000 : ℚ),(122161275633/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(156104957007/2500000000000 : ℚ),(624419828029/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2721608891/2000000000000 : ℚ),(1701005557/1250000000000 : ℚ)⟩, ⟨(103248314539/10000000000000 : ℚ),(5162415727/500000000000 : ℚ)⟩, ⟨(535345854857/1250000000000 : ℚ),(4282766838857/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(62612895121/5000000000000 : ℚ),(125225790243/10000000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(1523489683019/2000000000000 : ℚ),(952181051887/1250000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-1576283895253/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (12661122474121/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(241492886483953/55360000000000000 : ℚ), (3842204290093/1215000000000000 : ℚ), (-202345412610703/203750000000000 : ℚ)]
            pairSlope := ![(31476160422927/865000000000000 : ℚ), (-10449987016931/303750000000000 : ℚ), (2466286085307/1273437500000 : ℚ)]
            pairLower := ![(-461/5312 : ℚ), (-25/136 : ℚ), (187/256 : ℚ)]
            pairUpper := ![(139/704 : ℚ), (1/14 : ℚ), (1273/1408 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56295853401/5000000000000 : ℚ),(112591706803/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(115101113401/2000000000000 : ℚ),(287752783503/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(6021266739/5000000000000 : ℚ),(12042533479/10000000000000 : ℚ)⟩, ⟨(47432173963/5000000000000 : ℚ),(94864347927/10000000000000 : ℚ)⟩, ⟨(2108018984283/5000000000000 : ℚ),(4216037968567/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(23093825703/2000000000000 : ℚ),(28867282129/2500000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(7579155357621/10000000000000 : ℚ),(3789577678811/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-7890643224899/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (50506605334989/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(904373981595743/338550000000000000 : ℚ), (1685705565859/486000000000000 : ℚ), (-629149032961/449218750000 : ℚ)]
            pairSlope := ![(243194634131779/2644921875000000 : ℚ), (-11329352570669/303750000000000 : ℚ), (1078367782961/449218750000 : ℚ)]
            pairLower := ![(-301/10624 : ℚ), (-25/136 : ℚ), (443/512 : ℚ)]
            pairUpper := ![(23/88 : ℚ), (1/14 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(232077741907/10000000000000 : ℚ),(58019435477/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(935307506203/10000000000000 : ℚ),(233826876551/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(132489593/2000000000000 : ℚ),(331223983/5000000000000 : ℚ)⟩, ⟨(103248314539/10000000000000 : ℚ),(5162415727/500000000000 : ℚ)⟩, ⟨(1691224162779/2500000000000 : ℚ),(6764896651117/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(16689447503/625000000000 : ℚ),(267031160049/10000000000000 : ℚ)⟩, ⟨(502729443/625000000000 : ℚ),(8043671089/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-606073750833/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (19191594290253/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(281232940750639/112850000000000000 : ℚ), (3842204290093/1215000000000000 : ℚ), (-322705486333/224609375000 : ℚ)]
            pairSlope := ![(75824323364207/881640625000000 : ℚ), (-10449987016931/303750000000000 : ℚ), (547314861333/224609375000 : ℚ)]
            pairLower := ![(-301/10624 : ℚ), (-25/136 : ℚ), (443/512 : ℚ)]
            pairUpper := ![(23/88 : ℚ), (1/14 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21645491101/1000000000000 : ℚ),(216454911011/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(872345195011/10000000000000 : ℚ),(218086298753/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(110865313/2000000000000 : ℚ),(277163283/5000000000000 : ℚ)⟩, ⟨(47432173963/5000000000000 : ℚ),(94864347927/10000000000000 : ℚ)⟩, ⟨(6716110832001/10000000000000 : ℚ),(3358055416001/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(124851626641/5000000000000 : ℚ),(249703253283/10000000000000 : ℚ)⟩, ⟨(7049330977/10000000000000 : ℚ),(3524665489/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-155269699366269/200000000000000 : ℚ), (-17/10 : ℚ), (-82130978439/8000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (329664924595107/200000000000000 : ℚ), (27/10 : ℚ), (21638418652809/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(32838007640791/6830000000000000 : ℚ), (144802406513/62500000000000 : ℚ), (-292661548703367/295000000000000 : ℚ)]
            pairSlope := ![(330152882829/53359375000000 : ℚ), (-101516322369/1953125000000 : ℚ), (35779930002817/18437500000000 : ℚ)]
            pairLower := ![(-29/224 : ℚ), (-19/96 : ℚ), (65/88 : ℚ)]
            pairUpper := ![(13/88 : ℚ), (3/73 : ℚ), (29/32 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(142711120741/312500000000 : ℚ),(4566755863713/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(60390425321/10000000000000 : ℚ),(30195212661/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(305245300551/500000000000 : ℚ),(6104906011021/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(400711456533/10000000000000 : ℚ),(200355728267/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2504291977/625000000000 : ℚ),(40068671633/10000000000000 : ℚ)⟩, ⟨(1008306067/80000000000 : ℚ),(15754782297/1250000000000 : ℚ)⟩, ⟨(4413293881753/10000000000000 : ℚ),(2206646940877/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2860973537/500000000000 : ℚ),(57219470741/10000000000000 : ℚ)⟩, ⟨(1808238307/10000000000000 : ℚ),(452059577/2500000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-63013306854327/80000000000000 : ℚ), (-7/4 : ℚ), (-769135647781/80000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (132372601344071/80000000000000 : ℚ), (11/4 : ℚ), (8019757873149/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(5951267007511/1366000000000000 : ℚ), (17806474181307/8375000000000000 : ℚ), (-119340275557609/118000000000000 : ℚ)]
            pairSlope := ![(609312336633/106718750000000 : ℚ), (-12558632425041/261718750000000 : ℚ), (18047853847419/9218750000000 : ℚ)]
            pairLower := ![(-29/224 : ℚ), (-19/96 : ℚ), (65/88 : ℚ)]
            pairUpper := ![(13/88 : ℚ), (3/73 : ℚ), (29/32 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(4500950489593/10000000000000 : ℚ),(2250475244797/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27469130277/5000000000000 : ℚ),(10987652111/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(601693642473/1000000000000 : ℚ),(6016936424731/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(364534448779/10000000000000 : ℚ),(18226722439/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3617532519/1000000000000 : ℚ),(36175325191/10000000000000 : ℚ)⟩, ⟨(185971543/16000000000 : ℚ),(14529026797/1250000000000 : ℚ)⟩, ⟨(67921052701/156250000000 : ℚ),(869389474573/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(812525307/156250000000 : ℚ),(52001619649/10000000000000 : ℚ)⟩, ⟨(1541507297/10000000000000 : ℚ),(770753649/5000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-19025418799297/200000000000000 : ℚ), (-268297544362497/200000000000000 : ℚ), (-17/10 : ℚ), (-4250470037753/200000000000000 : ℚ)]
            slope := ![(-87903539264961/200000000000000 : ℚ), (465188166720999/200000000000000 : ℚ), (27/10 : ℚ), (34212290946489/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1810463199729/398000000000000 : ℚ), (144802406513/62500000000000 : ℚ), (-20259020950551/14375000000000 : ℚ)]
            pairSlope := ![(350673092693/7773437500000 : ℚ), (-101516322369/1953125000000 : ℚ), (34634020950551/14375000000000 : ℚ)]
            pairLower := ![(-5/64 : ℚ), (-19/96 : ℚ), (153/176 : ℚ)]
            pairUpper := ![(9/44 : ℚ), (3/73 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3945552122977/5000000000000 : ℚ),(1578220849191/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62506912319/5000000000000 : ℚ),(125013824639/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1627843319721/10000000000000 : ℚ),(813921659861/5000000000000 : ℚ)⟩, ⟨(4307297840009/5000000000000 : ℚ),(8614595680019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(633560943453/10000000000000 : ℚ),(316780471727/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(1008306067/80000000000 : ℚ),(15754782297/1250000000000 : ℚ)⟩, ⟨(3425726320429/5000000000000 : ℚ),(6851452640859/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(68881493233/5000000000000 : ℚ),(137762986467/10000000000000 : ℚ)⟩, ⟨(1808238307/10000000000000 : ℚ),(452059577/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1485338626651/16000000000000 : ℚ), (-109991964923901/80000000000000 : ℚ), (-7/4 : ℚ), (-322756171799/16000000000000 : ℚ)]
            slope := ![(-33950597180489/80000000000000 : ℚ), (188691668124069/80000000000000 : ℚ), (11/4 : ℚ), (12851965762889/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(829775809421/199000000000000 : ℚ), (17806474181307/8375000000000000 : ℚ), (-519622826157/359375000000 : ℚ)]
            pairSlope := ![(1300583684807/31093750000000 : ℚ), (-12558632425041/261718750000000 : ℚ), (878997826157/359375000000 : ℚ)]
            pairLower := ![(-5/64 : ℚ), (-19/96 : ℚ), (153/176 : ℚ)]
            pairUpper := ![(9/44 : ℚ), (3/73 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3928284461567/5000000000000 : ℚ),(1571313784627/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23054012271/2000000000000 : ℚ),(28817515339/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1543208962749/10000000000000 : ℚ),(6172835851/40000000000 : ℚ)⟩, ⟨(8576894005639/10000000000000 : ℚ),(214422350141/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(584180261949/10000000000000 : ℚ),(11683605239/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(185971543/16000000000 : ℚ),(14529026797/1250000000000 : ℚ)⟩, ⟨(6803644268519/10000000000000 : ℚ),(170091106713/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(127254175261/10000000000000 : ℚ),(63627087631/5000000000000 : ℚ)⟩, ⟨(1541507297/10000000000000 : ℚ),(770753649/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 1 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-5/8,1/2] : Fin 4 → ℝ) i) ((![3/4,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/2,0,-5/8,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![3/4,1,-1/4,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,0,-5/8,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![3/4,1,-1/4,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart008
end

section
namespace HlawkaHalfFarEta12CoverPart022
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/4 : ℚ)) 2 (1/8 : ℚ)) 1 (1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (5/16 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 0 (3/8 : ℚ)
    (.split 1 (3/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-85264522682321/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (45206261529687/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-38184293128823/847500000000000 : ℚ), (-21269979292152239/39550000000000000 : ℚ), (-89871161946341/115000000000000 : ℚ)]
          pairSlope := ![(8254628516647/21187500000000 : ℚ), (3284783004609273/2471875000000000 : ℚ), (12949854911829/7636718750000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (83/146 : ℚ), (323/512 : ℚ)]
          pairUpper := ![(455/928 : ℚ), (227/304 : ℚ), (85/96 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(250778007889/1000000000000 : ℚ),(2507780078891/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1046441239113/2500000000000 : ℚ),(4185764956453/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1088248665177/5000000000000 : ℚ),(435299466071/2000000000000 : ℚ)⟩, ⟨(1441411292001/5000000000000 : ℚ),(2882822584003/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(729829207223/5000000000000 : ℚ),(1459658414447/10000000000000 : ℚ)⟩, ⟨(4544761933533/10000000000000 : ℚ),(2272380966767/5000000000000 : ℚ)⟩, ⟨(1439888177589/2000000000000 : ℚ),(3599720443973/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-34221040822693/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (89758016958093/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-148446984578633/3390000000000000 : ℚ), (-2680367875698969/4943750000000000 : ℚ), (-18250431246561/23000000000000 : ℚ)]
          pairSlope := ![(9973893286097/26484375000000 : ℚ), (819362149813201/617968750000000 : ℚ), (13015760241333/7636718750000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (83/146 : ℚ), (323/512 : ℚ)]
          pairUpper := ![(455/928 : ℚ), (227/304 : ℚ), (85/96 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1222180029381/5000000000000 : ℚ),(2444360058763/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4079909861731/10000000000000 : ℚ),(1019977465433/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(2115896404743/10000000000000 : ℚ),(264487050593/1250000000000 : ℚ)⟩, ⟨(1408589828689/5000000000000 : ℚ),(2817179657379/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(88034808437/625000000000 : ℚ),(1408556934993/10000000000000 : ℚ)⟩, ⟨(895774608887/2000000000000 : ℚ),(1119718261109/2500000000000 : ℚ)⟩, ⟨(7155766404489/10000000000000 : ℚ),(715576640449/1000000000000 : ℚ)⟩] }
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-63248205958133/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (37456133194017/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-6211243807877/181875000000000 : ℚ), (-122584383461879/256000000000000 : ℚ), (-54052864101553/95000000000000 : ℚ)]
            pairSlope := ![(859264545973/2841796875000 : ℚ), (39658804203823/32000000000000 : ℚ), (3089429594363/2226562500000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (73/136 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(419/1024 : ℚ), (29/40 : ℚ), (201/256 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(465060337927/2500000000000 : ℚ),(1860241351709/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3468160480927/10000000000000 : ℚ),(108380015029/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1863874512929/10000000000000 : ℚ),(186387451293/1000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(223927786801/2500000000000 : ℚ),(179142229441/2000000000000 : ℚ)⟩, ⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(1301132297621/2500000000000 : ℚ),(1040905838097/2000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-25244736112327/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (73959739272793/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-95878058361001/2910000000000000 : ℚ), (-616634973145913/1280000000000000 : ℚ), (-54560716543457/95000000000000 : ℚ)]
            pairSlope := ![(102965513263/355224609375 : ℚ), (39491378602189/32000000000000 : ℚ), (1543423872617/1113281250000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (73/136 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(419/1024 : ℚ), (29/40 : ℚ), (201/256 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1803195436593/10000000000000 : ℚ),(901597718297/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3361806330581/10000000000000 : ℚ),(1680903165291/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(903391233069/5000000000000 : ℚ),(1806782466139/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(214142905581/2500000000000 : ℚ),(34262864893/400000000000 : ℚ)⟩, ⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(1028393324671/2000000000000 : ℚ),(1285491655839/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-84609431069673/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (224936325412911/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-301554189337/3281250000000 : ℚ), (-122584383461879/256000000000000 : ℚ), (-287674470193387/355000000000000 : ℚ)]
            pairSlope := ![(711483371813/1435546875000 : ℚ), (39658804203823/32000000000000 : ℚ), (297229247991/173339843750 : ℚ)]
            pairLower := ![(7/32 : ℚ), (73/136 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(259/512 : ℚ), (29/40 : ℚ), (329/384 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1244256339259/5000000000000 : ℚ),(2488512678519/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2082743753823/5000000000000 : ℚ),(4165487507647/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1863874512929/10000000000000 : ℚ),(186387451293/1000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1588109590313/10000000000000 : ℚ),(794054795157/5000000000000 : ℚ)⟩, ⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(6587712214501/10000000000000 : ℚ),(3293856107251/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-6790653803869/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (89310437791751/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2699335010839/30000000000000 : ℚ), (-616634973145913/1280000000000000 : ℚ), (-292198652974277/355000000000000 : ℚ)]
            pairSlope := ![(98703444107/205078125000 : ℚ), (39491378602189/32000000000000 : ℚ), (9561005743581/5546875000000 : ℚ)]
            pairLower := ![(7/32 : ℚ), (73/136 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(259/512 : ℚ), (29/40 : ℚ), (329/384 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(121261675069/500000000000 : ℚ),(2425233501381/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(405956535417/1000000000000 : ℚ),(4059565354171/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(903391233069/5000000000000 : ℚ),(1806782466139/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(383726654423/2500000000000 : ℚ),(1534906617693/10000000000000 : ℚ)⟩, ⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(3268495238949/5000000000000 : ℚ),(6536990477899/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-13620457163369/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (196206116632389/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7653393757327/187500000000000 : ℚ), (-1475574904572569/3740000000000000 : ℚ), (-2019081714964651/2630000000000000 : ℚ)]
          pairSlope := ![(8336767530427/23437500000000 : ℚ), (514498562339957/467500000000000 : ℚ), (4310000925359/2568359375000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (75/152 : ℚ), (5/8 : ℚ)]
          pairUpper := ![(103/224 : ℚ), (71/104 : ℚ), (903/1024 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(250376050797/1250000000000 : ℚ),(2003008406377/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3633446604303/10000000000000 : ℚ),(227090412769/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1484867575093/10000000000000 : ℚ),(742433787547/5000000000000 : ℚ)⟩, ⟨(1405549196321/5000000000000 : ℚ),(2811098392643/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(306853347823/2500000000000 : ℚ),(1227413391293/10000000000000 : ℚ)⟩, ⟨(445982213253/1250000000000 : ℚ),(142714308241/400000000000 : ℚ)⟩, ⟨(7121099318001/10000000000000 : ℚ),(3560549659001/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-27219428790481/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (77590698695631/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-29674840828609/750000000000000 : ℚ), (-1479325720885083/3740000000000000 : ℚ), (-2049474377338539/2630000000000000 : ℚ)]
          pairSlope := ![(1004325142037/2929687500000 : ℚ), (102113302272527/93500000000000 : ℚ), (1082664720543/642089843750 : ℚ)]
          pairLower := ![(1/8 : ℚ), (75/152 : ℚ), (5/8 : ℚ)]
          pairUpper := ![(103/224 : ℚ), (71/104 : ℚ), (903/1024 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(486061228401/2500000000000 : ℚ),(388848982721/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(352684994071/1000000000000 : ℚ),(3526849940711/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1433337975707/10000000000000 : ℚ),(358334493927/2500000000000 : ℚ)⟩, ⟨(1372903625953/5000000000000 : ℚ),(2745807251907/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(3538233067039/5000000000000 : ℚ),(7076466134079/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-51705121992039/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (164964741982497/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5870772671293/182500000000000 : ℚ), (-422746112165191/1210000000000000 : ℚ), (-510192279834707/901000000000000 : ℚ)]
            pairSlope := ![(6535923143777/22812500000000 : ℚ), (15476495946597/15125000000000 : ℚ), (3041505006273/2199707031250 : ℚ)]
            pairLower := ![(1/8 : ℚ), (67/144 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(107/272 : ℚ), (193/292 : ℚ), (3205/4096 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1520738882117/10000000000000 : ℚ),(760369441059/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(610980525861/2000000000000 : ℚ),(1527451314653/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(1267136026283/10000000000000 : ℚ),(316784006571/2500000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(805378735793/10000000000000 : ℚ),(402689367897/5000000000000 : ℚ)⟩, ⟨(817355603017/2500000000000 : ℚ),(3269422412069/10000000000000 : ℚ)⟩, ⟨(2578302301197/5000000000000 : ℚ),(1031320920479/2000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-20560588900793/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (64904217299339/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-22620154195733/730000000000000 : ℚ), (-3594737721948479/10285000000000000 : ℚ), (-2574666729723863/4505000000000000 : ℚ)]
            pairSlope := ![(12509011439933/45625000000000 : ℚ), (81420978260997/80351562500000 : ℚ), (3038626548887/2199707031250 : ℚ)]
            pairLower := ![(1/8 : ℚ), (67/144 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(107/272 : ℚ), (193/292 : ℚ), (3205/4096 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91788343307/625000000000 : ℚ),(1468613492913/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46096745241/156250000000 : ℚ),(118007667817/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1219575957473/10000000000000 : ℚ),(609787978737/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(768671718569/10000000000000 : ℚ),(76867171857/1000000000000 : ℚ)⟩, ⟨(3202430831409/10000000000000 : ℚ),(320243083141/1000000000000 : ℚ)⟩, ⟨(79589772297/156250000000 : ℚ),(5093745427009/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-68346861402429/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (196649480870289/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14039757836673/185000000000000 : ℚ), (-422746112165191/1210000000000000 : ℚ), (-101000152832869/125000000000000 : ℚ)]
            pairSlope := ![(5103223514007/11562500000000 : ℚ), (15476495946597/15125000000000 : ℚ), (208889519063/122070312500 : ℚ)]
            pairLower := ![(55/272 : ℚ), (67/144 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(129/272 : ℚ), (193/292 : ℚ), (1751/2048 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15704701609/78125000000 : ℚ),(2010201805953/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3641657053153/10000000000000 : ℚ),(1820828526577/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(133549793471/10000000000000 : ℚ),(2086715523/156250000000 : ℚ)⟩, ⟨(1267136026283/10000000000000 : ℚ),(316784006571/2500000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(266861653471/2000000000000 : ℚ),(333577066839/2500000000000 : ℚ)⟩, ⟨(817355603017/2500000000000 : ℚ),(3269422412069/10000000000000 : ℚ)⟩, ⟨(3275304844271/5000000000000 : ℚ),(6550609688543/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-27318995412713/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (77771192096719/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-54795485034197/740000000000000 : ℚ), (-3594737721948479/10285000000000000 : ℚ), (-769368368879707/937500000000000 : ℚ)]
            pairSlope := ![(19756797668087/46250000000000 : ℚ), (81420978260997/80351562500000 : ℚ), (3149505222953/1831054687500 : ℚ)]
            pairLower := ![(55/272 : ℚ), (67/144 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(129/272 : ℚ), (193/292 : ℚ), (1751/2048 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243919601899/1250000000000 : ℚ),(1951356815193/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1767527093107/5000000000000 : ℚ),(707010837243/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(123291435741/10000000000000 : ℚ),(61645717871/5000000000000 : ℚ)⟩, ⟨(1219575957473/10000000000000 : ℚ),(609787978737/5000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(321364001113/2500000000000 : ℚ),(1285456004453/10000000000000 : ℚ)⟩, ⟨(3202430831409/10000000000000 : ℚ),(320243083141/1000000000000 : ℚ)⟩, ⟨(1624873446581/2500000000000 : ℚ),(259979751453/400000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01Data : CertificateTree :=
  (.split 0 (3/8 : ℚ)
    (.split 1 (3/8 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-115909144562753/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (274239046492947/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47592423868879/286875000000000 : ℚ), (-1961609626417587/2810000000000000 : ℚ), (-5484011753494763/5870000000000000 : ℚ)]
            pairSlope := ![(24001152201913/35859375000000 : ℚ), (68090403065821/43906250000000 : ℚ), (429818335203/229296875000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (193/292 : ℚ), (727/1024 : ℚ)]
            pairUpper := ![(1039/1856 : ℚ), (25/32 : ℚ), (173/192 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1704546243569/5000000000000 : ℚ),(3409092487139/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(253925043049/500000000000 : ℚ),(5078500860981/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(817355603017/2500000000000 : ℚ),(3269422412069/10000000000000 : ℚ)⟩, ⟨(158632810141/400000000000 : ℚ),(1982910126763/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2087860386177/10000000000000 : ℚ),(1043930193089/5000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(150952794271/200000000000 : ℚ),(7547639713551/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-46785576138207/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (109522506379319/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-25075021416419/153000000000000 : ℚ), (-993305807800127/1405000000000000 : ℚ), (-5584879554366199/5870000000000000 : ℚ)]
            pairSlope := ![(3914996471773/5976562500000 : ℚ), (34118217549147/21953125000000 : ℚ), (10829827174689/5732421875000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (193/292 : ℚ), (727/1024 : ℚ)]
            pairUpper := ![(1039/1856 : ℚ), (25/32 : ℚ), (173/192 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3341826867013/10000000000000 : ℚ),(1670913433507/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2489147872257/5000000000000 : ℚ),(995659148903/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(3202430831409/10000000000000 : ℚ),(320243083141/1000000000000 : ℚ)⟩, ⟨(3898474960191/10000000000000 : ℚ),(60913671253/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(2028165230093/10000000000000 : ℚ),(1014082615047/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(3754208675877/5000000000000 : ℚ),(1501683470351/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-139725044216027/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (308480603565717/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-31477192558231/115000000000000 : ℚ), (-9764254965077459/12050000000000000 : ℚ), (-405851066354969/395000000000000 : ℚ)]
            pairSlope := ![(639691547061/718750000000 : ℚ), (320212567806873/188281250000000 : ℚ), (191268160818/96435546875 : ℚ)]
            pairLower := ![(13/32 : ℚ), (413/584 : ℚ), (1535/2048 : ℚ)]
            pairUpper := ![(73/116 : ℚ), (31/38 : ℚ), (11/12 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4109560123999/10000000000000 : ℚ),(1027390031/2500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1142520753947/2000000000000 : ℚ),(714075471217/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(122631057659/312500000000 : ℚ),(3924193845089/10000000000000 : ℚ)⟩, ⟨(4590941452057/10000000000000 : ℚ),(2295470726029/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(114550012981/400000000000 : ℚ),(1431875162263/5000000000000 : ℚ)⟩, ⟨(144278251723/250000000000 : ℚ),(5771130068921/10000000000000 : ℚ)⟩, ⟨(7906256239569/10000000000000 : ℚ),(790625623957/1000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-56594136270599/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (123624584451181/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1254379244559/4600000000000 : ℚ), (-4957808668907409/6025000000000000 : ℚ), (-2152832152944797/2054000000000000 : ℚ)]
            pairSlope := ![(3155177884513/3593750000000 : ℚ), (643525199289627/376562500000000 : ℚ), (10040112161373/5014648437500 : ℚ)]
            pairLower := ![(13/32 : ℚ), (413/584 : ℚ), (1535/2048 : ℚ)]
            pairUpper := ![(73/116 : ℚ), (31/38 : ℚ), (11/12 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4042438305041/10000000000000 : ℚ),(2021219152521/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1123859858647/2000000000000 : ℚ),(1404824823309/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(154272068921/400000000000 : ℚ),(1928400861513/5000000000000 : ℚ)⟩, ⟨(4525230187909/10000000000000 : ℚ),(452523018791/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2798197697901/10000000000000 : ℚ),(1399098848951/5000000000000 : ℚ)⟩, ⟨(5712678289109/10000000000000 : ℚ),(571267828911/1000000000000 : ℚ)⟩, ⟨(78719342417/100000000000 : ℚ),(7871934241701/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-103997718318957/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (51228020857329/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-57294855571049/333750000000000 : ℚ), (-1103618739656769/1720000000000000 : ℚ), (-342573686025891/422500000000000 : ℚ)]
            pairSlope := ![(1793329114961/2607421875000 : ℚ), (6330337871337/4300000000000 : ℚ), (11382517924707/6601562500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (173/272 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(587/1024 : ℚ), (61/80 : ℚ), (673/768 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(382344552643/1250000000000 : ℚ),(611751284229/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4743335264567/10000000000000 : ℚ),(592916908071/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(736764083393/2500000000000 : ℚ),(2947056333573/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(278242203143/1250000000000 : ℚ),(445187525029/2000000000000 : ℚ)⟩, ⟨(4808920413377/10000000000000 : ℚ),(2404460206689/5000000000000 : ℚ)⟩, ⟨(1750271366379/2500000000000 : ℚ),(7001085465517/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-8378687232991/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (102089142649857/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-45316148310001/267000000000000 : ℚ), (-13949660350343/21500000000000 : ℚ), (-1392054175132191/1690000000000000 : ℚ)]
            pairSlope := ![(878346858349/1303710937500 : ℚ), (7917905026009/5375000000000 : ℚ), (2288961407091/1320312500000 : ℚ)]
            pairLower := ![(5/16 : ℚ), (173/272 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(587/1024 : ℚ), (61/80 : ℚ), (673/768 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(598477659499/2000000000000 : ℚ),(374048537187/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4640415574993/10000000000000 : ℚ),(2320207787497/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1440563152107/5000000000000 : ℚ),(576225260843/2000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2164860406747/10000000000000 : ℚ),(541215101687/2500000000000 : ℚ)⟩, ⟨(2372081390461/5000000000000 : ℚ),(4744162780923/10000000000000 : ℚ)⟩, ⟨(1391003001761/2000000000000 : ℚ),(3477507504403/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-128207945977197/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (292216901439501/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-21054477085271/75000000000000 : ℚ), (-470947037997167/622000000000000 : ℚ), (-338574371680629/370000000000000 : ℚ)]
            pairSlope := ![(2126402484857/2343750000000 : ℚ), (6339529419131/3887500000000 : ℚ), (428023250049/231250000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (373/544 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(41/64 : ℚ), (4/5 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(471352742563/1250000000000 : ℚ),(754164388101/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5411424100731/10000000000000 : ℚ),(1352856025183/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3609913675739/10000000000000 : ℚ),(180495683787/500000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(751225795143/2500000000000 : ℚ),(3004903180573/10000000000000 : ℚ)⟩, ⟨(2737240575977/5000000000000 : ℚ),(1094896230391/2000000000000 : ℚ)⟩, ⟨(3715211081841/5000000000000 : ℚ),(7430422163683/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-51846600270063/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (116920449150967/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-20987442971347/75000000000000 : ℚ), (-29853508119529/38875000000000 : ℚ), (-344673036930249/370000000000000 : ℚ)]
            pairSlope := ![(2098925281309/2343750000000 : ℚ), (31812141091907/19437500000000 : ℚ), (2695162955559/1445312500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (373/544 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(41/64 : ℚ), (4/5 : ℚ), (43/48 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3703328590717/10000000000000 : ℚ),(1851664295359/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2657282935249/5000000000000 : ℚ),(5314565870499/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(885609612911/2500000000000 : ℚ),(708487690329/2000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(183671044129/625000000000 : ℚ),(587747341213/2000000000000 : ℚ)⟩, ⟨(1082748173763/2000000000000 : ℚ),(338358804301/625000000000 : ℚ)⟩, ⟨(3694833345197/5000000000000 : ℚ),(1477933338079/2000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (3/8 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-19702490230913/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (247548731752719/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-19157843582153/123750000000000 : ℚ), (-1366080350505417/2450000000000000 : ℚ), (-6363365751230227/6902500000000000 : ℚ)]
            pairSlope := ![(76598043424/120849609375 : ℚ), (206447662722691/153125000000000 : ℚ), (12533972750929/6740722656250 : ℚ)]
            pairLower := ![(5/16 : ℚ), (183/304 : ℚ), (79/112 : ℚ)]
            pairUpper := ![(239/448 : ℚ), (151/208 : ℚ), (1839/2048 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(724356258489/2500000000000 : ℚ),(2897425033957/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2292117886599/5000000000000 : ℚ),(4584235773199/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(101605977389/400000000000 : ℚ),(1270074717363/5000000000000 : ℚ)⟩, ⟨(3896767417619/10000000000000 : ℚ),(194838370881/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1833258447079/10000000000000 : ℚ),(45831461177/250000000000 : ℚ)⟩, ⟨(4211790428431/10000000000000 : ℚ),(263236901777/625000000000 : ℚ)⟩, ⟨(7477902489313/10000000000000 : ℚ),(3738951244657/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-7928800720447/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (98565944940683/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3023329040207/19800000000000 : ℚ), (-2755604859126991/4900000000000000 : ℚ), (-12957729876704067/13805000000000000 : ℚ)]
            pairSlope := ![(1915749543253/3093750000000 : ℚ), (412091241589313/306250000000000 : ℚ), (12629452365873/6740722656250 : ℚ)]
            pairLower := ![(5/16 : ℚ), (183/304 : ℚ), (79/112 : ℚ)]
            pairUpper := ![(239/448 : ℚ), (151/208 : ℚ), (1839/2048 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(566342908603/2000000000000 : ℚ),(353964317877/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(70004222259/156250000000 : ℚ),(4480270224577/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1238249456897/5000000000000 : ℚ),(495299782759/2000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(4144884507273/10000000000000 : ℚ),(2072442253637/5000000000000 : ℚ)⟩, ⟨(7437763871159/10000000000000 : ℚ),(185944096779/250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-122846763285753/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (284462440070769/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-117075998602157/450000000000000 : ℚ), (-159073969515609/235000000000000 : ℚ), (-306919350876189/302000000000000 : ℚ)]
            pairSlope := ![(12046809993029/14062500000000 : ℚ), (11163639089447/7343750000000 : ℚ), (2905241680901/1474609375000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (21/32 : ℚ), (167/224 : ℚ)]
            pairUpper := ![(17/28 : ℚ), (10/13 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1806570048319/5000000000000 : ℚ),(3613140096639/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5267822964273/10000000000000 : ℚ),(2633911482137/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(565685224937/1250000000000 : ℚ),(4525481799497/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(984879152157/2000000000000 : ℚ),(2462197880393/5000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-49639285133869/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (4549110905207/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-116508885238807/450000000000000 : ℚ), (-161007112468821/235000000000000 : ℚ), (-5182531449289/5000000000000 : ℚ)]
            pairSlope := ![(11869261488679/14062500000000 : ℚ), (22361807307749/14687500000000 : ℚ), (38836859873/19531250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (21/32 : ℚ), (167/224 : ℚ)]
            pairUpper := ![(17/28 : ℚ), (10/13 : ℚ), (117/128 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1772831611923/5000000000000 : ℚ),(3545663223847/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2584722105231/5000000000000 : ℚ),(5169444210463/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-17935207265753/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (233325684221373/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12702330971767/79375000000000 : ℚ), (-13702693461776263/26770000000000000 : ℚ), (-1809756997293891/2237500000000000 : ℚ)]
            pairSlope := ![(6454464408541/9921875000000 : ℚ), (1069713382633659/836562500000000 : ℚ), (3760868663173/2185058593750 : ℚ)]
            pairLower := ![(5/16 : ℚ), (167/288 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(297/544 : ℚ), (413/584 : ℚ), (3583/4096 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20605706877/78125000000 : ℚ),(2637530480257/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4320846004099/10000000000000 : ℚ),(43208460041/100000000000 : ℚ)⟩]
            lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(2296015180501/10000000000000 : ℚ),(1148007590251/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(78052240723/400000000000 : ℚ),(487826504519/2500000000000 : ℚ)⟩, ⟨(122631057659/312500000000 : ℚ),(3924193845089/10000000000000 : ℚ)⟩, ⟨(87097268589/125000000000 : ℚ),(6967781487121/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-36025246226463/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (92741241208341/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1253804284921/7937500000000 : ℚ), (-1379873803746837/2677000000000000 : ℚ), (-7353601207305489/8950000000000000 : ℚ)]
            pairSlope := ![(25244585522371/39687500000000 : ℚ), (1065985427512503/836562500000000 : ℚ), (3781239660693/2185058593750 : ℚ)]
            pairLower := ![(5/16 : ℚ), (167/288 : ℚ), (21/32 : ℚ)]
            pairUpper := ![(297/544 : ℚ), (413/584 : ℚ), (3583/4096 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2573231873317/10000000000000 : ℚ),(1286615936659/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(843102192803/2000000000000 : ℚ),(263469435251/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1117148633573/5000000000000 : ℚ),(2234297267147/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(473285577253/2500000000000 : ℚ),(1893142309013/10000000000000 : ℚ)⟩, ⟨(154272068921/400000000000 : ℚ),(1928400861513/5000000000000 : ℚ)⟩, ⟨(6921318991013/10000000000000 : ℚ),(3460659495507/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-114124070477739/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (271572196474377/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-61307879441921/230000000000000 : ℚ), (-30928695427901287/48890000000000000 : ℚ), (-55934752045311/61250000000000 : ℚ)]
            pairSlope := ![(6270261187953/7187500000000 : ℚ), (222698091647151/152781250000000 : ℚ), (1768868172073/957031250000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (367/576 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(21/34 : ℚ), (55/73 : ℚ), (229/256 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3356590308167/10000000000000 : ℚ),(419573788521/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201164589981/400000000000 : ℚ),(2514557374763/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2961131322501/10000000000000 : ℚ),(1480565661251/5000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(68067379069/250000000000 : ℚ),(2722695162761/10000000000000 : ℚ)⟩, ⟨(72749090019/156250000000 : ℚ),(4655941761217/10000000000000 : ℚ)⟩, ⟨(7401298090753/10000000000000 : ℚ),(3700649045377/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-46051810774841/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (108426281903291/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-152607873371647/575000000000000 : ℚ), (-6253172229497481/9778000000000000 : ℚ), (-455519487262653/490000000000000 : ℚ)]
            pairSlope := ![(15453617715009/17968750000000 : ℚ), (111384710323209/76390625000000 : ℚ), (3564050974049/1914062500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (367/576 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(21/34 : ℚ), (55/73 : ℚ), (229/256 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(205588440959/625000000000 : ℚ),(657883011069/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(123211683981/250000000000 : ℚ),(4928467359241/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(180946365649/625000000000 : ℚ),(579028370077/2000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2657884097109/10000000000000 : ℚ),(265788409711/1000000000000 : ℚ)⟩, ⟨(2295247563877/5000000000000 : ℚ),(918099025551/2000000000000 : ℚ)⟩, ⟨(7360167057031/10000000000000 : ℚ),(920020882129/1250000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (3/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (3/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 1 (3/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (3/8 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-117445247324141/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (276521785613829/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-170519613714033/1070000000000000 : ℚ), (-21269979292152239/39550000000000000 : ℚ), (-68646275230979/57500000000000 : ℚ)]
          pairSlope := ![(11207236425079/16718750000000 : ℚ), (3284783004609273/2471875000000000 : ℚ), (121905117633/56152343750 : ℚ)]
          pairLower := ![(135/464 : ℚ), (83/146 : ℚ), (835/1024 : ℚ)]
          pairUpper := ![(1075/1856 : ℚ), (227/304 : ℚ), (181/192 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86356799503/250000000000 : ℚ),(3454271980121/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5120773807663/10000000000000 : ℚ),(320048362979/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1783498021/50000000000 : ℚ),(356699604201/10000000000000 : ℚ)⟩, ⟨(1088248665177/5000000000000 : ℚ),(435299466071/2000000000000 : ℚ)⟩, ⟨(5764260520447/10000000000000 : ℚ),(11258321329/19531250000 : ℚ)⟩]
          upperPowers := ![⟨(457796349291/2000000000000 : ℚ),(286122718307/1250000000000 : ℚ)⟩, ⟨(4544761933533/10000000000000 : ℚ),(2272380966767/5000000000000 : ℚ)⟩, ⟨(1705488637359/2000000000000 : ℚ),(2131860796699/2500000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-47417168021507/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (22092217800279/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-168451807742327/1070000000000000 : ℚ), (-2680367875698969/4943750000000000 : ℚ), (-477446498459571/391000000000000 : ℚ)]
          pairSlope := ![(54867423599161/83593750000000 : ℚ), (819362149813201/617968750000000 : ℚ), (4194858802263/1909179687500 : ℚ)]
          pairLower := ![(135/464 : ℚ), (83/146 : ℚ), (835/1024 : ℚ)]
          pairUpper := ![(1075/1856 : ℚ), (227/304 : ℚ), (181/192 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3386940572963/10000000000000 : ℚ),(846735143241/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1255239647743/2500000000000 : ℚ),(5020958590973/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167673110567/5000000000000 : ℚ),(67069244227/2000000000000 : ℚ)⟩, ⟨(2115896404743/10000000000000 : ℚ),(264487050593/1250000000000 : ℚ)⟩, ⟨(5705752468499/10000000000000 : ℚ),(11411504937/20000000000 : ℚ)⟩]
          upperPowers := ![⟨(2227326345243/10000000000000 : ℚ),(556831586311/2500000000000 : ℚ)⟩, ⟨(895774608887/2000000000000 : ℚ),(1119718261109/2500000000000 : ℚ)⟩, ⟨(8502325003341/10000000000000 : ℚ),(4251162501671/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-142611514181361/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (312477811430697/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-45780725564281/170625000000000 : ℚ), (-21269979292152239/39550000000000000 : ℚ), (-1377631456039/922851562500 : ℚ)]
          pairSlope := ![(2413743170567/2666015625000 : ℚ), (3284783004609273/2471875000000000 : ℚ), (2300483018539/922851562500 : ℚ)]
          pairLower := ![(347/928 : ℚ), (83/146 : ℚ), (1859/2048 : ℚ)]
          pairUpper := ![(155/232 : ℚ), (227/304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83889125989/200000000000 : ℚ),(4194456299451/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1157325227521/2000000000000 : ℚ),(2893313068803/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(702279588751/10000000000000 : ℚ),(43892474297/625000000000 : ℚ)⟩, ⟨(1088248665177/5000000000000 : ℚ),(435299466071/2000000000000 : ℚ)⟩, ⟨(384975849073/500000000000 : ℚ),(7699516981461/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3365720328687/10000000000000 : ℚ),(210357520543/625000000000 : ℚ)⟩, ⟨(4544761933533/10000000000000 : ℚ),(2272380966767/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-2311405878601/3200000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (125273905675589/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-243357926030343/910000000000000 : ℚ), (-2680367875698969/4943750000000000 : ℚ), (-16843055452/10986328125 : ℚ)]
          pairSlope := ![(25422896740083/28437500000000 : ℚ), (819362149813201/617968750000000 : ℚ), (27829383577/10986328125 : ℚ)]
          pairLower := ![(347/928 : ℚ), (83/146 : ℚ), (1859/2048 : ℚ)]
          pairUpper := ![(155/232 : ℚ), (227/304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1651004199/4000000000 : ℚ),(4127510497501/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5694268439799/10000000000000 : ℚ),(28471342199/50000000000 : ℚ)⟩]
          lowerPowers := ![⟨(133714688437/2000000000000 : ℚ),(334286721093/5000000000000 : ℚ)⟩, ⟨(2115896404743/10000000000000 : ℚ),(264487050593/1250000000000 : ℚ)⟩, ⟨(7662331779531/10000000000000 : ℚ),(1915582944883/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1649264138683/5000000000000 : ℚ),(3298528277367/10000000000000 : ℚ)⟩, ⟨(895774608887/2000000000000 : ℚ),(1119718261109/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (5/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-6555182107123/8000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (341059410845829/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2012360207164597/5515000000000000 : ℚ), (-120136099882717/152500000000000 : ℚ), (-8706123231713673/6685000000000000 : ℚ)]
            pairSlope := ![(18323127868079/17234375000000 : ℚ), (510293010998901/305000000000000 : ℚ), (119555188889133/52226562500000 : ℚ)]
            pairLower := ![(73/160 : ℚ), (9/13 : ℚ), (3725/4352 : ℚ)]
            pairUpper := ![(161/232 : ℚ), (31/38 : ℚ), (23/24 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4819986843471/10000000000000 : ℚ),(301249177717/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6315915015663/10000000000000 : ℚ),(394744688479/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1201843085357/10000000000000 : ℚ),(600921542679/5000000000000 : ℚ)⟩, ⟨(3705166461637/10000000000000 : ℚ),(1852583230819/5000000000000 : ℚ)⟩, ⟨(3285117883183/5000000000000 : ℚ),(6570235766367/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3729171067161/10000000000000 : ℚ),(1864585533581/5000000000000 : ℚ)⟩, ⟨(144278251723/250000000000 : ℚ),(5771130068921/10000000000000 : ℚ)⟩, ⟨(8914455156349/10000000000000 : ℚ),(178289103127/200000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-13314791279473/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (27416968490857/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-403072011306353/1103000000000000 : ℚ), (-24387852266141/30500000000000 : ℚ), (-3567488796072169/2674000000000000 : ℚ)]
            pairSlope := ![(4542250023901/4308593750000 : ℚ), (51252832252297/30500000000000 : ℚ), (121185060665763/52226562500000 : ℚ)]
            pairLower := ![(73/160 : ℚ), (9/13 : ℚ), (3725/4352 : ℚ)]
            pairUpper := ![(161/232 : ℚ), (31/38 : ℚ), (23/24 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(475528259981/1000000000000 : ℚ),(4755282599811/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6231129202467/10000000000000 : ℚ),(1557782300617/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(231120202149/2000000000000 : ℚ),(577800505373/5000000000000 : ℚ)⟩, ⟨(3637664837599/10000000000000 : ℚ),(4547081047/12500000000 : ℚ)⟩, ⟨(6519327876889/10000000000000 : ℚ),(651932787689/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3661669989449/10000000000000 : ℚ),(73233399789/200000000000 : ℚ)⟩, ⟨(5712678289109/10000000000000 : ℚ),(571267828911/1000000000000 : ℚ)⟩, ⟨(4447752768501/5000000000000 : ℚ),(8895505537003/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-187580621535857/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (371335206459087/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5343485571904873/10695000000000000 : ℚ), (-120136099882717/152500000000000 : ℚ), (-313800403493/204101562500 : ℚ)]
            pairSlope := ![(85815959507123/66843750000000 : ℚ), (510293010998901/305000000000000 : ℚ), (517901965993/204101562500 : ℚ)]
            pairLower := ![(169/320 : ℚ), (9/13 : ℚ), (8077/8704 : ℚ)]
            pairUpper := ![(22/29 : ℚ), (31/38 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2758538551997/5000000000000 : ℚ),(1103415420799/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(687657789739/1000000000000 : ℚ),(6876577897391/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(891988315309/5000000000000 : ℚ),(1783976630619/10000000000000 : ℚ)⟩, ⟨(3705166461637/10000000000000 : ℚ),(1852583230819/5000000000000 : ℚ)⟩, ⟨(8172110708259/10000000000000 : ℚ),(408605535413/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(948629529621/2000000000000 : ℚ),(2371573824053/5000000000000 : ℚ)⟩, ⟨(144278251723/250000000000 : ℚ),(5771130068921/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-76393062993489/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (149627659318247/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-107626593455167/213900000000000 : ℚ), (-24387852266141/30500000000000 : ℚ), (-1289758321761/816406250000 : ℚ)]
            pairSlope := ![(85554439999789/66843750000000 : ℚ), (51252832252297/30500000000000 : ℚ), (2106164571761/816406250000 : ℚ)]
            pairLower := ![(169/320 : ℚ), (9/13 : ℚ), (8077/8704 : ℚ)]
            pairUpper := ![(22/29 : ℚ), (31/38 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1364161839169/2500000000000 : ℚ),(5456647356677/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3400628620869/5000000000000 : ℚ),(6801257241739/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(863964706509/5000000000000 : ℚ),(1727929413019/10000000000000 : ℚ)⟩, ⟨(3637664837599/10000000000000 : ℚ),(4547081047/12500000000 : ℚ)⟩, ⟨(508851218469/625000000000 : ℚ),(1628323899101/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4678082516459/10000000000000 : ℚ),(233904125823/500000000000 : ℚ)⟩, ⟨(5712678289109/10000000000000 : ℚ),(571267828911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-152005050783459/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (325283536622313/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-22238260798219621/65622500000000000 : ℚ), (-20999421934351531/29510000000000000 : ℚ), (-1659828917980253/1277500000000000 : ℚ)]
            pairSlope := ![(8330784795455023/8202812500000000 : ℚ), (231841096941223/147550000000000 : ℚ), (1140682721047/499023437500 : ℚ)]
            pairLower := ![(411/928 : ℚ), (193/292 : ℚ), (1751/2048 : ℚ)]
            pairUpper := ![(655/968 : ℚ), (61/77 : ℚ), (521/544 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4470736787747/10000000000000 : ℚ),(1117684196937/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6023769196709/10000000000000 : ℚ),(602376919671/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(277289479119/2500000000000 : ℚ),(1109157916477/10000000000000 : ℚ)⟩, ⟨(817355603017/2500000000000 : ℚ),(3269422412069/10000000000000 : ℚ)⟩, ⟨(3275304844271/5000000000000 : ℚ),(6550609688543/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3483277265423/10000000000000 : ℚ),(217704829089/625000000000 : ℚ)⟩, ⟨(2665849335109/5000000000000 : ℚ),(5331698670219/10000000000000 : ℚ)⟩, ⟨(8899074114227/10000000000000 : ℚ),(2224768528557/2500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-61664139628137/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (130561924518509/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-88965627976692697/262490000000000000 : ℚ), (-2659402455706609/3688750000000000 : ℚ), (-11902016271792091/8942500000000000 : ℚ)]
            pairSlope := ![(8249698422306143/8202812500000000 : ℚ), (5810798681677451/3688750000000000 : ℚ), (40466450234639/17465820312500 : ℚ)]
            pairLower := ![(411/928 : ℚ), (193/292 : ℚ), (1751/2048 : ℚ)]
            pairUpper := ![(655/968 : ℚ), (61/77 : ℚ), (521/544 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(550572675251/1250000000000 : ℚ),(4404581402009/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5934632932659/10000000000000 : ℚ),(296731646633/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1064898157359/10000000000000 : ℚ),(13311226967/125000000000 : ℚ)⟩, ⟨(3202430831409/10000000000000 : ℚ),(320243083141/1000000000000 : ℚ)⟩, ⟨(1624873446581/2500000000000 : ℚ),(259979751453/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(1707954695993/5000000000000 : ℚ),(3415909391987/10000000000000 : ℚ)⟩, ⟨(5269962829871/10000000000000 : ℚ),(329372676867/625000000000 : ℚ)⟩, ⟨(8879873211891/10000000000000 : ℚ),(2219968302973/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-173519645393671/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (353557365319863/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-77477256662239427/170270000000000000 : ℚ), (-20999421934351531/29510000000000000 : ℚ), (-371351797981/241699218750 : ℚ)]
            pairSlope := ![(1612067428235451/1330234375000000 : ℚ), (231841096941223/147550000000000 : ℚ), (613051016731/241699218750 : ℚ)]
            pairLower := ![(943/1856 : ℚ), (193/292 : ℚ), (3799/4096 : ℚ)]
            pairUpper := ![(89/121 : ℚ), (61/77 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1020703796433/2000000000000 : ℚ),(2551759491083/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3273679308517/5000000000000 : ℚ),(1309471723407/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(80350956437/500000000000 : ℚ),(1607019128741/10000000000000 : ℚ)⟩, ⟨(817355603017/2500000000000 : ℚ),(3269422412069/10000000000000 : ℚ)⟩, ⟨(4080423474903/5000000000000 : ℚ),(8160846949807/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2181737630687/5000000000000 : ℚ),(34907802091/80000000000 : ℚ)⟩, ⟨(2665849335109/5000000000000 : ℚ),(5331698670219/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-70564773258963/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (142258750609877/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-38946746942022797/85135000000000000 : ℚ), (-2659402455706609/3688750000000000 : ℚ), (-1144712244061/725097656250 : ℚ)]
            pairSlope := ![(1604461638150877/1330234375000000 : ℚ), (5810798681677451/3688750000000000 : ℚ), (1869809900311/725097656250 : ℚ)]
            pairLower := ![(943/1856 : ℚ), (193/292 : ℚ), (3799/4096 : ℚ)]
            pairUpper := ![(89/121 : ℚ), (61/77 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5040340947067/10000000000000 : ℚ),(1260085236767/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6466306845903/10000000000000 : ℚ),(404144177869/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1553523160811/10000000000000 : ℚ),(388380790203/2500000000000 : ℚ)⟩, ⟨(3202430831409/10000000000000 : ℚ),(320243083141/1000000000000 : ℚ)⟩, ⟨(1016273762461/1250000000000 : ℚ),(8130190099689/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4296974237729/10000000000000 : ℚ),(429697423773/1000000000000 : ℚ)⟩, ⟨(5269962829871/10000000000000 : ℚ),(329372676867/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-110023539675217/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (10615475408193/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-68498910382339/371250000000000 : ℚ), (-122584383461879/256000000000000 : ℚ), (-1248085788014401/1130000000000000 : ℚ)]
          pairSlope := ![(2113987533073/2900390625000 : ℚ), (39658804203823/32000000000000 : ℚ), (457082736627/220703125000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (73/136 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(617/1024 : ℚ), (29/40 : ℚ), (713/768 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1617993230517/5000000000000 : ℚ),(647197292207/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4914571948237/10000000000000 : ℚ),(2457285974119/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1863874512929/10000000000000 : ℚ),(186387451293/1000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(318324505407/1250000000000 : ℚ),(2546596043257/10000000000000 : ℚ)⟩, ⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(4091065575601/5000000000000 : ℚ),(8182131151203/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-44367073334847/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (105884996884073/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-54268932026827/297000000000000 : ℚ), (-616634973145913/1280000000000000 : ℚ), (-637395995583221/565000000000000 : ℚ)]
          pairSlope := ![(2074733835041/2900390625000 : ℚ), (39491378602189/32000000000000 : ℚ), (9239596001073/4414062500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (73/136 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(617/1024 : ℚ), (29/40 : ℚ), (713/768 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3169076666773/10000000000000 : ℚ),(1584538333387/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4812954403821/10000000000000 : ℚ),(2406477201911/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(903391233069/5000000000000 : ℚ),(1806782466139/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(248290052509/1000000000000 : ℚ),(2482900525091/10000000000000 : ℚ)⟩, ⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(1018973442207/1250000000000 : ℚ),(8151787537657/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-139776262725697/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (308551796390277/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-59640016362721/187500000000000 : ℚ), (-122584383461879/256000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(1463690469373/1464843750000 : ℚ), (39658804203823/32000000000000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (73/136 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(179/256 : ℚ), (29/40 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2055533275377/5000000000000 : ℚ),(822213310151/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45711377243/80000000000 : ℚ),(357120134711/625000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1863874512929/10000000000000 : ℚ),(186387451293/1000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩, ⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-56615266028507/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (123653954441809/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-59616875126777/187500000000000 : ℚ), (-616634973145913/1280000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(724647493663/732421875000 : ℚ), (39491378602189/32000000000000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (73/136 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(179/256 : ℚ), (29/40 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4043947573463/10000000000000 : ℚ),(505493446683/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5620634292809/10000000000000 : ℚ),(562063429281/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(903391233069/5000000000000 : ℚ),(1806782466139/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩, ⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-151032278658763/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (323971287684111/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-858130907282659/2250000000000000 : ℚ), (-1529028905513651/2230000000000000 : ℚ), (-141201666082589/115000000000000 : ℚ)]
          pairSlope := ![(301126078666/274658203125 : ℚ), (21483110956247/13937500000000 : ℚ), (99204807/44921875 : ℚ)]
          pairLower := ![(103/224 : ℚ), (173/272 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(91/128 : ℚ), (4/5 : ℚ), (91/96 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4442125842903/10000000000000 : ℚ),(555265730363/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2999734145223/5000000000000 : ℚ),(5999468290447/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(306853347823/2500000000000 : ℚ),(1227413391293/10000000000000 : ℚ)⟩, ⟨(736764083393/2500000000000 : ℚ),(2947056333573/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(995141527631/2500000000000 : ℚ),(159222644421/400000000000 : ℚ)⟩, ⟨(2737240575977/5000000000000 : ℚ),(1094896230391/2000000000000 : ℚ)⟩, ⟨(8655246281513/10000000000000 : ℚ),(4327623140757/5000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-2450489181309/3200000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (130019756347613/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-860182042378271/2250000000000000 : ℚ), (-19352755406749/27875000000000 : ℚ), (-288993130526469/230000000000000 : ℚ)]
          pairSlope := ![(19128141724181/17578125000000 : ℚ), (43054447598217/27875000000000 : ℚ), (2009060871843/898437500000 : ℚ)]
          pairLower := ![(103/224 : ℚ), (173/272 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(91/128 : ℚ), (4/5 : ℚ), (91/96 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87517470761/200000000000 : ℚ),(4375873538051/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5909988924891/10000000000000 : ℚ),(1477497231223/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(295161919637/2500000000000 : ℚ),(1180647678549/10000000000000 : ℚ)⟩, ⟨(1440563152107/5000000000000 : ℚ),(576225260843/2000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3913239353431/10000000000000 : ℚ),(489154919179/1250000000000 : ℚ)⟩, ⟨(1082748173763/2000000000000 : ℚ),(338358804301/625000000000 : ℚ)⟩, ⟨(2158032330153/2500000000000 : ℚ),(8632129320613/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-177960067629841/200000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (359227344762441/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-585603728300497/1110000000000000 : ℚ), (-1529028905513651/2230000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
          pairSlope := ![(23111581219601/17343750000000 : ℚ), (21483110956247/13937500000000 : ℚ), (2154241993759/859375000000 : ℚ)]
          pairLower := ![(239/448 : ℚ), (173/272 : ℚ), (117/128 : ℚ)]
          pairUpper := ![(25/32 : ℚ), (4/5 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(523411963617/1000000000000 : ℚ),(5234119636171/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6652358236341/10000000000000 : ℚ),(3326179118171/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1833258447079/10000000000000 : ℚ),(45831461177/250000000000 : ℚ)⟩, ⟨(736764083393/2500000000000 : ℚ),(2947056333573/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(2737240575977/5000000000000 : ℚ),(1094896230391/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-72404420440951/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (144607797016331/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-147598419854281/277500000000000 : ℚ), (-19352755406749/27875000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
          pairSlope := ![(23067540881147/17343750000000 : ℚ), (43054447598217/27875000000000 : ℚ), (1094706239007/429687500000 : ℚ)]
          pairLower := ![(239/448 : ℚ), (173/272 : ℚ), (117/128 : ℚ)]
          pairUpper := ![(25/32 : ℚ), (4/5 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5171744317209/10000000000000 : ℚ),(517174431721/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10270440129/15625000000 : ℚ),(6573081682561/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(1440563152107/5000000000000 : ℚ),(576225260843/2000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(1082748173763/2000000000000 : ℚ),(338358804301/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 1 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 2 (5/16 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 1 (3/8 : ℚ)
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-93276516596609/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (239180980858497/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-150894711271553/1217500000000000 : ℚ), (-1475574904572569/3740000000000000 : ℚ), (-4869866342433/4109375000000 : ℚ)]
          pairSlope := ![(10956725901359/19023437500000 : ℚ), (514498562339957/467500000000000 : ℚ), (2775272678161/1284179687500 : ℚ)]
          pairLower := ![(67/256 : ℚ), (75/152 : ℚ), (13/16 : ℚ)]
          pairUpper := ![(239/448 : ℚ), (71/104 : ℚ), (1927/2048 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1371713479361/5000000000000 : ℚ),(2743426958723/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(885855484661/2000000000000 : ℚ),(2214638711653/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(134005944871/5000000000000 : ℚ),(268011889743/10000000000000 : ℚ)⟩, ⟨(1484867575093/10000000000000 : ℚ),(742433787547/5000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩]
          upperPowers := ![⟨(1833258447079/10000000000000 : ℚ),(45831461177/250000000000 : ℚ)⟩, ⟨(445982213253/1250000000000 : ℚ),(142714308241/400000000000 : ℚ)⟩, ⟨(530236690033/625000000000 : ℚ),(8483787040529/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-7499796153169/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (3805516250657/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-593596960995649/4870000000000000 : ℚ), (-1479325720885083/3740000000000000 : ℚ), (-3187408039195433/2630000000000000 : ℚ)]
          pairSlope := ![(5340726522579/9511718750000 : ℚ), (102113302272527/93500000000000 : ℚ), (140421907802/64208984375 : ℚ)]
          pairLower := ![(67/256 : ℚ), (75/152 : ℚ), (13/16 : ℚ)]
          pairUpper := ![(239/448 : ℚ), (71/104 : ℚ), (1927/2048 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(267849862613/1000000000000 : ℚ),(2678498626131/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4324450284837/10000000000000 : ℚ),(2162225142419/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(5012747147/200000000000 : ℚ),(250637357351/10000000000000 : ℚ)⟩, ⟨(1433337975707/10000000000000 : ℚ),(358334493927/2500000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(111034951309/625000000000 : ℚ),(355311844189/2000000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(1057249186071/1250000000000 : ℚ),(8457993488569/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-112910853207071/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (53950172076099/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1983927608520169/9930000000000000 : ℚ), (-1475574904572569/3740000000000000 : ℚ), (-465495069633/312500000000 : ℚ)]
          pairSlope := ![(7342930587923/9697265625000 : ℚ), (514498562339957/467500000000000 : ℚ), (777995069633/312500000000 : ℚ)]
          pairLower := ![(169/512 : ℚ), (75/152 : ℚ), (29/32 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (71/104 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(664181489453/2000000000000 : ℚ),(1660453723633/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2497693151671/5000000000000 : ℚ),(4995386303343/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(125373345971/2500000000000 : ℚ),(100298676777/2000000000000 : ℚ)⟩, ⟨(1484867575093/10000000000000 : ℚ),(742433787547/5000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(445982213253/1250000000000 : ℚ),(142714308241/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-45553231672071/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (107677792676971/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-655661869624473/3310000000000000 : ℚ), (-1479325720885083/3740000000000000 : ℚ), (-1434124654877/937500000000 : ℚ)]
          pairSlope := ![(1202229056903/1616210937500 : ℚ), (102113302272527/93500000000000 : ℚ), (2371624654877/937500000000 : ℚ)]
          pairLower := ![(169/512 : ℚ), (75/152 : ℚ), (29/32 : ℚ)]
          pairUpper := ![(17/28 : ℚ), (71/104 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3253802262289/10000000000000 : ℚ),(325380226229/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(61180564021/125000000000 : ℚ),(4894445121681/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(59307013913/1250000000000 : ℚ),(94891222261/2000000000000 : ℚ)⟩, ⟨(1433337975707/10000000000000 : ℚ),(358334493927/2500000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(437551108989/1250000000000 : ℚ),(3500408871913/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-88012468183083/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (230590956890331/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7123276718369/50000000000000 : ℚ), (-422746112165191/1210000000000000 : ℚ), (-6607176105602023/5990000000000000 : ℚ)]
          pairSlope := ![(487755230397/781250000000 : ℚ), (15476495946597/15125000000000 : ℚ), (1512967021392/731201171875 : ℚ)]
          pairLower := ![(19/68 : ℚ), (67/144 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(151/272 : ℚ), (193/292 : ℚ), (3799/4096 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2588602005383/10000000000000 : ℚ),(323575250673/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(133443840793/312500000000 : ℚ),(4270202905377/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(159893446049/5000000000000 : ℚ),(319786892099/10000000000000 : ℚ)⟩, ⟨(1267136026283/10000000000000 : ℚ),(316784006571/2500000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1020637970279/5000000000000 : ℚ),(2041275940559/10000000000000 : ℚ)⟩, ⟨(817355603017/2500000000000 : ℚ),(3269422412069/10000000000000 : ℚ)⟩, ⟨(4080423474903/5000000000000 : ℚ),(8160846949807/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-35344688423041/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (91622477509233/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-105333019388467/750000000000000 : ℚ), (-3594737721948479/10285000000000000 : ℚ), (-3374187933068983/2995000000000000 : ℚ)]
          pairSlope := ![(3574353308983/5859375000000 : ℚ), (81420978260997/80351562500000 : ℚ), (3058267895723/1462402343750 : ℚ)]
          pairLower := ![(19/68 : ℚ), (67/144 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(151/272 : ℚ), (193/292 : ℚ), (3799/4096 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(631155150411/2500000000000 : ℚ),(504924120329/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4164658068601/10000000000000 : ℚ),(2082329034301/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(150017836179/5000000000000 : ℚ),(300035672359/10000000000000 : ℚ)⟩, ⟨(1219575957473/10000000000000 : ℚ),(609787978737/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39641685767/200000000000 : ℚ),(1982084288351/10000000000000 : ℚ)⟩, ⟨(3202430831409/10000000000000 : ℚ),(320243083141/1000000000000 : ℚ)⟩, ⟨(1016273762461/1250000000000 : ℚ),(8130190099689/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-110906930309809/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (53345304933417/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-178960516207759/760000000000000 : ℚ), (-422746112165191/1210000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(39594945424903/47500000000000 : ℚ), (15476495946597/15125000000000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(97/272 : ℚ), (67/144 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(173/272 : ℚ), (193/292 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1630984269261/5000000000000 : ℚ),(3261968538523/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4939380086427/10000000000000 : ℚ),(1234845021607/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(617941896813/10000000000000 : ℚ),(308970948407/5000000000000 : ℚ)⟩, ⟨(1267136026283/10000000000000 : ℚ),(316784006571/2500000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(736764083393/2500000000000 : ℚ),(2947056333573/10000000000000 : ℚ)⟩, ⟨(817355603017/2500000000000 : ℚ),(3269422412069/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-44729924974809/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (21287050432153/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-35587406108243/152000000000000 : ℚ), (-3594737721948479/10285000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(7800398502019/9500000000000 : ℚ), (81420978260997/80351562500000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(97/272 : ℚ), (67/144 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(173/272 : ℚ), (193/292 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99843582533/312500000000 : ℚ),(3194994641057/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4837966007307/10000000000000 : ℚ),(1209491501827/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(586891450679/10000000000000 : ℚ),(14672286267/250000000000 : ℚ)⟩, ⟨(1219575957473/10000000000000 : ℚ),(609787978737/5000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1440563152107/5000000000000 : ℚ),(576225260843/2000000000000 : ℚ)⟩, ⟨(3202430831409/10000000000000 : ℚ),(320243083141/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 1 (3/8 : ℚ)
    (.split 0 (7/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-140687359184613/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (309816594422883/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1103661309863639/3490000000000000 : ℚ), (-860982493141081/1340000000000000 : ℚ), (-1710492884849699/1320000000000000 : ℚ)]
            pairSlope := ![(331605771651/340820312500 : ℚ), (3954213965224653/2680000000000000 : ℚ), (2353378956119/1031250000000 : ℚ)]
            pairLower := ![(841/1952 : ℚ), (94/149 : ℚ), (1093/1280 : ℚ)]
            pairUpper := ![(37/56 : ℚ), (10/13 : ℚ), (245/256 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1034465876357/2500000000000 : ℚ),(4137863505429/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1434336085291/2500000000000 : ℚ),(1147468868233/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(257391203967/2500000000000 : ℚ),(1029564815869/10000000000000 : ℚ)⟩, ⟨(720746079429/2500000000000 : ℚ),(2882984317717/10000000000000 : ℚ)⟩, ⟨(6528411471123/10000000000000 : ℚ),(1632102867781/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(984879152157/2000000000000 : ℚ),(2462197880393/5000000000000 : ℚ)⟩, ⟨(4440895213621/5000000000000 : ℚ),(8881790427243/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-11398230997851/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (124175769230909/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-551212153246621/1745000000000000 : ℚ), (-13604291265381/20937500000000 : ℚ), (-53093996686291/40000000000000 : ℚ)]
            pairSlope := ![(26237413385449/27265625000000 : ℚ), (989263535272727/670000000000000 : ℚ), (72280185883/31250000000 : ℚ)]
            pairLower := ![(841/1952 : ℚ), (94/149 : ℚ), (1093/1280 : ℚ)]
            pairUpper := ![(37/56 : ℚ), (10/13 : ℚ), (245/256 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(814159356989/2000000000000 : ℚ),(2035398392473/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5644353146859/10000000000000 : ℚ),(282217657343/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(197423795693/2000000000000 : ℚ),(493559489233/5000000000000 : ℚ)⟩, ⟨(2817340635309/10000000000000 : ℚ),(281734063531/1000000000000 : ℚ)⟩, ⟨(1619265405239/2500000000000 : ℚ),(6477061620957/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(1772461551019/2000000000000 : ℚ),(1107788469387/1250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-160141424617231/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (336140210153889/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12768729249165833/30645000000000000 : ℚ), (-860982493141081/1340000000000000 : ℚ), (-50974457743/33203125000 : ℚ)]
            pairSlope := ![(274781821360361/239414062500000 : ℚ), (3954213965224653/2680000000000000 : ℚ), (84177582743/33203125000 : ℚ)]
            pairLower := ![(1913/3904 : ℚ), (94/149 : ℚ), (2373/2560 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (10/13 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(942008380101/2000000000000 : ℚ),(2355020950253/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6224818706553/10000000000000 : ℚ),(3112409353277/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1457316676833/10000000000000 : ℚ),(728658338417/5000000000000 : ℚ)⟩, ⟨(720746079429/2500000000000 : ℚ),(2882984317717/10000000000000 : ℚ)⟩, ⟨(8148093179653/10000000000000 : ℚ),(4074046589827/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(984879152157/2000000000000 : ℚ),(2462197880393/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-13005519516197/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (135049907609639/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-25633561729411729/61290000000000000 : ℚ), (-13604291265381/20937500000000 : ℚ), (-1152282116283/730468750000 : ℚ)]
            pairSlope := ![(1092212521256507/957656250000000 : ℚ), (989263535272727/670000000000000 : ℚ), (1882750866283/730468750000 : ℚ)]
            pairLower := ![(1913/3904 : ℚ), (94/149 : ℚ), (2373/2560 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (10/13 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58060354983/125000000000 : ℚ),(4644828398641/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3069316082037/5000000000000 : ℚ),(245545286563/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1406255366637/10000000000000 : ℚ),(703127683319/5000000000000 : ℚ)⟩, ⟨(2817340635309/10000000000000 : ℚ),(281734063531/1000000000000 : ℚ)⟩, ⟨(2029312283429/2500000000000 : ℚ),(8117249133717/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(4860218353993/10000000000000 : ℚ),(2430109176997/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-127155529405409/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (290704296939417/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-42420544414971499/145870000000000000 : ℚ), (-12388803094390551/23390000000000000 : ℚ), (-14165798979197/10312500000000 : ℚ)]
            pairSlope := ![(131240036198221/142451171875000 : ℚ), (380627365925769/292375000000000 : ℚ), (24478298979197/10312500000000 : ℚ)]
            pairLower := ![(215/512 : ℚ), (183/304 : ℚ), (191/224 : ℚ)]
            pairUpper := ![(167/262 : ℚ), (221/316 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1869934255961/5000000000000 : ℚ),(3739868511923/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1076682581257/2000000000000 : ℚ),(2691706453143/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(60039209357/625000000000 : ℚ),(960627349713/10000000000000 : ℚ)⟩, ⟨(101605977389/400000000000 : ℚ),(1270074717363/5000000000000 : ℚ)⟩, ⟨(1625775036457/2500000000000 : ℚ),(6503100145829/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1482146012247/5000000000000 : ℚ),(592858404899/2000000000000 : ℚ)⟩, ⟨(380806204607/1000000000000 : ℚ),(3808062046071/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-51413160407767/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (23259495999509/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-42305222664975933/145870000000000000 : ℚ), (-624116507130553/1169500000000000 : ℚ), (-14527103164019/10312500000000 : ℚ)]
            pairSlope := ![(129588284037763/142451171875000 : ℚ), (379477990095709/292375000000000 : ℚ), (24839603164019/10312500000000 : ℚ)]
            pairLower := ![(215/512 : ℚ), (183/304 : ℚ), (191/224 : ℚ)]
            pairUpper := ![(167/262 : ℚ), (221/316 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3672368600553/10000000000000 : ℚ),(1836184300277/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5286249090797/10000000000000 : ℚ),(2643124545399/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(91984228911/1000000000000 : ℚ),(919842289111/10000000000000 : ℚ)⟩, ⟨(1238249456897/5000000000000 : ℚ),(495299782759/2000000000000 : ℚ)⟩, ⟨(3225742631141/5000000000000 : ℚ),(6451485262283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(362286171707/1250000000000 : ℚ),(2898289373657/10000000000000 : ℚ)⟩, ⟨(3740582824839/10000000000000 : ℚ),(93514570621/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-150460159588919/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (323198049301317/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-961226675764923/2343125000000000 : ℚ), (-297702937740081/458000000000000 : ℚ), (-12617987707147/8906250000000 : ℚ)]
            pairSlope := ![(144648650476587/128139648437500 : ℚ), (105852272637357/71562500000000 : ℚ), (21524237707147/8906250000000 : ℚ)]
            pairLower := ![(511/1024 : ℚ), (21/32 : ℚ), (391/448 : ℚ)]
            pairUpper := ![(91/131 : ℚ), (59/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4425298811437/10000000000000 : ℚ),(2212649405719/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1197029812227/2000000000000 : ℚ),(374071816321/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(306165705913/2000000000000 : ℚ),(765414264783/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(3462554449489/5000000000000 : ℚ),(6925108898979/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3739204872719/10000000000000 : ℚ),(46740060909/125000000000 : ℚ)⟩, ⟨(454681500923/1000000000000 : ℚ),(4546815009231/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-61025875441031/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (25940063151211/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-15430211136496019/37490000000000000 : ℚ), (-1505399452403433/2290000000000000 : ℚ), (-323667772783/222656250000 : ℚ)]
            pairSlope := ![(28730481401389/25627929687500 : ℚ), (52963752834451/35781250000000 : ℚ), (546324022783/222656250000 : ℚ)]
            pairLower := ![(511/1024 : ℚ), (21/32 : ℚ), (391/448 : ℚ)]
            pairUpper := ![(91/131 : ℚ), (59/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4358991102929/10000000000000 : ℚ),(435899110293/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2947734449001/5000000000000 : ℚ),(5895468898003/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(739269176649/5000000000000 : ℚ),(1478538353299/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(6878148441239/10000000000000 : ℚ),(171953711031/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(458963109061/1250000000000 : ℚ),(3671704872489/10000000000000 : ℚ)⟩, ⟨(2240466916229/5000000000000 : ℚ),(4480933832459/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (7/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-135186209042213/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (302132746112409/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-167004464553099/488125000000000 : ℚ), (-136525727369329/230000000000000 : ℚ), (-374138739994631/305000000000000 : ℚ)]
            pairSlope := ![(498038327383/488125000000 : ℚ), (40417509806919/28750000000000 : ℚ), (1314710318917/595703125000 : ℚ)]
            pairLower := ![(1871/4192 : ℚ), (17/28 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(23/34 : ℚ), (55/73 : ℚ), (485/512 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(994016242957/2500000000000 : ℚ),(3976064971829/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5595050853933/10000000000000 : ℚ),(2797525426967/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(226512295967/2000000000000 : ℚ),(283140369959/2500000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(696148796867/2000000000000 : ℚ),(217546499021/625000000000 : ℚ)⟩, ⟨(72749090019/156250000000 : ℚ),(4655941761217/10000000000000 : ℚ)⟩, ⟨(8639205399347/10000000000000 : ℚ),(2159801349837/2500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-54722254286277/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (121006636862287/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3508077983170697/10250625000000000 : ℚ), (-358451466382067/598000000000000 : ℚ), (-2510570965059/2000000000000 : ℚ)]
            pairSlope := ![(1294772647249799/1281328125000000 : ℚ), (525071641779461/373750000000000 : ℚ), (21823391883/9765625000 : ℚ)]
            pairLower := ![(1871/4192 : ℚ), (17/28 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(23/34 : ℚ), (55/73 : ℚ), (485/512 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1954366224509/5000000000000 : ℚ),(3908732449019/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2750150837779/5000000000000 : ℚ),(5500301675559/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1087788372283/10000000000000 : ℚ),(271947093071/2500000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3413379117231/10000000000000 : ℚ),(213336194827/625000000000 : ℚ)⟩, ⟨(2295247563877/5000000000000 : ℚ),(918099025551/2000000000000 : ℚ)⟩, ⟨(4307917650607/5000000000000 : ℚ),(1723167060243/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-158134850710049/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (333482121556209/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-145836381188584623/316490000000000000 : ℚ), (-136525727369329/230000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
            pairSlope := ![(6031022480294523/4945156250000000 : ℚ), (40417509806919/28750000000000 : ℚ), (2154241993759/859375000000 : ℚ)]
            pairLower := ![(4303/8384 : ℚ), (17/28 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(25/34 : ℚ), (55/73 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2325512510441/5000000000000 : ℚ),(4651025020883/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6175594843633/10000000000000 : ℚ),(3087797421817/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1651445349623/10000000000000 : ℚ),(206430668703/1250000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(272473935617/625000000000 : ℚ),(4359582969873/10000000000000 : ℚ)⟩, ⟨(72749090019/156250000000 : ℚ),(4655941761217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-64197808883639/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (133950694833791/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-146647767936712483/316490000000000000 : ℚ), (-358451466382067/598000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
            pairSlope := ![(6003531946346681/4945156250000000 : ℚ), (525071641779461/373750000000000 : ℚ), (1094706239007/429687500000 : ℚ)]
            pairLower := ![(4303/8384 : ℚ), (17/28 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(25/34 : ℚ), (55/73 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4585557777401/10000000000000 : ℚ),(2292778888701/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(608866794699/1000000000000 : ℚ),(6088667946991/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1597276897529/10000000000000 : ℚ),(159727689753/1000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1073267579383/2500000000000 : ℚ),(4293070317533/10000000000000 : ℚ)⟩, ⟨(2295247563877/5000000000000 : ℚ),(918099025551/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-172240119055033/200000000000000 : ℚ), (-17/10 : ℚ), (-125229505606413/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (351913598258337/200000000000000 : ℚ), (27/10 : ℚ), (287924020505667/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14357236499821/45000000000000 : ℚ), (-17457752308382357/32545000000000000 : ℚ), (-232938265278849/190000000000000 : ℚ)]
            pairSlope := ![(10993761258053/11250000000000 : ℚ), (335885035059783/254257812500000 : ℚ), (1309902549991/593750000000 : ℚ)]
            pairLower := ![(59/136 : ℚ), (167/288 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(37/56 : ℚ), (109/149 : ℚ), (303/320 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(460402594141/1250000000000 : ℚ),(3683220753129/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1303383697253/2000000000000 : ℚ),(3258459243133/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(266596315283/500000000000 : ℚ),(5331926305661/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(2296015180501/10000000000000 : ℚ),(1148007590251/5000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(859960721481/2000000000000 : ℚ),(2149901803703/5000000000000 : ℚ)⟩, ⟨(1725917972299/2000000000000 : ℚ),(1078698732687/1250000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-70034831999689/80000000000000 : ℚ), (-7/4 : ℚ), (-50620096087747/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (141577951838543/80000000000000 : ℚ), (11/4 : ℚ), (115152666653651/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-22948841687879/72000000000000 : ℚ), (-17596838786777223/32545000000000000 : ℚ), (-238366752653229/190000000000000 : ℚ)]
            pairSlope := ![(43497322856953/45000000000000 : ℚ), (2680421954303763/2034062500000000 : ℚ), (41448231249/18554687500 : ℚ)]
            pairLower := ![(59/136 : ℚ), (167/288 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(37/56 : ℚ), (109/149 : ℚ), (303/320 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3615721149123/10000000000000 : ℚ),(903930287281/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(3217680723603/5000000000000 : ℚ),(6435361447207/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(261710606031/500000000000 : ℚ),(5234212120621/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(1117148633573/5000000000000 : ℚ),(2234297267147/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(4233120499289/10000000000000 : ℚ),(423312049929/1000000000000 : ℚ)⟩, ⟨(268939634107/312500000000 : ℚ),(344242731657/400000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-29145421355153/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (12670353238779/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-588115866262943/1395000000000000 : ℚ), (-17457752308382357/32545000000000000 : ℚ), (-1294866993759/859375000000 : ℚ)]
            pairSlope := ![(50334117320081/43593750000000 : ℚ), (335885035059783/254257812500000 : ℚ), (2154241993759/859375000000 : ℚ)]
            pairLower := ![(269/544 : ℚ), (167/288 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (109/149 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1071522843939/2500000000000 : ℚ),(4286091375757/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1466476069303/2500000000000 : ℚ),(5865904277213/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1493530606211/10000000000000 : ℚ),(373382651553/2500000000000 : ℚ)⟩, ⟨(2296015180501/10000000000000 : ℚ),(1148007590251/5000000000000 : ℚ)⟩, ⟨(49035987539/62500000000 : ℚ),(7845758006241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(806277052201/2000000000000 : ℚ),(2015692630503/5000000000000 : ℚ)⟩, ⟨(859960721481/2000000000000 : ℚ),(2149901803703/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-59071198714973/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (127041020929867/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1180869848076599/2790000000000000 : ℚ), (-17596838786777223/32545000000000000 : ℚ), (-665018739007/429687500000 : ℚ)]
            pairSlope := ![(25012554793877/21796875000000 : ℚ), (2680421954303763/2034062500000000 : ℚ), (1094706239007/429687500000 : ℚ)]
            pairLower := ![(269/544 : ℚ), (167/288 : ℚ), (117/128 : ℚ)]
            pairUpper := ![(5/7 : ℚ), (109/149 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2109685668391/5000000000000 : ℚ),(4219371336783/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(180455995639/312500000000 : ℚ),(5774591860449/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(720927845341/5000000000000 : ℚ),(1441855690683/10000000000000 : ℚ)⟩, ⟨(1117148633573/5000000000000 : ℚ),(2234297267147/10000000000000 : ℚ)⟩, ⟨(1562117504397/2000000000000 : ℚ),(3905293760993/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1982065061839/5000000000000 : ℚ),(3964130123679/10000000000000 : ℚ)⟩, ⟨(4233120499289/10000000000000 : ℚ),(423312049929/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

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
      (∀ i, u i ∈ Set.Icc ((![1/4,1/4,1/8,0] : Fin 4 → ℝ) i) ((![1/2,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/4,1/4,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,1/2,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/4,1/4,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,1/2,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart022
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,0,-5/8,1/2] : Fin 4 → ℝ) i) ((![3/4,1,-1/4,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![1/4,1/4,1/8,0] : Fin 4 → ℝ) i) ((![1/2,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart008.checkedPacket, HlawkaHalfFarEta12CoverPart022.checkedPacket⟩

#print axioms solution
