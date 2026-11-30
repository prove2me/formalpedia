-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_016
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:11:18.211701+00:00
-- url     : https://prove2.me/submissions/4dc5a958-3456-40a0-83f5-ecacac65273f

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
namespace HlawkaHalfFarEta12CoverPart036
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 2 (1/8 : ℚ)) 1 (1/4 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (3/4 : ℚ)) 1 (1/2 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (5/16 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 2 (5/16 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 0 (5/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 0 (5/8 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 3 (1/2 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 3 (1/2 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 1 (3/8 : ℚ)
    (.split 0 (9/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-56783909188549/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (174989441440521/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-5227138073223/140000000000000 : ℚ), (-4988151060583/15869140625000 : ℚ), (-11270317138023387/14900000000000000 : ℚ)]
          pairSlope := ![(5737390490471/17500000000000 : ℚ), (24157022332179/25390625000000 : ℚ), (387081380528843/232812500000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (71/155 : ℚ), (517/832 : ℚ)]
          pairUpper := ![(59/136 : ℚ), (199/320 : ℚ), (393/448 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(417528744033/2500000000000 : ℚ),(1670114976133/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3240545211861/10000000000000 : ℚ),(1620272605931/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(242958418611/2000000000000 : ℚ),(9490563227/78125000000 : ℚ)⟩, ⟨(2767524570939/10000000000000 : ℚ),(138376228547/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(52446363801/500000000000 : ℚ),(1048927276021/10000000000000 : ℚ)⟩, ⟨(2773309662873/10000000000000 : ℚ),(1386654831437/5000000000000 : ℚ)⟩, ⟨(1755291528803/2500000000000 : ℚ),(7021166115213/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-904775457657/3200000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (68967928233347/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-5054836857751/140000000000000 : ℚ), (-101979961392949/325000000000000 : ℚ), (-2859211382254927/3725000000000000 : ℚ)]
          pairSlope := ![(1102940416969/3500000000000 : ℚ), (954758924721/1015625000000 : ℚ), (194415581220861/116406250000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (71/155 : ℚ), (517/832 : ℚ)]
          pairUpper := ![(59/136 : ℚ), (199/320 : ℚ), (393/448 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16156704601/100000000000 : ℚ),(1615670460101/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(783726457197/2500000000000 : ℚ),(3134905828789/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(1168283623573/10000000000000 : ℚ),(584141811787/5000000000000 : ℚ)⟩, ⟨(270246355731/1000000000000 : ℚ),(2702463557311/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(40241209483/400000000000 : ℚ),(251507559269/2500000000000 : ℚ)⟩, ⟨(2708217373123/10000000000000 : ℚ),(677054343281/2500000000000 : ℚ)⟩, ⟨(1743833368563/2500000000000 : ℚ),(6975333474253/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-31445379971839/200000000000000 : ℚ), (-17/10 : ℚ), (-49944221698741/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (120616241046111/200000000000000 : ℚ), (27/10 : ℚ), (161404732944783/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-20015082054911/558750000000000 : ℚ), (-119428799401113/449375000000000 : ℚ), (-3194465042315743/4280000000000000 : ℚ)]
          pairSlope := ![(22051535898749/69843750000000 : ℚ), (3089302296518763/3595000000000000 : ℚ), (55157455957461/33437500000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (67/158 : ℚ), (79/128 : ℚ)]
          pairUpper := ![(635/1504 : ℚ), (16/27 : ℚ), (1455/1664 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(924864116817/10000000000000 : ℚ),(462432058409/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73447384851/500000000000 : ℚ),(1468947697021/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1116817046723/5000000000000 : ℚ),(2233634093447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1494488268007/5000000000000 : ℚ),(597795307203/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(61646418443/625000000000 : ℚ),(986342695089/10000000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(194961966193/2000000000000 : ℚ),(487404915483/5000000000000 : ℚ)⟩, ⟨(2434679449199/10000000000000 : ℚ),(6086698623/25000000000 : ℚ)⟩, ⟨(6960110148813/10000000000000 : ℚ),(3480055074407/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-495586253961/3200000000000 : ℚ), (-7/4 : ℚ), (-3969525127111/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (47020582585977/80000000000000 : ℚ), (11/4 : ℚ), (63462821704271/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-154672914946429/4470000000000000 : ℚ), (-475455847840531/1797500000000000 : ℚ), (-3240910160504441/4280000000000000 : ℚ)]
          pairSlope := ![(330772958393/1091308593750 : ℚ), (3043535869628217/3595000000000000 : ℚ), (11078882134151/6687500000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (67/158 : ℚ), (79/128 : ℚ)]
          pairUpper := ![(635/1504 : ℚ), (16/27 : ℚ), (1455/1664 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1769950907/20000000000 : ℚ),(884975453501/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(283537509079/2000000000000 : ℚ),(354421886349/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(2137299208453/10000000000000 : ℚ),(1068649604227/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(288467371383/1000000000000 : ℚ),(2884673713831/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(472464000171/5000000000000 : ℚ),(944928000343/10000000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(233418999663/2500000000000 : ℚ),(933675998653/10000000000000 : ℚ)⟩, ⟨(2371808389291/10000000000000 : ℚ),(592952097323/2500000000000 : ℚ)⟩, ⟨(6913557771277/10000000000000 : ℚ),(3456778885639/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-41586924650773/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (5753111512617/8000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-11150778461/366250000000 : ℚ), (-2530334443041/10000000000000 : ℚ), (-10917404986483/19400000000000 : ℚ)]
          pairSlope := ![(6242817615561/22890625000000 : ℚ), (32113064559191/38125000000000 : ℚ), (5215520209361/3789062500000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (61/152 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(437/1152 : ℚ), (183/304 : ℚ), (349/448 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(305786210667/2500000000000 : ℚ),(1223144842669/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2663477552137/10000000000000 : ℚ),(1331738776069/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9126162537/125000000000 : ℚ),(730093002961/10000000000000 : ℚ)⟩, ⟨(101605977389/400000000000 : ℚ),(1270074717363/5000000000000 : ℚ)⟩, ⟨(5095396858613/10000000000000 : ℚ),(2547698429307/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-16470522115849/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (56360282862521/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-85805130433871/2930000000000000 : ℚ), (-1258411548437/5000000000000 : ℚ), (-275435294524853/485000000000000 : ℚ)]
          pairSlope := ![(2982170396457/11445312500000 : ℚ), (31624372734237/38125000000000 : ℚ), (4167872890153/3031250000000 : ℚ)]
          pairLower := ![(1/8 : ℚ), (61/152 : ℚ), (9/16 : ℚ)]
          pairUpper := ![(437/1152 : ℚ), (183/304 : ℚ), (349/448 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(147058233177/1250000000000 : ℚ),(1176465865417/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(512366207841/2000000000000 : ℚ),(1280915519603/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(347776024383/5000000000000 : ℚ),(695552048767/10000000000000 : ℚ)⟩, ⟨(1238249456897/5000000000000 : ℚ),(495299782759/2000000000000 : ℚ)⟩, ⟨(1258042735629/2500000000000 : ℚ),(5032170942517/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-54207069616259/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (169946654656113/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6885561305182251/108590000000000000 : ℚ), (-2530334443041/10000000000000 : ℚ), (-72448576344677/90000000000000 : ℚ)]
          pairSlope := ![(83929393282527/212089843750000 : ℚ), (32113064559191/38125000000000 : ℚ), (2400092522513/1406250000000 : ℚ)]
          pairLower := ![(439/2336 : ℚ), (61/152 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(257/576 : ℚ), (183/304 : ℚ), (191/224 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1594325576947/10000000000000 : ℚ),(398581394237/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3147160271409/10000000000000 : ℚ),(314716027141/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(54795834487/5000000000000 : ℚ),(4383666759/400000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(565781486131/5000000000000 : ℚ),(1131562972263/10000000000000 : ℚ)⟩, ⟨(101605977389/400000000000 : ℚ),(1270074717363/5000000000000 : ℚ)⟩, ⟨(1625775036457/2500000000000 : ℚ),(6503100145829/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-21574361756007/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (13384570647547/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6696804101867751/108590000000000000 : ℚ), (-1258411548437/5000000000000 : ℚ), (-662201432739079/810000000000000 : ℚ)]
          pairSlope := ![(161951770494117/424179687500000 : ℚ), (31624372734237/38125000000000 : ℚ), (21710476892377/12656250000000 : ℚ)]
          pairLower := ![(439/2336 : ℚ), (61/152 : ℚ), (43/64 : ℚ)]
          pairUpper := ![(257/576 : ℚ), (183/304 : ℚ), (191/224 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1541025839713/10000000000000 : ℚ),(770512919857/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1520973937221/5000000000000 : ℚ),(3041947874443/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(50401925641/5000000000000 : ℚ),(100803851283/10000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(543405793203/5000000000000 : ℚ),(1086811586407/10000000000000 : ℚ)⟩, ⟨(1238249456897/5000000000000 : ℚ),(495299782759/2000000000000 : ℚ)⟩, ⟨(3225742631141/5000000000000 : ℚ),(6451485262283/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001Data : CertificateTree :=
  (.split 1 (3/8 : ℚ)
    (.split 0 (9/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-189091717144381/200000000000000 : ℚ), (-17/10 : ℚ), (-17034148670221/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (373215862050687/200000000000000 : ℚ), (27/10 : ℚ), (225874747576359/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6893397642516989/55780000000000000 : ℚ), (-4988151060583/15869140625000 : ℚ), (-15811852800511/12304687500000 : ℚ)]
          pairSlope := ![(2057972134186997/3486250000000000 : ℚ), (24157022332179/25390625000000 : ℚ), (28116540300511/12304687500000 : ℚ)]
          pairLower := ![(267/1072 : ℚ), (71/155 : ℚ), (1349/1664 : ℚ)]
          pairUpper := ![(151/272 : ℚ), (199/320 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8689876707/15625000000 : ℚ),(5561521092481/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1252510931633/5000000000000 : ℚ),(2505021863267/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(691140485279/1000000000000 : ℚ),(6911404852791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2091432847929/5000000000000 : ℚ),(4182865695859/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(46890458667/2000000000000 : ℚ),(29306536667/1250000000000 : ℚ)⟩, ⟨(242958418611/2000000000000 : ℚ),(9490563227/78125000000 : ℚ)⟩, ⟨(1134875683061/2000000000000 : ℚ),(2837189207653/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1020637970279/5000000000000 : ℚ),(2041275940559/10000000000000 : ℚ)⟩, ⟨(2773309662873/10000000000000 : ℚ),(1386654831437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-77019906503579/80000000000000 : ℚ), (-7/4 : ℚ), (-34182705732823/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (150407806320409/80000000000000 : ℚ), (11/4 : ℚ), (89694018373861/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-6783983014278981/55780000000000000 : ℚ), (-101979961392949/325000000000000 : ℚ), (-8098424466113/6152343750000 : ℚ)]
          pairSlope := ![(2008482357416653/3486250000000000 : ℚ), (954758924721/1015625000000 : ℚ), (14250768216113/6152343750000 : ℚ)]
          pairLower := ![(267/1072 : ℚ), (71/155 : ℚ), (1349/1664 : ℚ)]
          pairUpper := ![(151/272 : ℚ), (199/320 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(5501421893111/10000000000000 : ℚ),(687677736639/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2441621838057/10000000000000 : ℚ),(1220810919029/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(6836718469109/10000000000000 : ℚ),(683671846911/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163080033407/400000000000 : ℚ),(509625104397/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(218710840223/10000000000000 : ℚ),(6834713757/312500000000 : ℚ)⟩, ⟨(1168283623573/10000000000000 : ℚ),(584141811787/5000000000000 : ℚ)⟩, ⟨(1123029648239/2000000000000 : ℚ),(1403787060299/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(39641685767/200000000000 : ℚ),(1982084288351/10000000000000 : ℚ)⟩, ⟨(2708217373123/10000000000000 : ℚ),(677054343281/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-67817644991117/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (195689379276837/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-280242758591347/3002500000000000 : ℚ), (-119428799401113/449375000000000 : ℚ), (-5012409434512583/4280000000000000 : ℚ)]
            pairSlope := ![(18008144739733/37531250000000 : ℚ), (3089302296518763/3595000000000000 : ℚ), (35865062092041/16718750000000 : ℚ)]
            pairLower := ![(19/80 : ℚ), (67/158 : ℚ), (207/256 : ℚ)]
            pairUpper := ![(1435/3008 : ℚ), (16/27 : ℚ), (3119/3328 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(249329577173/1250000000000 : ℚ),(398927323477/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(724775478803/2000000000000 : ℚ),(113246168563/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(206201470319/10000000000000 : ℚ),(2577518379/125000000000 : ℚ)⟩, ⟨(61646418443/625000000000 : ℚ),(986342695089/10000000000000 : ℚ)⟩, ⟨(5634715931167/10000000000000 : ℚ),(176084872849/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(42364297423/312500000000 : ℚ),(1355657517537/10000000000000 : ℚ)⟩, ⟨(2434679449199/10000000000000 : ℚ),(6086698623/25000000000 : ℚ)⟩, ⟨(2098391715331/2500000000000 : ℚ),(335742674453/400000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-27103559964177/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (77380350267407/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-328960547568799/3603000000000000 : ℚ), (-475455847840531/1797500000000000 : ℚ), (-2562492846156821/2140000000000000 : ℚ)]
            pairSlope := ![(26190928406783/56296875000000 : ℚ), (3043535869628217/3595000000000000 : ℚ), (18142900529949/8359375000000 : ℚ)]
            pairLower := ![(19/80 : ℚ), (67/158 : ℚ), (207/256 : ℚ)]
            pairUpper := ![(1435/3008 : ℚ), (16/27 : ℚ), (3119/3328 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(483992142217/2500000000000 : ℚ),(1935968568869/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1758644324259/5000000000000 : ℚ),(3517288648519/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(191899983941/10000000000000 : ℚ),(95949991971/5000000000000 : ℚ)⟩, ⟨(472464000171/5000000000000 : ℚ),(944928000343/10000000000000 : ℚ)⟩, ⟨(1393793882643/2500000000000 : ℚ),(5575175530573/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1306407575719/10000000000000 : ℚ),(32660189393/250000000000 : ℚ)⟩, ⟨(2371808389291/10000000000000 : ℚ),(592952097323/2500000000000 : ℚ)⟩, ⟨(4183195498359/5000000000000 : ℚ),(8366390996719/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-81700755106551/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (220036039517781/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2553426655571389/17910000000000000 : ℚ), (-119428799401113/449375000000000 : ℚ), (-1421480557977/957031250000 : ℚ)]
            pairSlope := ![(17069265863069/27984375000000 : ℚ), (3089302296518763/3595000000000000 : ℚ), (2378511807977/957031250000 : ℚ)]
            pairLower := ![(47/160 : ℚ), (67/158 : ℚ), (463/512 : ℚ)]
            pairUpper := ![(25/47 : ℚ), (16/27 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(480592677097/2000000000000 : ℚ),(1201481692743/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4074741472551/10000000000000 : ℚ),(509342684069/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22878117207/625000000000 : ℚ),(366049875313/10000000000000 : ℚ)⟩, ⟨(61646418443/625000000000 : ℚ),(986342695089/10000000000000 : ℚ)⟩, ⟨(3810744096011/5000000000000 : ℚ),(7621488192023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(90937667651/500000000000 : ℚ),(1818753353021/10000000000000 : ℚ)⟩, ⟨(2434679449199/10000000000000 : ℚ),(6086698623/25000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-32764801694531/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (87308212150577/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-279509899770311/1990000000000000 : ℚ), (-475455847840531/1797500000000000 : ℚ), (-1459719468777/957031250000 : ℚ)]
            pairSlope := ![(462800447457/777343750000 : ℚ), (3043535869628217/3595000000000000 : ℚ), (2416750718777/957031250000 : ℚ)]
            pairLower := ![(47/160 : ℚ), (67/158 : ℚ), (463/512 : ℚ)]
            pairUpper := ![(25/47 : ℚ), (16/27 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2340342978179/10000000000000 : ℚ),(117017148909/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3968555097753/10000000000000 : ℚ),(1984277548877/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(172150846023/5000000000000 : ℚ),(344301692047/10000000000000 : ℚ)⟩, ⟨(472464000171/5000000000000 : ℚ),(944928000343/10000000000000 : ℚ)⟩, ⟨(3791624640611/5000000000000 : ℚ),(7583249281223/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(176224348851/1000000000000 : ℚ),(1762243488511/10000000000000 : ℚ)⟩, ⟨(2371808389291/10000000000000 : ℚ),(592952097323/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (3/4 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-69001764475183/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (197833799207529/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-8162162642643359/73490000000000000 : ℚ), (-2530334443041/10000000000000 : ℚ), (-11011501996617/10000000000000 : ℚ)]
          pairSlope := ![(308903729820969/574140625000000 : ℚ), (32113064559191/38125000000000 : ℚ), (403660372591/195312500000 : ℚ)]
          pairLower := ![(293/1168 : ℚ), (61/152 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(197/384 : ℚ), (183/304 : ℚ), (415/448 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2029463661033/10000000000000 : ℚ),(1014731830517/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3663588874213/10000000000000 : ℚ),(1831794437107/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(59756741569/2500000000000 : ℚ),(239026966277/10000000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1649546280527/10000000000000 : ℚ),(103096642533/625000000000 : ℚ)⟩, ⟨(101605977389/400000000000 : ℚ),(1270074717363/5000000000000 : ℚ)⟩, ⟨(4066766408849/5000000000000 : ℚ),(8133532817699/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-27585638615371/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (78253386227621/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-500693518740807/4593125000000000 : ℚ), (-1258411548437/5000000000000 : ℚ), (-9137733957997/8125000000000 : ℚ)]
          pairSlope := ![(300544201669551/574140625000000 : ℚ), (31624372734237/38125000000000 : ℚ), (21213873197951/10156250000000 : ℚ)]
          pairLower := ![(293/1168 : ℚ), (61/152 : ℚ), (25/32 : ℚ)]
          pairUpper := ![(197/384 : ℚ), (183/304 : ℚ), (415/448 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1970402758239/10000000000000 : ℚ),(12315017239/62500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(711394420251/2000000000000 : ℚ),(444621512657/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(223058171783/10000000000000 : ℚ),(27882271473/1250000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(398851531153/2500000000000 : ℚ),(1595406124613/10000000000000 : ℚ)⟩, ⟨(1238249456897/5000000000000 : ℚ),(495299782759/2000000000000 : ℚ)⟩, ⟨(4051237758979/5000000000000 : ℚ),(8102475517959/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-3444458533549/8000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (227442357563733/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-9814158233479847/55940000000000000 : ℚ), (-2530334443041/10000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
          pairSlope := ![(244218687878889/349625000000000 : ℚ), (32113064559191/38125000000000 : ℚ), (1342821273109/546875000000 : ℚ)]
          pairLower := ![(733/2336 : ℚ), (61/152 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(167/288 : ℚ), (183/304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(633172524549/2500000000000 : ℚ),(2532690098197/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4211895510439/10000000000000 : ℚ),(105297387761/250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(54678183827/1250000000000 : ℚ),(437425470617/10000000000000 : ℚ)⟩, ⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2296015180501/10000000000000 : ℚ),(1148007590251/5000000000000 : ℚ)⟩, ⟨(101605977389/400000000000 : ℚ),(1270074717363/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-34567288263729/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (90334884288033/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1941452272811161/11188000000000000 : ℚ), (-1258411548437/5000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
          pairSlope := ![(1196726242444821/1748125000000000 : ℚ), (31624372734237/38125000000000 : ℚ), (545576375371/218750000000 : ℚ)]
          pairLower := ![(733/2336 : ℚ), (61/152 : ℚ), (57/64 : ℚ)]
          pairUpper := ![(167/288 : ℚ), (183/304 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(617273004709/2500000000000 : ℚ),(2469092018837/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4106131104001/10000000000000 : ℚ),(2053065552001/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(412796137093/10000000000000 : ℚ),(206398068547/5000000000000 : ℚ)⟩, ⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1117148633573/5000000000000 : ℚ),(2234297267147/10000000000000 : ℚ)⟩, ⟨(1238249456897/5000000000000 : ℚ),(495299782759/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
  )
private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell001Data) reserveBounds (by decide +kernel)

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 3 cell000Proof cell001Proof

private def cell01Data : CertificateTree :=
  (.split 3 (1/2 : ℚ)
    (.split 0 (11/16 : ℚ)
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-36982314039873/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (133584220344717/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2260635949/78125000000 : ℚ), (-5143706318394181/24590000000000000 : ℚ), (-369350152811783/625000000000000 : ℚ)]
            pairSlope := ![(20363000169/78125000000 : ℚ), (1150535380236801/1536875000000000 : ℚ), (435367949279/305175781250 : ℚ)]
            pairLower := ![(1/8 : ℚ), (29/78 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(223/608 : ℚ), (185/328 : ℚ), (413/512 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(543857559409/5000000000000 : ℚ),(1087715118819/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(494756371647/2000000000000 : ℚ),(618445464559/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(86442870509/1250000000000 : ℚ),(691542964073/10000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(666627869619/10000000000000 : ℚ),(33331393481/500000000000 : ℚ)⟩, ⟨(213061160727/1000000000000 : ℚ),(2130611607271/10000000000000 : ℚ)⟩, ⟨(5598043190353/10000000000000 : ℚ),(2799021595177/5000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-14615069637767/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (52232615023259/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13620195803579/490000000000000 : ℚ), (-5098505187938721/24590000000000000 : ℚ), (-14924868625351/25000000000000 : ℚ)]
            pairSlope := ![(1903715512301/7656250000000 : ℚ), (2258278612610553/3073750000000000 : ℚ), (139324068199/97656250000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (29/78 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(223/608 : ℚ), (185/328 : ℚ), (413/512 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1043933545553/10000000000000 : ℚ),(521966772777/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(296776221723/1250000000000 : ℚ),(474841954757/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(41135270183/625000000000 : ℚ),(658164322929/10000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(317010417947/5000000000000 : ℚ),(126804167179/2000000000000 : ℚ)⟩, ⟨(82818845903/400000000000 : ℚ),(258808893447/1250000000000 : ℚ)⟩, ⟨(692277572887/1250000000000 : ℚ),(5538220583097/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-46665064070987/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (154648729907181/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-106218424587169/1978000000000000 : ℚ), (-5143706318394181/24590000000000000 : ℚ), (-211454713657117/255000000000000 : ℚ)]
            pairSlope := ![(110443126381821/309062500000000 : ℚ), (1150535380236801/1536875000000000 : ℚ), (3472035112481/1992187500000 : ℚ)]
            pairLower := ![(411/2336 : ℚ), (29/78 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(8/19 : ℚ), (185/328 : ℚ), (223/256 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1372501884439/10000000000000 : ℚ),(34312547111/250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2863865368651/10000000000000 : ℚ),(715966342163/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(91726802617/10000000000000 : ℚ),(45863401309/5000000000000 : ℚ)⟩, ⟨(86442870509/1250000000000 : ℚ),(691542964073/10000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(96762758863/1000000000000 : ℚ),(967627588631/10000000000000 : ℚ)⟩, ⟨(213061160727/1000000000000 : ℚ),(2130611607271/10000000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-18521194933651/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (60730002105377/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2832408884592143/54395000000000000 : ℚ), (-5098505187938721/24590000000000000 : ℚ), (-107441020682831/127500000000000 : ℚ)]
            pairSlope := ![(292163217626627/849921875000000 : ℚ), (2258278612610553/3073750000000000 : ℚ), (109123092199/62255859375 : ℚ)]
            pairLower := ![(411/2336 : ℚ), (29/78 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(8/19 : ℚ), (185/328 : ℚ), (223/256 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1322942495259/10000000000000 : ℚ),(66147124763/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2760454641153/10000000000000 : ℚ),(1380227320577/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(84093940729/10000000000000 : ℚ),(8409394073/1000000000000 : ℚ)⟩, ⟨(41135270183/625000000000 : ℚ),(658164322929/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(926669910813/10000000000000 : ℚ),(463334955407/5000000000000 : ℚ)⟩, ⟨(82818845903/400000000000 : ℚ),(258808893447/1250000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (1/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-3042079485039/40000000000000 : ℚ), (-17/10 : ℚ), (-32405609430677/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (76350230212509/200000000000000 : ℚ), (27/10 : ℚ), (122922351505827/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5199686647951/184062500000000 : ℚ), (-899585124130739/5110000000000000 : ℚ), (-178405093262959/305000000000000 : ℚ)]
            pairSlope := ![(2348212760751/9203125000000 : ℚ), (6735943052619/9980468750000 : ℚ), (674765641513/476562500000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (11/32 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(901/2496 : ℚ), (89/166 : ℚ), (205/256 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(447364630151/10000000000000 : ℚ),(55920578769/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(238276539931/2500000000000 : ℚ),(38124246389/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1413893152083/10000000000000 : ℚ),(353473288021/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22763398427/100000000000 : ℚ),(2276339842701/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(638552437321/10000000000000 : ℚ),(319276218661/5000000000000 : ℚ)⟩, ⟨(929033093721/5000000000000 : ℚ),(1858066187443/10000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-5912919044519/80000000000000 : ℚ), (-7/4 : ℚ), (-2555021249877/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (24057/65536 : ℚ), (11/4 : ℚ), (47946287977643/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-159736888736191/5890000000000000 : ℚ), (-444477997054289/2555000000000000 : ℚ), (-180187349796743/305000000000000 : ℚ)]
            pairSlope := ![(4477101894759/18406250000000 : ℚ), (6591081212909/9980468750000 : ℚ), (3373173271937/2382812500000 : ℚ)]
            pairLower := ![(1/8 : ℚ), (11/32 : ℚ), (9/16 : ℚ)]
            pairUpper := ![(901/2496 : ℚ), (89/166 : ℚ), (205/256 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(422351360321/10000000000000 : ℚ),(211175680161/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22812689731/250000000000 : ℚ),(912507589241/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1334838867187/10000000000000 : ℚ),(333709716797/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(136211045391/625000000000 : ℚ),(2179376726257/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4854679509/80000000000 : ℚ),(303417469313/5000000000000 : ℚ)⟩, ⟨(1801047953313/10000000000000 : ℚ),(900523976657/5000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-55701066287911/200000000000000 : ℚ), (-17/10 : ℚ), (-40638710139747/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (172880902641051/200000000000000 : ℚ), (27/10 : ℚ), (141754178576619/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2814286509122903/56530000000000000 : ℚ), (-899585124130739/5110000000000000 : ℚ), (-103008568589179/125000000000000 : ℚ)]
            pairSlope := ![(9405303385179/27602539062500 : ℚ), (6735943052619/9980468750000 : ℚ), (1694469824089/976562500000 : ℚ)]
            pairLower := ![(13/76 : ℚ), (11/32 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(511/1248 : ℚ), (89/166 : ℚ), (111/128 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(65530666221/400000000000 : ℚ),(819133327763/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1195256180579/10000000000000 : ℚ),(59762809029/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(50023409329/156250000000 : ℚ),(3201498197057/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(328134672631/1250000000000 : ℚ),(2625077381049/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4250307549/500000000000 : ℚ),(85006150981/10000000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(224335011649/2500000000000 : ℚ),(897340046597/10000000000000 : ℚ)⟩, ⟨(929033093721/5000000000000 : ℚ),(1858066187443/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-22180135457491/80000000000000 : ℚ), (-7/4 : ℚ), (-3217621638033/16000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (68112607904319/80000000000000 : ℚ), (11/4 : ℚ), (55523998668369/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-170319261709321/3533125000000000 : ℚ), (-444477997054289/2555000000000000 : ℚ), (-52332337535701/62500000000000 : ℚ)]
            pairSlope := ![(14455713654759/44164062500000 : ℚ), (6591081212909/9980468750000 : ℚ), (212993505979/122070312500 : ℚ)]
            pairLower := ![(13/76 : ℚ), (11/32 : ℚ), (43/64 : ℚ)]
            pairUpper := ![(511/1248 : ℚ), (89/166 : ℚ), (111/128 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1584295389819/10000000000000 : ℚ),(79214769491/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(114915058501/1000000000000 : ℚ),(1149150585011/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1548013816007/5000000000000 : ℚ),(619205526403/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2523818121289/10000000000000 : ℚ),(252381812129/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(77822797807/10000000000000 : ℚ),(4863924863/625000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(858158217767/10000000000000 : ℚ),(107269777221/1250000000000 : ℚ)⟩, ⟨(1801047953313/10000000000000 : ℚ),(900523976657/5000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (11/16 : ℚ)
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-57806434160401/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (176966897347017/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4836556975358333/55135000000000000 : ℚ), (-5143706318394181/24590000000000000 : ℚ), (-881842228601183/790000000000000 : ℚ)]
            pairSlope := ![(1609138682565851/3445937500000000 : ℚ), (1150535380236801/1536875000000000 : ℚ), (40234385883/19287109375 : ℚ)]
            pairLower := ![(265/1168 : ℚ), (29/78 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(289/608 : ℚ), (185/328 : ℚ), (479/512 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170018924001/1000000000000 : ℚ),(1700189240011/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(655432953137/2000000000000 : ℚ),(1638582382843/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(182250271571/10000000000000 : ℚ),(45562567893/2500000000000 : ℚ)⟩, ⟨(86442870509/1250000000000 : ℚ),(691542964073/10000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(335601984361/2500000000000 : ℚ),(268481587489/2000000000000 : ℚ)⟩, ⟨(213061160727/1000000000000 : ℚ),(2130611607271/10000000000000 : ℚ)⟩, ⟨(4176831888831/5000000000000 : ℚ),(8353663777663/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-23034312173191/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (69770350875599/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4727245030714693/55135000000000000 : ℚ), (-5098505187938721/24590000000000000 : ℚ), (-450451100114143/395000000000000 : ℚ)]
            pairSlope := ![(1559239719488337/3445937500000000 : ℚ), (2258278612610553/3073750000000000 : ℚ), (1626980067927/771484375000 : ℚ)]
            pairLower := ![(265/1168 : ℚ), (29/78 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(289/608 : ℚ), (185/328 : ℚ), (479/512 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1645308012369/10000000000000 : ℚ),(164530801237/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1585689792627/5000000000000 : ℚ),(634275917051/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(169222589191/10000000000000 : ℚ),(21152823649/1250000000000 : ℚ)⟩, ⟨(41135270183/625000000000 : ℚ),(658164322929/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(646702037021/5000000000000 : ℚ),(1293404074043/10000000000000 : ℚ)⟩, ⟨(82818845903/400000000000 : ℚ),(258808893447/1250000000000 : ℚ)⟩, ⟨(8325882339819/10000000000000 : ℚ),(416294116991/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-70489706448119/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (200509211026701/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-295257128622757/2235000000000000 : ℚ), (-5143706318394181/24590000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
            pairSlope := ![(82254717087857/139687500000000 : ℚ), (1150535380236801/1536875000000000 : ℚ), (1342821273109/546875000000 : ℚ)]
            pairLower := ![(649/2336 : ℚ), (29/78 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(161/304 : ℚ), (185/328 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2073226660237/10000000000000 : ℚ),(1036613330119/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3713133537531/10000000000000 : ℚ),(928283384383/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7872705871/250000000000 : ℚ),(314908234841/10000000000000 : ℚ)⟩, ⟨(86442870509/1250000000000 : ℚ),(691542964073/10000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(359501896023/2000000000000 : ℚ),(449377370029/2500000000000 : ℚ)⟩, ⟨(213061160727/1000000000000 : ℚ),(2130611607271/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-28191626400417/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (79342989511929/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14528666410979507/111750000000000000 : ℚ), (-5098505187938721/24590000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
            pairSlope := ![(1002736182523207/1746093750000000 : ℚ), (2258278612610553/3073750000000000 : ℚ), (545576375371/218750000000 : ℚ)]
            pairLower := ![(649/2336 : ℚ), (29/78 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(161/304 : ℚ), (185/328 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503421900007/2500000000000 : ℚ),(2013687600029/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3606499523269/10000000000000 : ℚ),(360649952327/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(73843558859/2500000000000 : ℚ),(295374235437/10000000000000 : ℚ)⟩, ⟨(41135270183/625000000000 : ℚ),(658164322929/10000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(870640385579/5000000000000 : ℚ),(1741280771159/10000000000000 : ℚ)⟩, ⟨(82818845903/400000000000 : ℚ),(258808893447/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (3/4 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-133340832676709/200000000000000 : ℚ), (-17/10 : ℚ), (-50078313409369/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (299529358290873/200000000000000 : ℚ), (27/10 : ℚ), (32335488755307/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-332730306973003/4230000000000000 : ℚ), (-899585124130739/5110000000000000 : ℚ), (-11130455966977/10000000000000 : ℚ)]
            pairSlope := ![(43308844056881/99140625000000 : ℚ), (6735943052619/9980468750000 : ℚ), (8132684437/3906250000 : ℚ)]
            pairLower := ![(33/152 : ℚ), (11/32 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(381/832 : ℚ), (89/166 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(980447299093/2500000000000 : ℚ),(3921789196373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(736445785431/5000000000000 : ℚ),(1472891570863/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(5546839968349/10000000000000 : ℚ),(110936799367/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1497013368301/5000000000000 : ℚ),(2994026736603/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(80905855513/5000000000000 : ℚ),(161811711027/10000000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(303462102191/2500000000000 : ℚ),(242769681753/2000000000000 : ℚ)⟩, ⟨(929033093721/5000000000000 : ℚ),(1858066187443/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-53961524657681/80000000000000 : ℚ), (-7/4 : ℚ), (-19901901276093/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (119933428126281/80000000000000 : ℚ), (11/4 : ℚ), (63573205522519/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-194743091703899/2538000000000000 : ℚ), (-444477997054289/2555000000000000 : ℚ), (-5685186222917/5000000000000 : ℚ)]
            pairSlope := ![(251308872535513/594843750000000 : ℚ), (6591081212909/9980468750000 : ℚ), (82211473249/39062500000 : ℚ)]
            pairLower := ![(33/152 : ℚ), (11/32 : ℚ), (25/32 : ℚ)]
            pairUpper := ![(381/832 : ℚ), (89/166 : ℚ), (239/256 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(963598654601/2500000000000 : ℚ),(770878923681/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(710782188431/5000000000000 : ℚ),(1421564376863/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1090303892057/2000000000000 : ℚ),(2725759730143/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1444845580057/5000000000000 : ℚ),(577938232023/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(37478610087/2500000000000 : ℚ),(149914440349/10000000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1167359268427/10000000000000 : ℚ),(291839817107/2500000000000 : ℚ)⟩, ⟨(1801047953313/10000000000000 : ℚ),(900523976657/5000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-60791574170563/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (182667077045649/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7447184084001/64375000000000 : ℚ), (-899585124130739/5110000000000000 : ℚ), (-795946273109/546875000000 : ℚ)]
            pairSlope := ![(139813340950413/257500000000000 : ℚ), (6735943052619/9980468750000 : ℚ), (1342821273109/546875000000 : ℚ)]
            pairLower := ![(5/19 : ℚ), (11/32 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(79/156 : ℚ), (89/166 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1787987475603/10000000000000 : ℚ),(446996868901/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3382723648993/10000000000000 : ℚ),(1691361824497/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(279785570577/5000000000000 : ℚ),(111914228231/2000000000000 : ℚ)⟩, ⟨(7314357453781/10000000000000 : ℚ),(3657178726891/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(796391718529/5000000000000 : ℚ),(1592783437059/10000000000000 : ℚ)⟩, ⟨(929033093721/5000000000000 : ℚ),(1858066187443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-24246407821339/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (72084866433371/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-204723247229429/1802500000000000 : ℚ), (-444477997054289/2555000000000000 : ℚ), (-326826375371/218750000000 : ℚ)]
            pairSlope := ![(238057729757991/450625000000000 : ℚ), (6591081212909/9980468750000 : ℚ), (545576375371/218750000000 : ℚ)]
            pairLower := ![(5/19 : ℚ), (11/32 : ℚ), (57/64 : ℚ)]
            pairUpper := ![(79/156 : ℚ), (89/166 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1731886272951/10000000000000 : ℚ),(216485784119/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(81914620947/250000000000 : ℚ),(3276584837881/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(106095616189/2000000000000 : ℚ),(265239040473/5000000000000 : ℚ)⟩, ⟨(909014765393/1250000000000 : ℚ),(1454423624629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1539507665127/10000000000000 : ℚ),(192438458141/1250000000000 : ℚ)⟩, ⟨(1801047953313/10000000000000 : ℚ),(900523976657/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell01Data) reserveBounds (by decide +kernel)

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 0 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (5/8 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 0 (5/8 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (1/2 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (1/2 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 1 (3/8 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-82858382718613/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (221993928529839/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-78614175549289/540000000000000 : ℚ), (-28246907681588881/63690000000000000 : ℚ), (-632238423334491/698000000000000 : ℚ)]
          pairSlope := ![(4079001403969/6750000000000 : ℚ), (116353624470737/99515625000000 : ℚ), (25080697246367/13632812500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (173/316 : ℚ), (179/256 : ℚ)]
          pairUpper := ![(139/272 : ℚ), (431/640 : ℚ), (801/896 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(609252814107/2500000000000 : ℚ),(2437011256429/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2055499338239/5000000000000 : ℚ),(4110998676479/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(196593590891/1000000000000 : ℚ),(1965935908911/10000000000000 : ℚ)⟩, ⟨(3805881634461/10000000000000 : ℚ),(1902940817231/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(408078701367/2500000000000 : ℚ),(1632314805469/10000000000000 : ℚ)⟩, ⟨(3438766598413/10000000000000 : ℚ),(1719383299207/5000000000000 : ℚ)⟩, ⟨(3694419191971/5000000000000 : ℚ),(7388838383943/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-6647541793163/16000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (88108037444779/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2581055146921/18000000000000 : ℚ), (-22164098013461/49757812500000 : ℚ), (-3217557770132577/3490000000000000 : ℚ)]
          pairSlope := ![(3315755189011/5625000000000 : ℚ), (2312893368829/1990312500000 : ℚ), (25264021556011/13632812500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (173/316 : ℚ), (179/256 : ℚ)]
          pairUpper := ![(139/272 : ℚ), (431/640 : ℚ), (801/896 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(474824413797/2000000000000 : ℚ),(1187061034493/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(250306924559/625000000000 : ℚ),(800982158589/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1907599967679/10000000000000 : ℚ),(5961249899/31250000000 : ℚ)⟩, ⟨(3738401399407/10000000000000 : ℚ),(233650087463/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1578433227347/10000000000000 : ℚ),(394608306837/2500000000000 : ℚ)⟩, ⟨(3371456530229/10000000000000 : ℚ),(337145653023/1000000000000 : ℚ)⟩, ⟨(367377366799/500000000000 : ℚ),(7347547335981/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-107313225502397/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (261251672663583/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10263684517829/41250000000000 : ℚ), (-2069309406636233/3660000000000000 : ℚ), (-765035649455817/763750000000000 : ℚ)]
          pairSlope := ![(427307688851/515625000000 : ℚ), (124321317385123/91500000000000 : ℚ), (4660996337459/2386718750000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (385/632 : ℚ), (379/512 : ℚ)]
          pairUpper := ![(10/17 : ℚ), (29/40 : ℚ), (51/56 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49316739661/156250000000 : ℚ),(631254267661/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2418996969107/5000000000000 : ℚ),(967598787643/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2623057786611/10000000000000 : ℚ),(655764446653/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(477329095979/2000000000000 : ℚ),(298330684987/1250000000000 : ℚ)⟩, ⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(7768403988263/10000000000000 : ℚ),(971050498533/1250000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-43254153569561/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (104186980402967/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-244899046177213/990000000000000 : ℚ), (-417509179686383/732000000000000 : ℚ), (-1248082733935311/1222000000000000 : ℚ)]
          pairSlope := ![(25233875171389/30937500000000 : ℚ), (124105325245559/91500000000000 : ℚ), (1469694966509/745849609375 : ℚ)]
          pairLower := ![(13/32 : ℚ), (385/632 : ℚ), (379/512 : ℚ)]
          pairUpper := ![(10/17 : ℚ), (29/40 : ℚ), (51/56 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24137362483/78125000000 : ℚ),(123583295913/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2367885918249/5000000000000 : ℚ),(4735771836499/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1279425626367/5000000000000 : ℚ),(511770250547/2000000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(72629906971/312500000000 : ℚ),(2324157023073/10000000000000 : ℚ)⟩, ⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(3866080692451/5000000000000 : ℚ),(7732161384903/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-76664055468111/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (211394876473773/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-11292508353813/75312500000000 : ℚ), (-1024089762159/2500000000000 : ℚ), (-391039551068079/485000000000000 : ℚ)]
          pairSlope := ![(11640472956909/18828125000000 : ℚ), (304302994691/273437500000 : ℚ), (26027372525217/15156250000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (161/304 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(601/1152 : ℚ), (21/32 : ℚ), (391/448 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90193006433/400000000000 : ℚ),(1127412580413/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3914719934699/10000000000000 : ℚ),(39147199347/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(359501896023/2000000000000 : ℚ),(449377370029/2500000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(431498598571/2500000000000 : ℚ),(345198878857/2000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(3462554449489/5000000000000 : ℚ),(6925108898979/10000000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-30708706011869/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (83780700447697/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-35616044919519/241000000000000 : ℚ), (-45190645238703/110000000000000 : ℚ), (-794404623569049/970000000000000 : ℚ)]
          pairSlope := ![(11363215537431/18828125000000 : ℚ), (13288586312039/12031250000000 : ℚ), (26166483776433/15156250000000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (161/304 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(601/1152 : ℚ), (21/32 : ℚ), (391/448 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1096739500423/5000000000000 : ℚ),(2193479000847/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3808213656713/10000000000000 : ℚ),(1904106828357/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(870640385579/5000000000000 : ℚ),(1741280771159/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(52210818569/312500000000 : ℚ),(1670746194209/10000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(6878148441239/10000000000000 : ℚ),(171953711031/250000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-101056197275043/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (251554363912593/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-139804062993379/550000000000000 : ℚ), (-377404241025793/710000000000000 : ℚ), (-3871111316337/4250000000000 : ℚ)]
          pairSlope := ![(14470892404443/17187500000000 : ℚ), (5801890254677/4437500000000 : ℚ), (3062847254803/1660156250000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (19/32 : ℚ), (45/64 : ℚ)]
          pairUpper := ![(43/72 : ℚ), (27/38 : ℚ), (25/28 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2972241096323/10000000000000 : ℚ),(743060274081/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4658414146529/10000000000000 : ℚ),(465841414653/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(1243188814771/5000000000000 : ℚ),(2486377629543/10000000000000 : ℚ)⟩, ⟨(496794141087/1250000000000 : ℚ),(3974353128697/10000000000000 : ℚ)⟩, ⟨(7363958609239/10000000000000 : ℚ),(184098965231/250000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-1627475122533/3200000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (100208156753661/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-69528399798103/275000000000000 : ℚ), (-190149842773471/355000000000000 : ℚ), (-39404678580729/42500000000000 : ℚ)]
          pairSlope := ![(7124862613761/8593750000000 : ℚ), (14463266085789/11093750000000 : ℚ), (24683631970403/13281250000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (19/32 : ℚ), (45/64 : ℚ)]
          pairUpper := ![(43/72 : ℚ), (27/38 : ℚ), (25/28 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(58124111519/200000000000 : ℚ),(2906205575951/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182196648643/400000000000 : ℚ),(1138729054019/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2423114227813/10000000000000 : ℚ),(1211557113907/5000000000000 : ℚ)⟩, ⟨(3907018437901/10000000000000 : ℚ),(1953509218951/5000000000000 : ℚ)⟩, ⟨(7322349221611/10000000000000 : ℚ),(1830587305403/2500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 1 (3/8 : ℚ)
    (.split 0 (9/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-115815835888641/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (54820004898897/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-20148364522259581/75020000000000000 : ℚ), (-422737333428051/895000000000000 : ℚ), (-1325121548899/966796875000 : ℚ)]
            pairSlope := ![(2050672133440389/2344375000000000 : ℚ), (211863962873/174804687500 : ℚ), (2291918423899/966796875000 : ℚ)]
            pairLower := ![(879/2144 : ℚ), (89/155 : ℚ), (2833/3328 : ℚ)]
            pairUpper := ![(335/544 : ℚ), (431/640 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(340634811437/1000000000000 : ℚ),(3406348114371/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5075926379527/10000000000000 : ℚ),(634490797441/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(180091431261/2000000000000 : ℚ),(450228578153/5000000000000 : ℚ)⟩, ⟨(447185207001/2000000000000 : ℚ),(1117963017503/5000000000000 : ℚ)⟩, ⟨(6473971655539/10000000000000 : ℚ),(323698582777/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(337608959007/1250000000000 : ℚ),(2700871672057/10000000000000 : ℚ)⟩, ⟨(3438766598413/10000000000000 : ℚ),(1719383299207/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-46747215838537/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (109465352791267/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-20063034119616693/75020000000000000 : ℚ), (-584420659273757/1230625000000000 : ℚ), (-849292494851/604248046875 : ℚ)]
            pairSlope := ![(2021716647768811/2344375000000000 : ℚ), (18548872919261/15382812500000 : ℚ), (1453540541726/604248046875 : ℚ)]
            pairLower := ![(879/2144 : ℚ), (89/155 : ℚ), (2833/3328 : ℚ)]
            pairUpper := ![(335/544 : ℚ), (431/640 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(417385855701/1250000000000 : ℚ),(3339086845609/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1243924463537/2500000000000 : ℚ),(4975697854149/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(430597261003/5000000000000 : ℚ),(861194522007/10000000000000 : ℚ)⟩, ⟨(2174755051567/10000000000000 : ℚ),(135922190723/625000000000 : ℚ)⟩, ⟨(1284410810227/2000000000000 : ℚ),(100344594549/156250000000 : ℚ)⟩]
            upperPowers := ![⟨(527237437811/2000000000000 : ℚ),(41190424829/156250000000 : ℚ)⟩, ⟨(3371456530229/10000000000000 : ℚ),(337145653023/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-139635440261849/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (61671206480121/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-655090024427361/1695125000000000 : ℚ), (-683047371127409/1150000000000000 : ℚ), (-2623853378697/1855468750000 : ℚ)]
            pairSlope := ![(2300764550459347/2118906250000000 : ℚ), (10048905915509/7187500000000 : ℚ), (4479322128697/1855468750000 : ℚ)]
            pairLower := ![(2103/4288 : ℚ), (98/155 : ℚ), (5801/6656 : ℚ)]
            pairUpper := ![(23/34 : ℚ), (29/40 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2053462356791/5000000000000 : ℚ),(4106924713583/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5710296896307/10000000000000 : ℚ),(1427574224077/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(730378774231/5000000000000 : ℚ),(1460757548463/10000000000000 : ℚ)⟩, ⟨(725028081773/2500000000000 : ℚ),(2900112327093/10000000000000 : ℚ)⟩, ⟨(3449465416989/5000000000000 : ℚ),(6898930833979/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(696148796867/2000000000000 : ℚ),(217546499021/625000000000 : ℚ)⟩, ⟨(131148292139/312500000000 : ℚ),(4196745348449/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-2262286850839/3200000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (123573194162539/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3282480332273963/8475625000000000 : ℚ), (-344825354001187/575000000000000 : ℚ), (-24229105946389/16699218750000 : ℚ)]
            pairSlope := ![(456452399980389/423781250000000 : ℚ), (20078935392083/14375000000000 : ℚ), (40928324696389/16699218750000 : ℚ)]
            pairLower := ![(2103/4288 : ℚ), (98/155 : ℚ), (5801/6656 : ℚ)]
            pairUpper := ![(23/34 : ℚ), (29/40 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161591917917/400000000000 : ℚ),(2019898973963/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(351060210689/625000000000 : ℚ),(224678534841/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(352409309619/2500000000000 : ℚ),(1409637238477/10000000000000 : ℚ)⟩, ⟨(2834389550269/10000000000000 : ℚ),(283438955027/1000000000000 : ℚ)⟩, ⟨(3425833665523/5000000000000 : ℚ),(6851667331047/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3413379117231/10000000000000 : ℚ),(213336194827/625000000000 : ℚ)⟩, ⟨(825960947371/2000000000000 : ℚ),(516225592107/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-105134854420291/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (257899953553929/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-491161961233819/1972500000000000 : ℚ), (-903443132251167/2147500000000000 : ℚ), (-102800067021/75195312500 : ℚ)]
            pairSlope := ![(10263738053471/12328125000000 : ℚ), (2421378072288891/2147500000000000 : ℚ), (177995379521/75195312500 : ℚ)]
            pairLower := ![(449/1120 : ℚ), (173/316 : ℚ), (435/512 : ℚ)]
            pairUpper := ![(28/47 : ℚ), (35/54 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(618440320119/2000000000000 : ℚ),(773050400149/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4775925065813/10000000000000 : ℚ),(2387962532907/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(847571723607/10000000000000 : ℚ),(105946465451/1250000000000 : ℚ)⟩, ⟨(196593590891/1000000000000 : ℚ),(1965935908911/10000000000000 : ℚ)⟩, ⟨(6440092409579/10000000000000 : ℚ),(322004620479/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(493960775591/2000000000000 : ℚ),(617450969489/2500000000000 : ℚ)⟩, ⟨(3101134255037/10000000000000 : ℚ),(1550567127519/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-42360038985877/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (102811264281627/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8465140576247263/34190000000000000 : ℚ), (-1812840555739807/4295000000000000 : ℚ), (-1054133976503/751953125000 : ℚ)]
            pairSlope := ![(175132964017543/213687500000000 : ℚ), (1201966616224341/1073750000000000 : ℚ), (1806087101503/751953125000 : ℚ)]
            pairLower := ![(449/1120 : ℚ), (173/316 : ℚ), (435/512 : ℚ)]
            pairUpper := ![(28/47 : ℚ), (35/54 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1512858535209/5000000000000 : ℚ),(3025717070419/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(584154910691/1250000000000 : ℚ),(4673239285529/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(809706965701/10000000000000 : ℚ),(404853482851/5000000000000 : ℚ)⟩, ⟨(1907599967679/10000000000000 : ℚ),(5961249899/31250000000 : ℚ)⟩, ⟨(6387825796993/10000000000000 : ℚ),(3193912898497/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1203332042201/5000000000000 : ℚ),(2406664084403/10000000000000 : ℚ)⟩, ⟨(3034619767233/10000000000000 : ℚ),(1517309883617/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-129314600170969/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (293802508050183/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-68060576874410383/186330000000000000 : ℚ), (-1094169647470223/2016250000000000 : ℚ), (-916351631081/649414062500 : ℚ)]
            pairSlope := ![(15236601250087/14557031250000 : ℚ), (666080260893369/504062500000000 : ℚ), (1565765693581/649414062500 : ℚ)]
            pairLower := ![(1081/2240 : ℚ), (385/632 : ℚ), (891/1024 : ℚ)]
            pairUpper := ![(31/47 : ℚ), (19/27 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1901685296631/5000000000000 : ℚ),(3803370593263/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2720393593057/5000000000000 : ℚ),(1088157437223/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(87405697233/625000000000 : ℚ),(1398491155729/10000000000000 : ℚ)⟩, ⟨(2623057786611/10000000000000 : ℚ),(655764446653/2500000000000 : ℚ)⟩, ⟨(6868468612837/10000000000000 : ℚ),(3434234306419/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(406370683981/1250000000000 : ℚ),(3250965471849/10000000000000 : ℚ)⟩, ⟨(3872153446983/10000000000000 : ℚ),(484019180873/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-52302449070603/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (117573586187981/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-68133236616203363/186330000000000000 : ℚ), (-1764663869907083/3226000000000000 : ℚ), (-188031706207/129882812500 : ℚ)]
            pairSlope := ![(120779622779431/116456250000000 : ℚ), (1328712944409819/1008125000000000 : ℚ), (317914518707/129882812500 : ℚ)]
            pairLower := ![(1081/2240 : ℚ), (385/632 : ℚ), (891/1024 : ℚ)]
            pairUpper := ![(31/47 : ℚ), (19/27 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3735889219327/10000000000000 : ℚ),(14593317263/39062500000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1068850783527/2000000000000 : ℚ),(1336063479409/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1348461675593/10000000000000 : ℚ),(674230837797/5000000000000 : ℚ)⟩, ⟨(1279425626367/5000000000000 : ℚ),(511770250547/2000000000000 : ℚ)⟩, ⟨(6820854812929/10000000000000 : ℚ),(682085481293/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(796004563197/2500000000000 : ℚ),(3184018252789/10000000000000 : ℚ)⟩, ⟨(190235715211/500000000000 : ℚ),(3804714304221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (9/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-113038529774409/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (269942874249933/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8515618120932663/29095000000000000 : ℚ), (-526080718890501/1210000000000000 : ℚ), (-1135732619243/859375000000 : ℚ)]
            pairSlope := ![(52513374432483/56826171875000 : ℚ), (43529389075629/37812500000000 : ℚ), (1995107619243/859375000000 : ℚ)]
            pairLower := ![(635/1504 : ℚ), (41/74 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(367/576 : ℚ), (21/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1662331320211/5000000000000 : ℚ),(3324662640423/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4998942115739/10000000000000 : ℚ),(249947105787/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(194961966193/2000000000000 : ℚ),(487404915483/5000000000000 : ℚ)⟩, ⟨(203044284893/1000000000000 : ℚ),(2030442848931/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2961131322501/10000000000000 : ℚ),(1480565661251/5000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-45605696490743/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (107756694961443/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-16986494049134953/58190000000000000 : ℚ), (-528136727222091/1210000000000000 : ℚ), (-2327868508511/1718750000000 : ℚ)]
            pairSlope := ![(207425013820659/227304687500000 : ℚ), (10810551502273/9453125000000 : ℚ), (4046618508511/1718750000000 : ℚ)]
            pairLower := ![(635/1504 : ℚ), (41/74 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(367/576 : ℚ), (21/32 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3257549749337/10000000000000 : ℚ),(1628774874669/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1224507897289/2500000000000 : ℚ),(4898031589157/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(233418999663/2500000000000 : ℚ),(933675998653/10000000000000 : ℚ)⟩, ⟨(492842764951/2500000000000 : ℚ),(394274211961/2000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(180946365649/625000000000 : ℚ),(579028370077/2000000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-5478564885353/8000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (304628538230973/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-21585073856128141/52370000000000000 : ℚ), (-299524012417691/538000000000000 : ℚ), (-81419258121/59375000000 : ℚ)]
            pairSlope := ![(925900982388783/818281250000000 : ℚ), (451552777967139/336250000000000 : ℚ), (140794258121/59375000000 : ℚ)]
            pairLower := ![(1507/3008 : ℚ), (91/148 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(25/36 : ℚ), (27/38 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2014178266673/5000000000000 : ℚ),(4028356533347/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5641269226499/10000000000000 : ℚ),(11282538453/20000000000 : ℚ)⟩]
            lowerPowers := ![⟨(309446539737/2000000000000 : ℚ),(773616349343/5000000000000 : ℚ)⟩, ⟨(268970795667/1000000000000 : ℚ),(2689707956671/10000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(1868061955003/5000000000000 : ℚ),(3736123910007/10000000000000 : ℚ)⟩, ⟨(496794141087/1250000000000 : ℚ),(3974353128697/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-55455355104727/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (122035746257403/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-10828804880026041/26185000000000000 : ℚ), (-755153049092233/1345000000000000 : ℚ), (-1043667559891/742187500000 : ℚ)]
            pairSlope := ![(18391586024133/16365625000000 : ℚ), (225299014359361/168125000000000 : ℚ), (1785855059891/742187500000 : ℚ)]
            pairLower := ![(1507/3008 : ℚ), (91/148 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(25/36 : ℚ), (27/38 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3961096793193/10000000000000 : ℚ),(1980548396597/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(693384921917/1250000000000 : ℚ),(5547079375337/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1494677187263/10000000000000 : ℚ),(23354331051/156250000000 : ℚ)⟩, ⟨(2625089479953/10000000000000 : ℚ),(1312544739977/5000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3668623525813/10000000000000 : ℚ),(1834311762907/5000000000000 : ℚ)⟩, ⟨(3907018437901/10000000000000 : ℚ),(1953509218951/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-102868357367033/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (254385219766563/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47339770638950507/175870000000000000 : ℚ), (-2688700098712849/6910000000000000 : ℚ), (-1135732619243/859375000000 : ℚ)]
            pairSlope := ![(4810186243816161/5495937500000000 : ℚ), (649433076869453/604625000000000 : ℚ), (1995107619243/859375000000 : ℚ)]
            pairLower := ![(961/2336 : ℚ), (161/304 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(91/148 : ℚ), (98/155 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1512769961279/5000000000000 : ℚ),(3025539922559/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1177709350771/2500000000000 : ℚ),(942167480617/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(908817085209/10000000000000 : ℚ),(90881708521/1000000000000 : ℚ)⟩, ⟨(359501896023/2000000000000 : ℚ),(449377370029/2500000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(268970795667/1000000000000 : ℚ),(2689707956671/10000000000000 : ℚ)⟩, ⟨(725028081773/2500000000000 : ℚ),(2900112327093/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-1657204689477/3200000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (20273840700773/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-23570085541995609/87935000000000000 : ℚ), (-1346853892329923/3455000000000000 : ℚ), (-2327868508511/1718750000000 : ℚ)]
            pairSlope := ![(4742282872821239/5495937500000000 : ℚ), (643841070896379/604625000000000 : ℚ), (4046618508511/1718750000000 : ℚ)]
            pairLower := ![(961/2336 : ℚ), (161/304 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(91/148 : ℚ), (98/155 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59185881767/200000000000 : ℚ),(2959294088351/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4607691068357/10000000000000 : ℚ),(2303845534179/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(434669347007/5000000000000 : ℚ),(173867738803/2000000000000 : ℚ)⟩, ⟨(870640385579/5000000000000 : ℚ),(1741280771159/10000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2625089479953/10000000000000 : ℚ),(1312544739977/5000000000000 : ℚ)⟩, ⟨(2834389550269/10000000000000 : ℚ),(283438955027/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-127107273716293/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (290634829641603/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9471397263311063/24470000000000000 : ℚ), (-2447066561563487/4790000000000000 : ℚ), (-81419258121/59375000000 : ℚ)]
            pairSlope := ![(51920774245933/47792968750000 : ℚ), (38099349215527/29937500000000 : ℚ), (140794258121/59375000000 : ℚ)]
            pairLower := ![(2297/4672 : ℚ), (19/32 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(25/37 : ℚ), (107/155 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(934612306737/2500000000000 : ℚ),(3738449226949/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1345531618711/2500000000000 : ℚ),(1076425294969/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(735270326319/5000000000000 : ℚ),(1470540652639/10000000000000 : ℚ)⟩, ⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(346971152327/1000000000000 : ℚ),(3469711523271/10000000000000 : ℚ)⟩, ⟨(1838275584399/5000000000000 : ℚ),(3676551168799/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-51393287794713/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (116268872039529/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-123394389508287649/318110000000000000 : ℚ), (-123194726644639/239500000000000 : ℚ), (-1043667559891/742187500000 : ℚ)]
            pairSlope := ![(2678185662825571/2485234375000000 : ℚ), (9489745431873/7484375000000 : ℚ), (1785855059891/742187500000 : ℚ)]
            pairLower := ![(2297/4672 : ℚ), (19/32 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(25/37 : ℚ), (107/155 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1792455629/4882812500 : ℚ),(3670949128193/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5284948729069/10000000000000 : ℚ),(528494872907/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(709626699499/5000000000000 : ℚ),(1419253398999/10000000000000 : ℚ)⟩, ⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(170118007337/500000000000 : ℚ),(3402360146741/10000000000000 : ℚ)⟩, ⟨(3609052657771/10000000000000 : ℚ),(902263164443/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/2 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/2 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-69951744216671/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (199544358211497/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-705630750323/5000000000000 : ℚ), (-2154951241595627/5990000000000000 : ℚ), (-35141219962173/42500000000000 : ℚ)]
          pairSlope := ![(184387001083/312500000000 : ℚ), (95927304031143/93593750000000 : ℚ), (1016054155499/581054687500 : ℚ)]
          pairLower := ![(5/16 : ℚ), (79/156 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(1/2 : ℚ), (409/656 : ℚ), (455/512 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(411480848333/2000000000000 : ℚ),(1028702120833/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(739053178561/2000000000000 : ℚ),(1847632946403/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(796391718529/5000000000000 : ℚ),(1592783437059/10000000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(1538930516681/10000000000000 : ℚ),(769465258341/5000000000000 : ℚ)⟩, ⟨(1396312319099/5000000000000 : ℚ),(2792624638199/10000000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-27972505210199/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (78949988520799/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-416721094837/3000000000000 : ℚ), (-2694972564635929/7487500000000000 : ℚ), (-28571092753251/34000000000000 : ℚ)]
          pairSlope := ![(134792775463/234375000000 : ℚ), (1899487066166079/1871875000000000 : ℚ), (4088266924619/2324218750000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (79/156 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(1/2 : ℚ), (409/656 : ℚ), (455/512 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1998036086441/10000000000000 : ℚ),(999018043221/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1794317920927/5000000000000 : ℚ),(717727168371/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1539507665127/10000000000000 : ℚ),(192438458141/1250000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1486508893753/10000000000000 : ℚ),(743254446877/5000000000000 : ℚ)⟩, ⟨(340928691581/1250000000000 : ℚ),(2727429532649/10000000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-94192612991927/200000000000000 : ℚ)]
          slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (240657345340443/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-9124066326703/37500000000000 : ℚ), (-6719404226511671/13970000000000000 : ℚ), (-120884084296281/130000000000000 : ℚ)]
          pairSlope := ![(477632459063/585937500000 : ℚ), (2143041777510231/1746250000000000 : ℚ), (3802453044493/2031250000000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (179/312 : ℚ), (45/64 : ℚ)]
          pairUpper := ![(11/19 : ℚ), (28/41 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2770370970349/10000000000000 : ℚ),(55407419407/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8704331067/19531250000 : ℚ),(891323501261/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2230929158459/10000000000000 : ℚ),(111546457923/500000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(2286259522427/10000000000000 : ℚ),(571564880607/2500000000000 : ℚ)⟩, ⟨(892791979657/2500000000000 : ℚ),(3571167918629/10000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
        { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-37874123564757/80000000000000 : ℚ)]
          slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (95742479624143/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-253869598807079/1050000000000000 : ℚ), (-1689590095066249/3492500000000000 : ℚ), (-123102157717521/130000000000000 : ℚ)]
          pairSlope := ![(26311522954343/32812500000000 : ℚ), (1066462401004767/873125000000000 : ℚ), (191612963107/101562500000 : ℚ)]
          pairLower := ![(13/32 : ℚ), (179/312 : ℚ), (45/64 : ℚ)]
          pairUpper := ![(11/19 : ℚ), (28/41 : ℚ), (29/32 : ℚ)]
          anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1352647270169/5000000000000 : ℚ),(2705294540339/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2175965446003/5000000000000 : ℚ),(4351930892007/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(2169804980073/10000000000000 : ℚ),(1084902490037/5000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(139039276397/625000000000 : ℚ),(2224628422353/10000000000000 : ℚ)⟩, ⟨(3503716676139/10000000000000 : ℚ),(175185833807/500000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-58027043186411/200000000000000 : ℚ), (-17/10 : ℚ), (-63878219613019/200000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (177391827732951/200000000000000 : ℚ), (27/10 : ℚ), (188453081692557/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-151865564858337/1107500000000000 : ℚ), (-1963138873372759/6110000000000000 : ℚ), (-442077598830739/537500000000000 : ℚ)]
          pairSlope := ![(39955391472243/69218750000000 : ℚ), (91167119988249/95468750000000 : ℚ), (10972306484249/6298828125000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (31/64 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(1223/2496 : ℚ), (199/332 : ℚ), (2493/2816 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(68267109631/400000000000 : ℚ),(213334717597/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1878771165087/10000000000000 : ℚ),(58711598909/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(1642516923453/5000000000000 : ℚ),(3285033846907/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(697974376639/2000000000000 : ℚ),(872467970799/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(432608510183/10000000000000 : ℚ),(54076063773/1250000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(3206912823947/10000000000000 : ℚ),(801728205987/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(72855286371/500000000000 : ℚ),(1457105727421/10000000000000 : ℚ)⟩, ⟨(1255453074681/5000000000000 : ℚ),(2510906149363/10000000000000 : ℚ)⟩, ⟨(7196842454583/10000000000000 : ℚ),(899605306823/1250000000000 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-23123850010839/80000000000000 : ℚ), (-7/4 : ℚ), (-25500878491981/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (13988563185927/16000000000000 : ℚ), (11/4 : ℚ), (74436404078267/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-59752960859103/443000000000000 : ℚ), (-97999522731569/305500000000000 : ℚ), (-1796925800607713/2150000000000000 : ℚ)]
          pairSlope := ![(38917372614159/69218750000000 : ℚ), (5629660528987/5966796875000 : ℚ), (44143622439763/25195312500000 : ℚ)]
          pairLower := ![(5/16 : ℚ), (31/64 : ℚ), (21/32 : ℚ)]
          pairUpper := ![(1223/2496 : ℚ), (199/332 : ℚ), (2493/2816 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(1651703572201/10000000000000 : ℚ),(825851786101/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(910745660427/5000000000000 : ℚ),(364298264171/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(794804726473/2500000000000 : ℚ),(3179218905893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(422934114081/1250000000000 : ℚ),(3383472912649/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(408166690049/10000000000000 : ℚ),(8163333801/200000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(39250991629/125000000000 : ℚ),(3140079330321/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(140604803913/1000000000000 : ℚ),(1406048039131/10000000000000 : ℚ)⟩, ⟨(97898541403/400000000000 : ℚ),(611865883769/2500000000000 : ℚ)⟩, ⟨(7153135915753/10000000000000 : ℚ),(3576567957877/5000000000000 : ℚ)⟩] }
      )
      (.split 1 (3/8 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-89716714631137/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (233392318491537/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-779845549401/3320312500000 : ℚ), (-4787568499711463/10574000000000000 : ℚ), (-11740110965248481/12010000000000000 : ℚ)]
            pairSlope := ![(5275250380433/6640625000000 : ℚ), (3899395702619451/3304375000000000 : ℚ), (36094659085089/18765625000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (371/656 : ℚ), (469/640 : ℚ)]
            pairUpper := ![(341/604 : ℚ), (55/83 : ℚ), (159/176 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1319363450457/5000000000000 : ℚ),(527745380183/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(864415994413/2000000000000 : ℚ),(2161039986033/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2146195053817/10000000000000 : ℚ),(1073097526909/5000000000000 : ℚ)⟩, ⟨(4319970146259/10000000000000 : ℚ),(215998507313/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2136176283103/10000000000000 : ℚ),(66755508847/312500000000 : ℚ)⟩, ⟨(1646032540517/5000000000000 : ℚ),(658413016207/2000000000000 : ℚ)⟩, ⟨(3800651395179/5000000000000 : ℚ),(7601302790359/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-7208378094503/16000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (92768505797143/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1784141257363891/7650000000000000 : ℚ), (-4809791694798153/10574000000000000 : ℚ), (-478607698694633/480400000000000 : ℚ)]
            pairSlope := ![(186661307484787/239062500000000 : ℚ), (3876444095042947/3304375000000000 : ℚ), (3640395991969/1876562500000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (371/656 : ℚ), (469/640 : ℚ)]
            pairUpper := ![(341/604 : ℚ), (55/83 : ℚ), (159/176 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(514884149607/2000000000000 : ℚ),(643605187009/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2108375131753/5000000000000 : ℚ),(4216750263507/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(417179240223/2000000000000 : ℚ),(521474050279/2500000000000 : ℚ)⟩, ⟨(132916963337/312500000000 : ℚ),(850668565357/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(259497377999/1250000000000 : ℚ),(2075979023993/10000000000000 : ℚ)⟩, ⟨(806255426641/2500000000000 : ℚ),(645004341313/2000000000000 : ℚ)⟩, ⟨(3781396864287/5000000000000 : ℚ),(302511749143/400000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-81746424916793/200000000000000 : ℚ), (-17/10 : ℚ), (-17220404783643/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (220113474493347/200000000000000 : ℚ), (27/10 : ℚ), (227426659369911/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-61076062334561/256250000000000 : ℚ), (-123903197995581/287000000000000 : ℚ), (-1186447284317727/1310000000000000 : ℚ)]
            pairSlope := ![(12859637332659/16015625000000 : ℚ), (25684079882291/22421875000000 : ℚ), (1504510109443/818750000000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (71/128 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(89/156 : ℚ), (15/23 : ℚ), (313/352 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2532412468181/10000000000000 : ℚ),(1266206234091/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(203808772679/500000000000 : ℚ),(4076175453581/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2105802401573/5000000000000 : ℚ),(4211604803147/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(509179173943/2500000000000 : ℚ),(2036716695773/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(2197437858039/10000000000000 : ℚ),(54935946451/250000000000 : ℚ)⟩, ⟨(3153415821089/10000000000000 : ℚ),(315341582109/1000000000000 : ℚ)⟩, ⟨(455181431527/625000000000 : ℚ),(7282902904433/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-32783456119117/80000000000000 : ℚ), (-7/4 : ℚ), (-34563428878199/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (3493593658709/3200000000000 : ℚ), (11/4 : ℚ), (90328465951031/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-11837245111849/50000000000000 : ℚ), (-1243694339695861/2870000000000000 : ℚ), (-1207563675941187/1310000000000000 : ℚ)]
            pairSlope := ![(1233561710433/1562500000000 : ℚ), (12755341325743/11210937500000 : ℚ), (4735708007811/2558593750000 : ℚ)]
            pairLower := ![(13/32 : ℚ), (71/128 : ℚ), (45/64 : ℚ)]
            pairUpper := ![(89/156 : ℚ), (15/23 : ℚ), (313/352 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2468816348441/10000000000000 : ℚ),(1234408174221/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(3969992793987/10000000000000 : ℚ),(992498198497/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(410583936141/1000000000000 : ℚ),(4105839361411/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1068316355041/5000000000000 : ℚ),(2136632710083/10000000000000 : ℚ)⟩, ⟨(771683869029/2500000000000 : ℚ),(3086735476117/10000000000000 : ℚ)⟩, ⟨(724026736139/1000000000000 : ℚ),(7240267361391/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 0 (11/16 : ℚ)
    (.split 1 (3/8 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-95096265529943/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (242108454284883/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-998577425289299/4310000000000000 : ℚ), (-5743940282848547/15350000000000000 : ℚ), (-1038182505779/761718750000 : ℚ)]
            pairSlope := ![(53485015333233/67343750000000 : ℚ), (251378596089147/239843750000000 : ℚ), (1799901255779/761718750000 : ℚ)]
            pairLower := ![(917/2336 : ℚ), (12/23 : ℚ), (217/256 : ℚ)]
            pairUpper := ![(337/584 : ℚ), (409/656 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2796948986173/10000000000000 : ℚ),(1398474493087/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1120872473541/2500000000000 : ℚ),(896697978833/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(100099188233/1250000000000 : ℚ),(160158701173/2000000000000 : ℚ)⟩, ⟨(863165773841/5000000000000 : ℚ),(1726331547683/10000000000000 : ℚ)⟩, ⟨(6400197488441/10000000000000 : ℚ),(3200098744221/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1133068195853/5000000000000 : ℚ),(2266136391707/10000000000000 : ℚ)⟩, ⟨(1396312319099/5000000000000 : ℚ),(2792624638199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-38244236791331/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (96336817118861/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-991536408368983/4310000000000000 : ℚ), (-1437622223107733/3837500000000000 : ℚ), (-2183629053/1562500000 : ℚ)]
            pairSlope := ![(26288616089333/33671875000000 : ℚ), (996138929650203/959375000000000 : ℚ), (3746129053/1562500000 : ℚ)]
            pairLower := ![(917/2336 : ℚ), (12/23 : ℚ), (217/256 : ℚ)]
            pairUpper := ![(337/584 : ℚ), (409/656 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2731731199379/10000000000000 : ℚ),(136586559969/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(175157849307/400000000000 : ℚ),(1094736558169/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(382107332497/5000000000000 : ℚ),(152842932999/2000000000000 : ℚ)⟩, ⟨(1671078599827/10000000000000 : ℚ),(417769649957/2500000000000 : ℚ)⟩, ⟨(1586881043331/2500000000000 : ℚ),(253900966933/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(1102343389739/5000000000000 : ℚ),(2204686779479/10000000000000 : ℚ)⟩, ⟨(340928691581/1250000000000 : ℚ),(2727429532649/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-119487707031769/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (55907989719273/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-681332050008057/1967500000000000 : ℚ), (-897293224159167/1810000000000000 : ℚ), (-1273062184774/904541015625 : ℚ)]
            pairSlope := ![(31077928293249/30742187500000 : ℚ), (1130190344904851/905000000000000 : ℚ), (2177603200399/904541015625 : ℚ)]
            pairLower := ![(2221/4672 : ℚ), (27/46 : ℚ), (4891/5632 : ℚ)]
            pairUpper := ![(47/73 : ℚ), (28/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1757172162231/5000000000000 : ℚ),(3514344324463/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5176665714747/10000000000000 : ℚ),(1294166428687/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1342837485071/10000000000000 : ℚ),(83927342817/625000000000 : ℚ)⟩, ⟨(2372662780871/10000000000000 : ℚ),(296582847609/1250000000000 : ℚ)⟩, ⟨(1366515432611/2000000000000 : ℚ),(427036072691/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(3045737665523/10000000000000 : ℚ),(761434416381/2500000000000 : ℚ)⟩, ⟨(892791979657/2500000000000 : ℚ),(3571167918629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-48257192855197/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (111702401824981/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-136272850449557/393500000000000 : ℚ), (-225740525257027/452500000000000 : ℚ), (-20897251053643/14472656250000 : ℚ)]
            pairSlope := ![(30762036986547/30742187500000 : ℚ), (1125402278496203/905000000000000 : ℚ), (35369907303643/14472656250000 : ℚ)]
            pairLower := ![(2221/4672 : ℚ), (27/46 : ℚ), (4891/5632 : ℚ)]
            pairUpper := ![(47/73 : ℚ), (28/41 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1723471173399/5000000000000 : ℚ),(3446942346799/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1015476380227/2000000000000 : ℚ),(317336368821/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1293825606727/10000000000000 : ℚ),(161728200841/1250000000000 : ℚ)⟩, ⟨(1155144510659/5000000000000 : ℚ),(2310289021319/10000000000000 : ℚ)⟩, ⟨(3392276940743/5000000000000 : ℚ),(6784553881487/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2979416674483/10000000000000 : ℚ),(744854168621/2500000000000 : ℚ)⟩, ⟨(3503716676139/10000000000000 : ℚ),(175185833807/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-93294386175237/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (239209830364869/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1153849988053547/4650000000000000 : ℚ), (-8825363985050099/25330000000000000 : ℚ), (-1135732619243/859375000000 : ℚ)]
            pairSlope := ![(120629265437483/145312500000000 : ℚ), (3174275270972793/3166250000000000 : ℚ), (1995107619243/859375000000 : ℚ)]
            pairLower := ![(1939/4832 : ℚ), (79/156 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(19/32 : ℚ), (385/632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(685988133641/2500000000000 : ℚ),(548790506913/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4429811673423/10000000000000 : ℚ),(276863229589/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(169960257743/2000000000000 : ℚ),(212450322179/2500000000000 : ℚ)⟩, ⟨(796391718529/5000000000000 : ℚ),(1592783437059/10000000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(2623057786611/10000000000000 : ℚ),(655764446653/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-37506297733867/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (95149719131137/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-191200546951073/775000000000000 : ℚ), (-176477474894827/506600000000000 : ℚ), (-2327868508511/1718750000000 : ℚ)]
            pairSlope := ![(19789719663667/24218750000000 : ℚ), (3140597593417167/3166250000000000 : ℚ), (4046618508511/1718750000000 : ℚ)]
            pairLower := ![(1939/4832 : ℚ), (79/156 : ℚ), (53/64 : ℚ)]
            pairUpper := ![(19/32 : ℚ), (385/632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2679021266703/10000000000000 : ℚ),(167438829169/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4324987233233/10000000000000 : ℚ),(2162493616617/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(162375284567/2000000000000 : ℚ),(202969105709/2500000000000 : ℚ)⟩, ⟨(1539507665127/10000000000000 : ℚ),(192438458141/1250000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(1279425626367/5000000000000 : ℚ),(511770250547/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-117709399020637/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (276913213468749/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-39012828650113331/107090000000000000 : ℚ), (-281028110877197/598750000000000 : ℚ), (-81419258121/59375000000 : ℚ)]
            pairSlope := ![(873864013851529/836640625000000 : ℚ), (180665863411839/149687500000000 : ℚ), (140794258121/59375000000 : ℚ)]
            pairLower := ![(4667/9664 : ℚ), (179/312 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(25/38 : ℚ), (53/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216377571729/625000000000 : ℚ),(692408229533/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5128022471643/10000000000000 : ℚ),(1282005617911/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(700564907997/5000000000000 : ℚ),(280225963199/2000000000000 : ℚ)⟩, ⟨(2230929158459/10000000000000 : ℚ),(111546457923/500000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(80716499871/250000000000 : ℚ),(3228659994841/10000000000000 : ℚ)⟩, ⟨(3403703344839/10000000000000 : ℚ),(85092583621/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-47525793458609/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (110622053410407/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-39052108436385953/107090000000000000 : ℚ), (-11300792093681831/23950000000000000 : ℚ), (-1043667559891/742187500000 : ℚ)]
            pairSlope := ![(865823971705403/836640625000000 : ℚ), (3594421931940801/2993750000000000 : ℚ), (1785855059891/742187500000 : ℚ)]
            pairLower := ![(4667/9664 : ℚ), (179/312 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(25/38 : ℚ), (53/79 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(848674883189/2500000000000 : ℚ),(3394699532757/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2514137577509/5000000000000 : ℚ),(5028275155019/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(33776327549/250000000000 : ℚ),(1351053101961/10000000000000 : ℚ)⟩, ⟨(2169804980073/10000000000000 : ℚ),(1084902490037/5000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1580884485841/5000000000000 : ℚ),(3161768971683/10000000000000 : ℚ)⟩, ⟨(1668223154097/5000000000000 : ℚ),(667289261639/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (13/32 : ℚ)
      (.cell
        { offset := ![(-21451523651371/200000000000000 : ℚ), (-212233947772109/200000000000000 : ℚ), (-17/10 : ℚ), (-16998173828229/40000000000000 : ℚ)]
          slope := ![(94803664627917/200000000000000 : ℚ), (401357331600687/200000000000000 : ℚ), (27/10 : ℚ), (45114855492519/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1253951625823017/5597500000000000 : ℚ), (-1963138873372759/6110000000000000 : ℚ), (-1135732619243/859375000000 : ℚ)]
          pairSlope := ![(272642052146841/349843750000000 : ℚ), (91167119988249/95468750000000 : ℚ), (1995107619243/859375000000 : ℚ)]
          pairLower := ![(117/304 : ℚ), (31/64 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(179/312 : ℚ), (199/332 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(780271866809/1250000000000 : ℚ),(6242174934473/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1249865722663/5000000000000 : ℚ),(2499731445327/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(743254317779/1000000000000 : ℚ),(7432543177791/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1044325358623/2500000000000 : ℚ),(4177301434493/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(151835438011/2000000000000 : ℚ),(94897148757/1250000000000 : ℚ)⟩, ⟨(1412507113359/10000000000000 : ℚ),(17656338917/125000000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2230929158459/10000000000000 : ℚ),(111546457923/500000000000 : ℚ)⟩, ⟨(1255453074681/5000000000000 : ℚ),(2510906149363/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-8392370649961/80000000000000 : ℚ), (-86631113353369/80000000000000 : ℚ), (-7/4 : ℚ), (-34109178989701/80000000000000 : ℚ)]
          slope := ![(7339414829263/16000000000000 : ℚ), (32419031920671/16000000000000 : ℚ), (11/4 : ℚ), (17914239187383/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2488821887978591/11195000000000000 : ℚ), (-97999522731569/305500000000000 : ℚ), (-2327868508511/1718750000000 : ℚ)]
          pairSlope := ![(535750904926497/699687500000000 : ℚ), (5629660528987/5966796875000 : ℚ), (4046618508511/1718750000000 : ℚ)]
          pairLower := ![(117/304 : ℚ), (31/64 : ℚ), (53/64 : ℚ)]
          pairUpper := ![(179/312 : ℚ), (199/332 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(96686510439/156250000000 : ℚ),(6187936668097/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1218184963917/5000000000000 : ℚ),(487273985567/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(920995225019/1250000000000 : ℚ),(7367961800153/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1017854499283/2500000000000 : ℚ),(4071417997133/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(723783644239/10000000000000 : ℚ),(9047295553/125000000000 : ℚ)⟩, ⟨(1362227770451/10000000000000 : ℚ),(340556942613/2500000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2169804980073/10000000000000 : ℚ),(1084902490037/5000000000000 : ℚ)⟩, ⟨(97898541403/400000000000 : ℚ),(611865883769/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 1 (3/8 : ℚ)
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-110144742199739/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (265570920917109/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-510285135347609/1550000000000000 : ℚ), (-4787568499711463/10574000000000000 : ℚ), (-234299863963/166992187500 : ℚ)]
            pairSlope := ![(236891267423503/242187500000000 : ℚ), (3899395702619451/3304375000000000 : ℚ), (401292051463/166992187500 : ℚ)]
            pairLower := ![(15/32 : ℚ), (371/656 : ℚ), (1109/1280 : ℚ)]
            pairUpper := ![(95/151 : ℚ), (55/83 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3239551241167/10000000000000 : ℚ),(202471952573/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4917980016983/10000000000000 : ℚ),(614747502123/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩, ⟨(2146195053817/10000000000000 : ℚ),(1073097526909/5000000000000 : ℚ)⟩, ⟨(1357932717659/2000000000000 : ℚ),(848707948537/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(715411612433/2500000000000 : ℚ),(2861646449733/10000000000000 : ℚ)⟩, ⟨(1646032540517/5000000000000 : ℚ),(658413016207/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-44416853942367/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (105960584497361/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-101963189749487/310000000000000 : ℚ), (-4809791694798153/10574000000000000 : ℚ), (-1922907153053/1335937500000 : ℚ)]
            pairSlope := ![(5856291968671/6054687500000 : ℚ), (3876444095042947/3304375000000000 : ℚ), (3258844653053/1335937500000 : ℚ)]
            pairLower := ![(15/32 : ℚ), (371/656 : ℚ), (1109/1280 : ℚ)]
            pairUpper := ![(95/151 : ℚ), (55/83 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3172632424453/10000000000000 : ℚ),(1586316212227/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(192655608177/400000000000 : ℚ),(2408195102213/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩, ⟨(417179240223/2000000000000 : ℚ),(521474050279/2500000000000 : ℚ)⟩, ⟨(3370577673473/5000000000000 : ℚ),(6741155346947/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1398051963623/5000000000000 : ℚ),(2796103927247/10000000000000 : ℚ)⟩, ⟨(806255426641/2500000000000 : ℚ),(645004341313/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-9144293163651/8000000000000 : ℚ), (-17/10 : ℚ), (-108761447924681/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (420583938961581/200000000000000 : ℚ), (27/10 : ℚ), (263466022295763/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-142591239787363/415000000000000 : ℚ), (-123903197995581/287000000000000 : ℚ), (-81419258121/59375000000 : ℚ)]
            pairSlope := ![(16301110462611/16210937500000 : ℚ), (25684079882291/22421875000000 : ℚ), (140794258121/59375000000 : ℚ)]
            pairLower := ![(395/832 : ℚ), (71/128 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(25/39 : ℚ), (15/23 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(6723744973271/10000000000000 : ℚ),(840468121659/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(319886611543/1000000000000 : ℚ),(3198866115431/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(7788591462251/10000000000000 : ℚ),(1947147865563/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1219750103221/2500000000000 : ℚ),(975800082577/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1338071058121/10000000000000 : ℚ),(669035529061/5000000000000 : ℚ)⟩, ⟨(509179173943/2500000000000 : ℚ),(2036716695773/10000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(3009979823517/10000000000000 : ℚ),(1504989911759/5000000000000 : ℚ)⟩, ⟨(3153415821089/10000000000000 : ℚ),(315341582109/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-93443023803259/80000000000000 : ℚ), (-7/4 : ℚ), (-43848764368847/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (170094088577853/80000000000000 : ℚ), (11/4 : ℚ), (21019229485353/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-35643954677687/103750000000000 : ℚ), (-1243694339695861/2870000000000000 : ℚ), (-1043667559891/742187500000 : ℚ)]
            pairSlope := ![(64531167791259/64843750000000 : ℚ), (12755341325743/11210937500000 : ℚ), (1785855059891/742187500000 : ℚ)]
            pairLower := ![(395/832 : ℚ), (71/128 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(25/39 : ℚ), (15/23 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(6674501700231/10000000000000 : ℚ),(834312712529/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3132054597773/10000000000000 : ℚ),(1566027298887/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(7731549480811/10000000000000 : ℚ),(1932887370203/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4777097610307/10000000000000 : ℚ),(1194274402577/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(644574128373/5000000000000 : ℚ),(1289148256747/10000000000000 : ℚ)⟩, ⟨(988787680417/5000000000000 : ℚ),(395515072167/2000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2943793584727/10000000000000 : ℚ),(367974198091/1250000000000 : ℚ)⟩, ⟨(771683869029/2500000000000 : ℚ),(3086735476117/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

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
      (∀ i, u i ∈ Set.Icc ((![1/2,1/4,1/8,0] : Fin 4 → ℝ) i) ((![3/4,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![1/2,1/4,1/8,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![3/4,1/2,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![1/2,1/4,1/8,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![3/4,1/2,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart036
end

section
namespace HlawkaHalfFarEta12CoverPart050
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 0 (1/2 : ℚ)) 0 (3/4 : ℚ)) 0 (7/8 : ℚ)) 0 (15/16 : ℚ)) 3 (1/2 : ℚ)) 0 (31/32 : ℚ)) 3 (3/4 : ℚ)) 0 (63/64 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 2 (1/8 : ℚ)) 2 (-1/16 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (127/128 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (127/128 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (7/8 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (7/8 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 2 (-5/32 : ℚ)
    (.cell
      { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-45521253959/40000000000000 : ℚ)]
        slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (5417061499449/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-10537509888389/53170000000000000 : ℚ), (1972541941611/11473750000000000 : ℚ), (-905441962922611/745000000000000 : ℚ)]
        pairSlope := ![(-1297019786601/44135253906250 : ℚ), (-792681443939/71710937500000 : ℚ), (1020140495813/465625000000 : ℚ)]
        pairLower := ![(-17/140 : ℚ), (-11/140 : ℚ), (67/80 : ℚ)]
        pairUpper := ![(-153/22528 : ℚ), (41/2816 : ℚ), (1489/1600 : ℚ)]
        anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6694302051/10000000000000 : ℚ),(1673575513/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(100315953693/10000000000000 : ℚ),(50157976847/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(16851415839/5000000000000 : ℚ),(33702831679/10000000000000 : ℚ)⟩, ⟨(10404340423/10000000000000 : ℚ),(1300542553/1250000000000 : ℚ)⟩, ⟨(6195252368681/10000000000000 : ℚ),(3097626184341/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3501513/2500000000000 : ℚ),(14006053/10000000000000 : ℚ)⟩, ⟨(13722027/1250000000000 : ℚ),(109776217/10000000000000 : ℚ)⟩, ⟨(8235533360307/10000000000000 : ℚ),(2058883340077/2500000000000 : ℚ)⟩] }
      { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-81855922033/80000000000000 : ℚ)]
        slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (1927566864443/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-4746356386703/26585000000000000 : ℚ), (864697452439/5736875000000000 : ℚ), (-1852714116206283/1490000000000000 : ℚ)]
        pairSlope := ![(-2334623668839/88270507812500 : ℚ), (-174653027703/17927734375000 : ℚ), (516354125423/232812500000 : ℚ)]
        pairLower := ![(-17/140 : ℚ), (-11/140 : ℚ), (67/80 : ℚ)]
        pairUpper := ![(-153/22528 : ℚ), (41/2816 : ℚ), (1489/1600 : ℚ)]
        anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1461712893/2500000000000 : ℚ),(5846851573/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10952084457/1250000000000 : ℚ),(87616675657/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(30330700153/10000000000000 : ℚ),(15165350077/5000000000000 : ℚ)⟩, ⟨(9161736271/10000000000000 : ℚ),(572608517/625000000000 : ℚ)⟩, ⟨(383785233247/625000000000 : ℚ),(6140563731953/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(5456123/5000000000000 : ℚ),(10912247/10000000000000 : ℚ)⟩, ⟨(17770343/2000000000000 : ℚ),(22212929/2500000000000 : ℚ)⟩, ⟨(2051495058411/2500000000000 : ℚ),(1641196046729/2000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-1665119698139/200000000000000 : ℚ)]
        slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (18963925864659/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(87686350479843/221093000000000000 : ℚ), (-4883601512907/113515000000000000 : ℚ), (-1730212375862061/1385000000000000 : ℚ)]
        pairSlope := ![(74396254471/10795556640625 : ℚ), (6585873679/354734375000 : ℚ), (482233659847/216406250000 : ℚ)]
        pairLower := ![(-209/5600 : ℚ), (13/5600 : ℚ), (2719/3200 : ℚ)]
        pairUpper := ![(843/11264 : ℚ), (133/1408 : ℚ), (749/800 : ℚ)]
        anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48974108767/10000000000000 : ℚ),(1530440899/312500000000 : ℚ)⟩]
        anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87795953077/2500000000000 : ℚ),(351183812309/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(55763149/400000000000 : ℚ),(697039363/5000000000000 : ℚ)⟩, ⟨(771861/10000000000000 : ℚ),(385931/5000000000000 : ℚ)⟩, ⟨(6441691454049/10000000000000 : ℚ),(128833829081/200000000000 : ℚ)⟩]
        upperPowers := ![⟨(9123559709/10000000000000 : ℚ),(912355971/1000000000000 : ℚ)⟩, ⟨(17106937261/10000000000000 : ℚ),(8553468631/5000000000000 : ℚ)⟩, ⟨(8370626093437/10000000000000 : ℚ),(4185313046719/5000000000000 : ℚ)⟩] }
      { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-621321210563/80000000000000 : ℚ)]
        slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (1400260274941/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(76408553080167/221093000000000000 : ℚ), (-4341479575271/113515000000000000 : ℚ), (-3542127407904671/2770000000000000 : ℚ)]
        pairSlope := ![(52603874631/8636445312500 : ℚ), (1170601714821/70946875000000 : ℚ), (976830200657/432812500000 : ℚ)]
        pairLower := ![(-209/5600 : ℚ), (13/5600 : ℚ), (2719/3200 : ℚ)]
        pairUpper := ![(843/11264 : ℚ), (133/1408 : ℚ), (749/800 : ℚ)]
        anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44380086467/10000000000000 : ℚ),(11095021617/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(318240971577/10000000000000 : ℚ),(159120485789/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1182728909/10000000000000 : ℚ),(118272891/1000000000000 : ℚ)⟩, ⟨(569937/10000000000000 : ℚ),(284969/5000000000000 : ℚ)⟩, ⟨(3194720619617/5000000000000 : ℚ),(1277888247847/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(8014400939/10000000000000 : ℚ),(400720047/500000000000 : ℚ)⟩, ⟨(1520318961/1000000000000 : ℚ),(15203189611/10000000000000 : ℚ)⟩, ⟨(2085775410137/2500000000000 : ℚ),(8343101640549/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-5/32 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 2 (-5/32 : ℚ)

private def cell010LeftUpper : Fin 4 → ℚ := Function.update cell01LeftUpper 1 (1/2 : ℚ)
private def cell010RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (1/2 : ℚ)

private def cell0100Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-47402566541/40000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (5556962488311/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7989495942893/9185000000000000 : ℚ), (-1041012819959/2690000000000000 : ℚ), (-7226470211881/4736328125000 : ℚ)]
          pairSlope := ![(-3289497538271/114812500000000 : ℚ), (-586779991493/34150390625000 : ℚ), (11962798336881/4736328125000 : ℚ)]
          pairLower := ![(-1/10 : ℚ), (-52/703 : ℚ), (5787/6272 : ℚ)]
          pairUpper := ![(-191/5584 : ℚ), (-13/512 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3485482833/5000000000000 : ℚ),(6970965667/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51453356373/5000000000000 : ℚ),(102906712747/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19952623149/10000000000000 : ℚ),(399052463/200000000000 : ℚ)⟩, ⟨(2209884923/2500000000000 : ℚ),(8839539693/10000000000000 : ℚ)⟩, ⟨(8046890067447/10000000000000 : ℚ),(1005861258431/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(1101634391/10000000000000 : ℚ),(137704299/1250000000000 : ℚ)⟩, ⟨(246370191/5000000000000 : ℚ),(492740383/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-85302830379/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (395766330069/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2876891956731/3674000000000000 : ℚ), (-4615723948991/13450000000000000 : ℚ), (-11879050394321/7578125000000 : ℚ)]
          pairSlope := ![(-5881431568399/229625000000000 : ℚ), (-1291815065419/85375976562500 : ℚ), (19457175394321/7578125000000 : ℚ)]
          pairLower := ![(-1/10 : ℚ), (-52/703 : ℚ), (5787/6272 : ℚ)]
          pairUpper := ![(-191/5584 : ℚ), (-13/512 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6093059311/10000000000000 : ℚ),(380816207/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89946893197/10000000000000 : ℚ),(44973446599/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(177827941/100000000000 : ℚ),(17782794101/10000000000000 : ℚ)⟩, ⟨(30313919/39062500000 : ℚ),(1552072653/2000000000000 : ℚ)⟩, ⟨(4007286969677/5000000000000 : ℚ),(1602914787871/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(930554649/10000000000000 : ℚ),(18611093/200000000000 : ℚ)⟩, ⟨(102516043/2500000000000 : ℚ),(410064173/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-658608489681/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (10575526952907/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8510522455309/244323000000000000 : ℚ), (37812814233713/955270000000000000 : ℚ), (-52000356811801113/35607500000000000 : ℚ)]
            pairSlope := ![(-827556432979/95438671875000 : ℚ), (-3665712647267/1865761718750000 : ℚ), (6828303688829/2781835937500 : ℚ)]
            pairLower := ![(-47/800 : ℚ), (-379/11248 : ℚ), (13269/14336 : ℚ)]
            pairUpper := ![(-725/178688 : ℚ), (41/2816 : ℚ), (3089/3200 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1937083793/1000000000000 : ℚ),(19370837931/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4896077293/250000000000 : ℚ),(195843091721/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4745929161/10000000000000 : ℚ),(2372964581/5000000000000 : ℚ)⟩, ⟨(528923107/5000000000000 : ℚ),(211569243/2000000000000 : ℚ)⟩, ⟨(202883885429/250000000000 : ℚ),(8115355417161/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3485419/10000000000000 : ℚ),(174271/500000000000 : ℚ)⟩, ⟨(13722027/1250000000000 : ℚ),(109776217/10000000000000 : ℚ)⟩, ⟨(9090827372707/10000000000000 : ℚ),(2272706843177/2500000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-241567469973/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (3837893728933/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-24652950160723/814410000000000000 : ℚ), (7915674406291/238817500000000000 : ℚ), (-213519680977144457/142430000000000000 : ℚ)]
            pairSlope := ![(-478846898699/63625781250000 : ℚ), (-388604508017/233220214843750 : ℚ), (3467667342867/1390917968750 : ℚ)]
            pairLower := ![(-47/800 : ℚ), (-379/11248 : ℚ), (13269/14336 : ℚ)]
            pairUpper := ![(-725/178688 : ℚ), (41/2816 : ℚ), (3089/3200 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8627409641/5000000000000 : ℚ),(17254819283/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(174449714951/10000000000000 : ℚ),(21806214369/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1029702231/2500000000000 : ℚ),(164752357/400000000000 : ℚ)⟩, ⟨(892895699/10000000000000 : ℚ),(8928957/100000000000 : ℚ)⟩, ⟨(32336130301/40000000000 : ℚ),(8084032575251/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2646471/10000000000000 : ℚ),(330809/1250000000000 : ℚ)⟩, ⟨(17770343/2000000000000 : ℚ),(22212929/2500000000000 : ℚ)⟩, ⟨(2268698668303/2500000000000 : ℚ),(9074794673213/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-831458721309/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (12246978406761/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(986437249523/30447500000000000 : ℚ), (37812814233713/955270000000000000 : ℚ), (-420792276629/260498046875 : ℚ)]
            pairSlope := ![(-195990949897/38059375000000 : ℚ), (-3665712647267/1865761718750000 : ℚ), (681290323504/260498046875 : ℚ)]
            pairLower := ![(-31/640 : ℚ), (-379/11248 : ℚ), (27605/28672 : ℚ)]
            pairUpper := ![(17/2792 : ℚ), (41/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1528416767/625000000000 : ℚ),(24454668273/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(226795896421/10000000000000 : ℚ),(113397948211/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(704580553/2500000000000 : ℚ),(2818322213/10000000000000 : ℚ)⟩, ⟨(528923107/5000000000000 : ℚ),(211569243/2000000000000 : ℚ)⟩, ⟨(9026728109279/10000000000000 : ℚ),(56417050683/62500000000 : ℚ)⟩]
            upperPowers := ![⟨(10428947/10000000000000 : ℚ),(2607237/2500000000000 : ℚ)⟩, ⟨(13722027/1250000000000 : ℚ),(109776217/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-306285291057/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (4463691816727/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1690961060341/60895000000000000 : ℚ), (7915674406291/238817500000000000 : ℚ), (-393420454157/236816406250 : ℚ)]
            pairSlope := ![(-421302427371/95148437500000 : ℚ), (-388604508017/233220214843750 : ℚ), (630236860407/236816406250 : ℚ)]
            pairLower := ![(-31/640 : ℚ), (-379/11248 : ℚ), (27605/28672 : ℚ)]
            pairUpper := ![(17/2792 : ℚ), (41/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5469380197/2500000000000 : ℚ),(21877520789/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(101447541289/5000000000000 : ℚ),(202895082579/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(484484319/2000000000000 : ℚ),(605605399/2500000000000 : ℚ)⟩, ⟨(892895699/10000000000000 : ℚ),(8928957/100000000000 : ℚ)⟩, ⟨(2252406947697/2500000000000 : ℚ),(9009627790789/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8081037/10000000000000 : ℚ),(4040519/5000000000000 : ℚ)⟩, ⟨(17770343/2000000000000 : ℚ),(22212929/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-235657413151/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (5536932283053/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-91856993933/120000000000000 : ℚ), (-22736231081/50000000000000 : ℚ), (-595309027223/390625000000 : ℚ)]
          pairSlope := ![(-102215003429/3750000000000 : ℚ), (-3046928766687/165625000000000 : ℚ), (985934027223/390625000000 : ℚ)]
          pairLower := ![(-2213/22432 : ℚ), (-53/702 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(-1/32 : ℚ), (-53/1872 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1386220077/2000000000000 : ℚ),(3465550193/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102535783019/10000000000000 : ℚ),(5126789151/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(19235621711/10000000000000 : ℚ),(1202226357/625000000000 : ℚ)⟩, ⟨(4670943881/5000000000000 : ℚ),(9341887763/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(26447161/400000000000 : ℚ),(330589513/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-3392239859/3200000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (1971489506987/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-162552600241/236250000000000 : ℚ), (-20203382879/50000000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
          pairSlope := ![(-1437603507497/59062500000000 : ℚ), (-2687444175663/165625000000000 : ℚ), (1002227208449/390625000000 : ℚ)]
          pairLower := ![(-2213/22432 : ℚ), (-53/702 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(-1/32 : ℚ), (-53/1872 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(242302847/400000000000 : ℚ),(757196397/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5600822463/625000000000 : ℚ),(89613159409/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4283037799/2500000000000 : ℚ),(17132151197/10000000000000 : ℚ)⟩, ⟨(2052445301/2500000000000 : ℚ),(1641956241/2000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(553245091/10000000000000 : ℚ),(138311273/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-654887005129/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (2107572503679/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15634169879703/1408420000000000000 : ℚ), (181047071471/5270000000000000 : ℚ), (-29684571082826957/20370000000000000 : ℚ)]
            pairSlope := ![(-21926322401053/2750820312500000 : ℚ), (-395150727699/164687500000000 : ℚ), (975260292473/397851562500 : ℚ)]
            pairLower := ![(-20621/358912 : ℚ), (-395/11232 : ℚ), (947/1024 : ℚ)]
            pairUpper := ![(-5/3584 : ℚ), (11/936 : ℚ), (49387/51200 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9630691251/5000000000000 : ℚ),(19261382503/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12196600137/625000000000 : ℚ),(195145602193/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2234285727/5000000000000 : ℚ),(893714291/2000000000000 : ℚ)⟩, ⟨(1187347937/10000000000000 : ℚ),(593673969/5000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7807/400000000000 : ℚ),(24397/1250000000000 : ℚ)⟩, ⟨(15390597/2500000000000 : ℚ),(61562389/10000000000000 : ℚ)⟩, ⟨(9072463908461/10000000000000 : ℚ),(4536231954231/5000000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-48035456411/16000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (3823823902679/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1042870312309/108340000000000000 : ℚ), (38011631631/1317500000000000 : ℚ), (-1450995166761873/970000000000000 : ℚ)]
            pairSlope := ![(-1462149394027/211601562500000 : ℚ), (-4190293809/2058593750000 : ℚ), (9433410579/3789062500 : ℚ)]
            pairLower := ![(-20621/358912 : ℚ), (-395/11232 : ℚ), (947/1024 : ℚ)]
            pairUpper := ![(-5/3584 : ℚ), (11/936 : ℚ), (49387/51200 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3431104029/2000000000000 : ℚ),(8577760073/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(86905088697/5000000000000 : ℚ),(34762035479/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1936889293/5000000000000 : ℚ),(3873778587/10000000000000 : ℚ)⟩, ⟨(1004349811/10000000000000 : ℚ),(251087453/2500000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(140493/10000000000000 : ℚ),(70247/5000000000000 : ℚ)⟩, ⟨(49297091/10000000000000 : ℚ),(12324273/2500000000000 : ℚ)⟩, ⟨(1811224896007/2000000000000 : ℚ),(2264031120009/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-830020388233/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (12233634834771/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3869483040561/87898437500000000 : ℚ), (181047071471/5270000000000000 : ℚ), (-151750956019/93994140625 : ℚ)]
            pairSlope := ![(-3160321537919/686706542968750 : ℚ), (-395150727699/164687500000000 : ℚ), (245745096644/93994140625 : ℚ)]
            pairLower := ![(-33773/717824 : ℚ), (-395/11232 : ℚ), (1971/2048 : ℚ)]
            pairUpper := ![(1/112 : ℚ), (11/936 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12206182179/5000000000000 : ℚ),(24412364359/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(56637198309/2500000000000 : ℚ),(226548793237/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(521098103/2000000000000 : ℚ),(651372629/2500000000000 : ℚ)⟩, ⟨(1187347937/10000000000000 : ℚ),(593673969/5000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(29316447/10000000000000 : ℚ),(916139/312500000000 : ℚ)⟩, ⟨(15390597/2500000000000 : ℚ),(61562389/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-305745647631/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (4458685486211/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(52900265936769/1406375000000000000 : ℚ), (38011631631/1317500000000000 : ℚ), (-499412079/300781250 : ℚ)]
            pairSlope := ![(-5429786485347/1373413085937500 : ℚ), (-4190293809/2058593750000 : ℚ), (800193329/300781250 : ℚ)]
            pairLower := ![(-33773/717824 : ℚ), (-395/11232 : ℚ), (1971/2048 : ℚ)]
            pairUpper := ![(1/112 : ℚ), (11/936 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21838974829/10000000000000 : ℚ),(2183897483/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2026675221/100000000000 : ℚ),(202667522101/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2236233143/10000000000000 : ℚ),(279529143/1250000000000 : ℚ)⟩, ⟨(1004349811/10000000000000 : ℚ),(251087453/2500000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩]
            upperPowers := ![⟨(23155301/10000000000000 : ℚ),(11577651/5000000000000 : ℚ)⟩, ⟨(49297091/10000000000000 : ℚ),(12324273/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell010LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0100Data) reserveBounds (by decide +kernel)

private def cell0101Data : CertificateTree :=
  (.split 0 (253/256 : ℚ)
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-247567644941/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (5711515140573/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-143827774127821/251750000000000000 : ℚ), (-1408733489511/2615000000000000 : ℚ), (-154079290501/101562500000 : ℚ)]
          pairSlope := ![(-6008942818071/245849609375000 : ℚ), (-817225889889/40859375000000 : ℚ), (255641790501/101562500000 : ℚ)]
          pairLower := ![(-2143/22432 : ℚ), (-109/1396 : ℚ), (147/160 : ℚ)]
          pairUpper := ![(-13/512 : ℚ), (-1/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(182035033/250000000000 : ℚ),(7281401321/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105768798899/10000000000000 : ℚ),(1057687989/100000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4409164281/2500000000000 : ℚ),(141093257/80000000000 : ℚ)⟩, ⟨(10229653301/10000000000000 : ℚ),(5114826651/5000000000000 : ℚ)⟩, ⟨(7954865675991/10000000000000 : ℚ),(994358209499/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(246370191/5000000000000 : ℚ),(492740383/10000000000000 : ℚ)⟩, ⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-89173512523/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (2035509450997/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-128857199963863/251750000000000000 : ℚ), (-100393926151/209200000000000 : ℚ), (-1266268273613/812500000000 : ℚ)]
          pairSlope := ![(-5353098673813/245849609375000 : ℚ), (-1444729777979/81718750000000 : ℚ), (2078768273613/812500000000 : ℚ)]
          pairLower := ![(-2143/22432 : ℚ), (-109/1396 : ℚ), (147/160 : ℚ)]
          pairUpper := ![(-13/512 : ℚ), (-1/32 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6369536607/10000000000000 : ℚ),(199048019/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(92523156863/10000000000000 : ℚ),(722837163/78125000000 : ℚ)⟩]
          lowerPowers := ![⟨(7841406799/5000000000000 : ℚ),(15682813599/10000000000000 : ℚ)⟩, ⟨(4502544081/5000000000000 : ℚ),(9005088163/10000000000000 : ℚ)⟩, ⟨(3960615863193/5000000000000 : ℚ),(7921231726387/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(102516043/2500000000000 : ℚ),(410064173/10000000000000 : ℚ)⟩, ⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-674047737837/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (10730950405551/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(159843787911147/6141530000000000000 : ℚ), (6767638531/227593750000000 : ℚ), (-5203460482684739/3590000000000000 : ℚ)]
            pairSlope := ![(-9927731854403/1499396972656250 : ℚ), (-427029014811/142246093750000 : ℚ), (2740876493/1121875000 : ℚ)]
            pairLower := ![(-19543/358912 : ℚ), (-841/22336 : ℚ), (11799/12800 : ℚ)]
            pairUpper := ![(175/45056 : ℚ), (1/112 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2478116683/1250000000000 : ℚ),(3964986693/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(99360651903/5000000000000 : ℚ),(198721303807/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1932763821/5000000000000 : ℚ),(3865527643/10000000000000 : ℚ)⟩, ⟨(1427692263/10000000000000 : ℚ),(178461533/1250000000000 : ℚ)⟩, ⟨(2006573783107/2500000000000 : ℚ),(8026295132429/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3097923/10000000000000 : ℚ),(774481/2500000000000 : ℚ)⟩, ⟨(29316447/10000000000000 : ℚ),(916139/312500000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-247336459437/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (779193767143/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(207009373247431/9212295000000000000 : ℚ), (913980763853/36415000000000000 : ℚ), (-5340770488099211/3590000000000000 : ℚ)]
            pairSlope := ![(-12876105874082/2249095458984375 : ℚ), (-290381256067/113796875000000 : ℚ), (173966066037/70117187500 : ℚ)]
            pairLower := ![(-19543/358912 : ℚ), (-841/22336 : ℚ), (11799/12800 : ℚ)]
            pairUpper := ![(175/45056 : ℚ), (1/112 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8833444979/5000000000000 : ℚ),(17666889959/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44272373133/2500000000000 : ℚ),(177089492533/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3342019241/10000000000000 : ℚ),(1671009621/5000000000000 : ℚ)⟩, ⟨(1211780991/10000000000000 : ℚ),(9467039/78125000000 : ℚ)⟩, ⟨(3996841176299/5000000000000 : ℚ),(7993682352599/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2347117/10000000000000 : ℚ),(1173559/5000000000000 : ℚ)⟩, ⟨(23155301/10000000000000 : ℚ),(11577651/5000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-858106823789/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (12492670780773/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(285377964571213/4610570000000000000 : ℚ), (6767638531/227593750000000 : ℚ), (-314979329331/195507812500 : ℚ)]
            pairSlope := ![(-15746424293831/4502509765625000 : ℚ), (-427029014811/142246093750000 : ℚ), (510487141831/195507812500 : ℚ)]
            pairLower := ![(-31463/717824 : ℚ), (-841/22336 : ℚ), (24599/25600 : ℚ)]
            pairUpper := ![(41/2816 : ℚ), (1/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3154804499/1250000000000 : ℚ),(25238435993/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(231345755199/10000000000000 : ℚ),(144591097/6250000000 : ℚ)⟩]
            lowerPowers := ![⟨(2151849137/10000000000000 : ℚ),(1075924569/5000000000000 : ℚ)⟩, ⟨(1427692263/10000000000000 : ℚ),(178461533/1250000000000 : ℚ)⟩, ⟨(8979025716337/10000000000000 : ℚ),(4489512858169/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(13722027/1250000000000 : ℚ),(109776217/10000000000000 : ℚ)⟩, ⟨(29316447/10000000000000 : ℚ),(916139/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-316286400917/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (182236032891/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(60581299804727/1152642500000000000 : ℚ), (913980763853/36415000000000000 : ℚ), (-49834456653/30078125000 : ℚ)]
            pairSlope := ![(-6752909846177/2251254882812500 : ℚ), (-290381256067/113796875000000 : ℚ), (79912581653/30078125000 : ℚ)]
            pairLower := ![(-31463/717824 : ℚ), (-841/22336 : ℚ), (24599/25600 : ℚ)]
            pairUpper := ![(41/2816 : ℚ), (1/112 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11295942889/5000000000000 : ℚ),(22591885779/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51771600253/2500000000000 : ℚ),(207086401013/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1840352129/10000000000000 : ℚ),(184035213/1000000000000 : ℚ)⟩, ⟨(1211780991/10000000000000 : ℚ),(9467039/78125000000 : ℚ)⟩, ⟨(896113643851/1000000000000 : ℚ),(8961136438511/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(17770343/2000000000000 : ℚ),(22212929/2500000000000 : ℚ)⟩, ⟨(23155301/10000000000000 : ℚ),(11577651/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-220203646621/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (5305452912513/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-10481542950867/15388437500000000 : ℚ), (-5213343497287/8903250000000000 : ℚ), (-31517253029/20751953125 : ℚ)]
          pairSlope := ![(-1565817428916/60111083984375 : ℚ), (-5757733818011/278226562500000 : ℚ), (52269206154/20751953125 : ℚ)]
          pairLower := ![(-1093/11232 : ℚ), (-11/140 : ℚ), (971/1056 : ℚ)]
          pairUpper := ![(-59/2048 : ℚ), (-745/22432 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80957223/125000000000 : ℚ),(6476577841/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98249128009/10000000000000 : ℚ),(9824912801/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18537035487/10000000000000 : ℚ),(579282359/312500000000 : ℚ)⟩, ⟨(10404340423/10000000000000 : ℚ),(1300542553/1250000000000 : ℚ)⟩, ⟨(7972588367359/10000000000000 : ℚ),(3114292331/3906250000 : ℚ)⟩]
          upperPowers := ![⟨(692962223/10000000000000 : ℚ),(43310139/625000000000 : ℚ)⟩, ⟨(1017368639/10000000000000 : ℚ),(3179277/31250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-79145179719/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (1886697307407/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-60214864749931/98486000000000000 : ℚ), (-464893020719/890325000000000 : ℚ), (-41443680043747/26562500000000 : ℚ)]
          pairSlope := ![(-1117465132797/48088867187500 : ℚ), (-2546618504969/139113281250000 : ℚ), (68006180043747/26562500000000 : ℚ)]
          pairLower := ![(-1093/11232 : ℚ), (-11/140 : ℚ), (971/1056 : ℚ)]
          pairUpper := ![(-59/2048 : ℚ), (-745/22432 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5653227121/10000000000000 : ℚ),(2826613561/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42879484259/5000000000000 : ℚ),(85758968519/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(8249325477/5000000000000 : ℚ),(3299730191/2000000000000 : ℚ)⟩, ⟨(9161736271/10000000000000 : ℚ),(572608517/625000000000 : ℚ)⟩, ⟨(396960333267/500000000000 : ℚ),(7939206665341/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(580344219/10000000000000 : ℚ),(29017211/500000000000 : ℚ)⟩, ⟨(858109599/10000000000000 : ℚ),(1072637/12500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-625190174601/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (10234410411393/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(214037652339777/36036310000000000000 : ℚ), (1027171095271/42217500000000000 : ℚ), (-1842734365330867/1270000000000000 : ℚ)]
            pairSlope := ![(-32450535101556/4398963623046875 : ℚ), (-13656966821/4221750000000 : ℚ), (121280976297/49609375000 : ℚ)]
            pairLower := ![(-10093/179712 : ℚ), (-61/1600 : ℚ), (1417/1536 : ℚ)]
            pairUpper := ![(145/180224 : ℚ), (79/11216 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1838794631/1000000000000 : ℚ),(18387946311/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(189526118729/10000000000000 : ℚ),(18952611873/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2101196327/5000000000000 : ℚ),(840478531/2000000000000 : ℚ)⟩, ⟨(738306353/5000000000000 : ℚ),(1476612707/10000000000000 : ℚ)⟩, ⟨(2010862253707/2500000000000 : ℚ),(8043449014829/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(11039/2500000000000 : ℚ),(44157/10000000000000 : ℚ)⟩, ⟨(15453631/10000000000000 : ℚ),(241463/156250000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-45817824701/16000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (3710521544521/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(46327777140887/9009077500000000000 : ℚ), (10423058251559/506610000000000000 : ℚ), (-1891397263615771/1270000000000000 : ℚ)]
            pairSlope := ![(-28099260804186/4398963623046875 : ℚ), (-87065835433/31663125000000 : ℚ), (1539593244537/620117187500 : ℚ)]
            pairLower := ![(-10093/179712 : ℚ), (-61/1600 : ℚ), (1417/1536 : ℚ)]
            pairUpper := ![(145/180224 : ℚ), (79/11216 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(818175441/500000000000 : ℚ),(16363508821/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(33732014041/2000000000000 : ℚ),(84330035103/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(727777767/2000000000000 : ℚ),(909722209/2500000000000 : ℚ)⟩, ⟨(313521337/2500000000000 : ℚ),(1254085349/10000000000000 : ℚ)⟩, ⟨(4005541626231/5000000000000 : ℚ),(8011083252463/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(15461/5000000000000 : ℚ),(30923/10000000000000 : ℚ)⟩, ⟨(6031009/5000000000000 : ℚ),(12062019/10000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-798304763301/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (11937191325237/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(39028130510171/750400000000000000 : ℚ), (1027171095271/42217500000000000 : ℚ), (-53520267851/33203125000 : ℚ)]
            pairSlope := ![(-3022637555223/732812500000000 : ℚ), (-13656966821/4221750000000 : ℚ), (86723392851/33203125000 : ℚ)]
            pairLower := ![(-5471/119808 : ℚ), (-61/1600 : ℚ), (2953/3072 : ℚ)]
            pairUpper := ![(127/11264 : ℚ), (79/11216 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1173977593/500000000000 : ℚ),(23479551861/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44211819723/2000000000000 : ℚ),(27632387327/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(600908613/2500000000000 : ℚ),(2403634453/10000000000000 : ℚ)⟩, ⟨(738306353/5000000000000 : ℚ),(1476612707/10000000000000 : ℚ)⟩, ⟨(2247056770851/2500000000000 : ℚ),(1797645416681/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(55042723/10000000000000 : ℚ),(13760681/2500000000000 : ℚ)⟩, ⟨(15453631/10000000000000 : ℚ),(241463/156250000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-58770164367/16000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (4347505559903/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(593843112647/13400000000000000 : ℚ), (10423058251559/506610000000000000 : ℚ), (-963210885143/581054687500 : ℚ)]
            pairSlope := ![(-46330189191/13085937500000 : ℚ), (-87065835433/31663125000000 : ℚ), (1544265572643/581054687500 : ℚ)]
            pairLower := ![(-5471/119808 : ℚ), (-61/1600 : ℚ), (2953/3072 : ℚ)]
            pairUpper := ![(127/11264 : ℚ), (79/11216 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4197868883/2000000000000 : ℚ),(655917013/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98806944543/5000000000000 : ℚ),(197613889087/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(257488287/1250000000000 : ℚ),(2059906297/10000000000000 : ℚ)⟩, ⟨(313521337/2500000000000 : ℚ),(1254085349/10000000000000 : ℚ)⟩, ⟨(8970489618237/10000000000000 : ℚ),(4485244809119/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(687267/156250000000 : ℚ),(43985089/10000000000000 : ℚ)⟩, ⟨(6031009/5000000000000 : ℚ),(12062019/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell010RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0101Data) reserveBounds (by decide +kernel)

private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  covered_rational_split 1 cell0100Proof cell0101Proof

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (1/2 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 1 (1/2 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 1 (1/4 : ℚ)
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2124268422843/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (4421303740881/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(52630362782857/264828750000000000 : ℚ), (-2978340095383/23510000000000000 : ℚ), (-732349586760150847/497410000000000000 : ℚ)]
          pairSlope := ![(3418087425173/331035937500000 : ℚ), (714532700123/36734375000000 : ℚ), (47938283982477/19430078125000 : ℚ)]
          pairLower := ![(-7/400 : ℚ), (1/152 : ℚ), (46587/50176 : ℚ)]
          pairUpper := ![(6911/89344 : ℚ), (133/1408 : ℚ), (1549/1600 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62478483023/10000000000000 : ℚ),(3904905189/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(409379976007/10000000000000 : ℚ),(51172497001/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(180385959/10000000000000 : ℚ),(4509649/250000000000 : ℚ)⟩, ⟨(6426763/5000000000000 : ℚ),(12853527/10000000000000 : ℚ)⟩, ⟨(8184186390007/10000000000000 : ℚ),(1023023298751/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(155848949/156250000000 : ℚ),(9974332737/10000000000000 : ℚ)⟩, ⟨(17106937261/10000000000000 : ℚ),(8553468631/5000000000000 : ℚ)⟩, ⟨(458125935809/500000000000 : ℚ),(9162518716181/10000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-31849212417/3200000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (1639681386783/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(73700729235991/423726000000000000 : ℚ), (-331311929369/2938750000000000 : ℚ), (-150378423113759281/99482000000000000 : ℚ)]
          pairSlope := ![(301147598249/33103593750000 : ℚ), (3175376964771/183671875000000 : ℚ), (24348518643113/9715039062500 : ℚ)]
          pairLower := ![(-7/400 : ℚ), (1/152 : ℚ), (46587/50176 : ℚ)]
          pairUpper := ![(6911/89344 : ℚ), (133/1408 : ℚ), (1549/1600 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8886499/1562500000 : ℚ),(56873593601/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46581857579/1250000000000 : ℚ),(372654860633/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(36837881/2500000000000 : ℚ),(5894061/400000000000 : ℚ)⟩, ⟨(9998391/10000000000000 : ℚ),(1249799/1250000000000 : ℚ)⟩, ⟨(2038468269561/2500000000000 : ℚ),(1630774615649/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4388111267/5000000000000 : ℚ),(1755244507/2000000000000 : ℚ)⟩, ⟨(1520318961/1000000000000 : ℚ),(15203189611/10000000000000 : ℚ)⟩, ⟨(4573845082859/5000000000000 : ℚ),(9147690165719/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-358251770573/40000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (19856176514109/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3889888815851/105482500000000000 : ℚ), (-2654362161777/51290000000000000 : ℚ), (-7091289918478/4381103515625 : ℚ)]
            pairSlope := ![(3039226948877/659265625000000 : ℚ), (161517094167/20035156250000 : ℚ), (11472393434103/4381103515625 : ℚ)]
            pairLower := ![(-17/2240 : ℚ), (1/152 : ℚ), (96763/100352 : ℚ)]
            pairUpper := ![(259/5584 : ℚ), (307/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(26342041953/5000000000000 : ℚ),(52684083907/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(367706972483/10000000000000 : ℚ),(91926743121/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(18903509/10000000000000 : ℚ),(1890351/1000000000000 : ℚ)⟩, ⟨(6426763/5000000000000 : ℚ),(12853527/10000000000000 : ℚ)⟩, ⟨(9063478087011/10000000000000 : ℚ),(2265869521753/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2507013987/10000000000000 : ℚ),(626753497/2500000000000 : ℚ)⟩, ⟨(3876898841/10000000000000 : ℚ),(1938449421/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-5354344789/640000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (7340631521223/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(6647007655573/210965000000000000 : ℚ), (-287688806193/6411250000000000 : ℚ), (-29173133690223/17524414062500 : ℚ)]
            pairSlope := ![(5216704974327/1318531250000000 : ℚ), (349242592501/50087890625000 : ℚ), (46697547752723/17524414062500 : ℚ)]
            pairLower := ![(-17/2240 : ℚ), (1/152 : ℚ), (96763/100352 : ℚ)]
            pairUpper := ![(259/5584 : ℚ), (307/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(478066499/100000000000 : ℚ),(47806649901/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(166832534573/5000000000000 : ℚ),(333665069147/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1851239/1250000000000 : ℚ),(14809913/10000000000000 : ℚ)⟩, ⟨(9998391/10000000000000 : ℚ),(1249799/1250000000000 : ℚ)⟩, ⟨(2261747205343/2500000000000 : ℚ),(9046988821373/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2150178301/10000000000000 : ℚ),(1075089151/5000000000000 : ℚ)⟩, ⟨(3352032769/10000000000000 : ℚ),(335203277/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3253858057781/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (28914851756367/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-566841274096081/835190000000000000 : ℚ), (-69059500872581/58903750000000000 : ℚ), (-27270250938493/16813964843750 : ℚ)]
            pairSlope := ![(15318701896407/652492187500000 : ℚ), (56182963636679/1840742187500000 : ℚ), (44084215782243/16813964843750 : ℚ)]
            pairLower := ![(149/4480 : ℚ), (527/11248 : ℚ), (193817/200704 : ℚ)]
            pairUpper := ![(121/1396 : ℚ), (133/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4785085379/500000000000 : ℚ),(95701707581/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53546021771/1000000000000 : ℚ),(535460217711/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(510648771/5000000000000 : ℚ),(1021297543/10000000000000 : ℚ)⟩, ⟨(515246827/2000000000000 : ℚ),(322029267/1250000000000 : ℚ)⟩, ⟨(2275080531723/2500000000000 : ℚ),(9100322126893/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(169527393/125000000000 : ℚ),(13562191441/10000000000000 : ℚ)⟩, ⟨(17106937261/10000000000000 : ℚ),(8553468631/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-245859696983/16000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (10808352866069/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-253663119645091/417595000000000000 : ℚ), (-249184277089731/235615000000000000 : ℚ), (-2804806873359/1681396484375 : ℚ)]
            pairSlope := ![(13607168495473/652492187500000 : ℚ), (20094245173541/736296875000000 : ℚ), (4486203357734/1681396484375 : ℚ)]
            pairLower := ![(149/4480 : ℚ), (527/11248 : ℚ), (193817/200704 : ℚ)]
            pairUpper := ![(121/1396 : ℚ), (133/1408 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17561406927/2000000000000 : ℚ),(21951758659/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(491288766639/10000000000000 : ℚ),(6141109583/125000000000 : ℚ)⟩]
            lowerPowers := ![⟨(861484959/10000000000000 : ℚ),(5384281/62500000000 : ℚ)⟩, ⟨(88426429/400000000000 : ℚ),(1105330363/5000000000000 : ℚ)⟩, ⟨(9084448294339/10000000000000 : ℚ),(454222414717/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(12001205381/10000000000000 : ℚ),(6000602691/5000000000000 : ℚ)⟩, ⟨(1520318961/1000000000000 : ℚ),(15203189611/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2116947793763/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (22058520827247/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(236343072302283/1206620000000000000 : ℚ), (-228456352551/2435000000000000 : ℚ), (-4981221021010501/3390000000000000 : ℚ)]
          pairSlope := ![(52511453048243/4713359375000000 : ℚ), (1113923192499/60875000000000 : ℚ), (40787972551/16552734375 : ℚ)]
          pairLower := ![(-2917/179456 : ℚ), (29/5616 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(143/1792 : ℚ), (43/468 : ℚ), (24767/25600 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62263170403/10000000000000 : ℚ),(15565792601/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40849112643/1000000000000 : ℚ),(408491126431/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(29557779/2000000000000 : ℚ),(4618403/312500000000 : ℚ)⟩, ⟨(835471/1250000000000 : ℚ),(6683769/10000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1356140543/1250000000000 : ℚ),(2169824869/2000000000000 : ℚ)⟩, ⟨(15874535513/10000000000000 : ℚ),(7937267757/5000000000000 : ℚ)⟩, ⟨(571597475729/625000000000 : ℚ),(1829111922333/2000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-793435626029/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (8180083519861/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4145585762669/24132400000000000 : ℚ), (-405913604063/4870000000000000 : ℚ), (-15341863300937687/10170000000000000 : ℚ)]
          pairSlope := ![(579058420549/58916992187500 : ℚ), (4943230979193/304375000000000 : ℚ), (994368559957/397265625000 : ℚ)]
          pairLower := ![(-2917/179456 : ℚ), (29/5616 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(143/1792 : ℚ), (43/468 : ℚ), (24767/25600 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(28336986643/5000000000000 : ℚ),(56673973287/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14872879127/400000000000 : ℚ),(5809718409/156250000000 : ℚ)⟩]
          lowerPowers := ![⟨(60139627/5000000000000 : ℚ),(24055851/2000000000000 : ℚ)⟩, ⟨(5136531/10000000000000 : ℚ),(1284133/2500000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4780403907/5000000000000 : ℚ),(1912161563/2000000000000 : ℚ)⟩, ⟨(7044207837/5000000000000 : ℚ),(563536627/400000000000 : ℚ)⟩, ⟨(1826089050839/2000000000000 : ℚ),(2282611313549/2500000000000 : ℚ)⟩] }
      )
      (.split 0 (253/256 : ℚ)
        (.split 2 (-7/64 : ℚ)
          (.cell
            { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1836613115363/200000000000000 : ℚ)]
              slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (4034251576917/40000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(15458029566677/544178000000000000 : ℚ), (-1887543659441/36721250000000000 : ℚ), (-73068507212/45166015625 : ℚ)]
              pairSlope := ![(228615401161/42513906250000 : ℚ), (17252509124331/2295078125000000 : ℚ), (118234522837/45166015625 : ℚ)]
              pairLower := ![(-3695/716288 : ℚ), (79/11216 : ℚ), (987/1024 : ℚ)]
              pairUpper := ![(11/224 : ℚ), (97/1872 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54018032803/10000000000000 : ℚ),(13504508201/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(373541812677/10000000000000 : ℚ),(186770906339/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(6665339/10000000000000 : ℚ),(333267/500000000000 : ℚ)⟩, ⟨(15453631/10000000000000 : ℚ),(241463/156250000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(91398827/312500000000 : ℚ),(584952493/2000000000000 : ℚ)⟩, ⟨(3381099119/10000000000000 : ℚ),(42263739/125000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-137311456147/16000000000000 : ℚ)]
              slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (7460567772273/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(33164057864159/1360445000000000000 : ℚ), (-3266501814933/73442500000000000 : ℚ), (-601193126179/361328125000 : ℚ)]
              pairSlope := ![(24585464414819/5314238281250000 : ℚ), (23816879968401/3672125000000000 : ℚ), (962521251179/361328125000 : ℚ)]
              pairLower := ![(-3695/716288 : ℚ), (79/11216 : ℚ), (987/1024 : ℚ)]
              pairUpper := ![(11/224 : ℚ), (97/1872 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9807961153/2000000000000 : ℚ),(24519902883/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(339116716921/10000000000000 : ℚ),(169558358461/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2561053/5000000000000 : ℚ),(5122107/10000000000000 : ℚ)⟩, ⟨(6031009/5000000000000 : ℚ),(12062019/10000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2515636189/10000000000000 : ℚ),(251563619/1000000000000 : ℚ)⟩, ⟨(728989387/2500000000000 : ℚ),(2915957549/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-26536441767/1600000000000 : ℚ)]
              slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (29267185314987/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-4146028367195267/5384510000000000000 : ℚ), (-133328714838609/117007000000000000 : ℚ), (-140499076361/86669921875 : ℚ)]
              pairSlope := ![(65939478175893/2629155273437500 : ℚ), (542607724210617/18282343750000000 : ℚ), (227168998236/86669921875 : ℚ)]
              pairLower := ![(50987/1432576 : ℚ), (1061/22432 : ℚ), (1977/2048 : ℚ)]
              pairUpper := ![(5/56 : ℚ), (43/468 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(97560447671/10000000000000 : ℚ),(12195055959/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13549622831/250000000000 : ℚ),(541984913241/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(12263737/100000000000 : ℚ),(1226373701/10000000000000 : ℚ)⟩, ⟨(2642943911/10000000000000 : ℚ),(330367989/1250000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(7346514551/5000000000000 : ℚ),(14693029103/10000000000000 : ℚ)⟩, ⟨(15874535513/10000000000000 : ℚ),(7937267757/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1253620685083/80000000000000 : ℚ)]
              slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (10943952711219/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1859004791340423/2692255000000000000 : ℚ), (-1201743186750147/1170070000000000000 : ℚ), (-578020699841/346679687500 : ℚ)]
              pairSlope := ![(187762373953/8413296875000 : ℚ), (969394806503721/36564687500000000 : ℚ), (924700387341/346679687500 : ℚ)]
              pairLower := ![(50987/1432576 : ℚ), (1061/22432 : ℚ), (1977/2048 : ℚ)]
              pairUpper := ![(5/56 : ℚ), (43/468 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(89544334647/10000000000000 : ℚ),(11193041831/1250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124363098991/2500000000000 : ℚ),(99490479193/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(259495557/2500000000000 : ℚ),(1037982229/10000000000000 : ℚ)⟩, ⟨(2268978161/10000000000000 : ℚ),(1134489081/5000000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(7044207837/5000000000000 : ℚ),(563536627/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.split 2 (-7/64 : ℚ)
          (.cell
            { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1742209362757/200000000000000 : ℚ)]
              slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (31219326477/320000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(765475315961/24026250000000000 : ℚ), (-59025827971517/1742570000000000000 : ℚ), (-73068507212/45166015625 : ℚ)]
              pairSlope := ![(115302603329/23463134765625 : ℚ), (14570257274937/2178212500000000 : ℚ), (118234522837/45166015625 : ℚ)]
              pairLower := ![(-2245/358912 : ℚ), (29/5616 : ℚ), (987/1024 : ℚ)]
              pairUpper := ![(1061/22432 : ℚ), (1109/22480 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12810362961/2500000000000 : ℚ),(10248290369/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(361334797187/10000000000000 : ℚ),(90333699297/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(11215447/10000000000000 : ℚ),(1401931/1250000000000 : ℚ)⟩, ⟨(835471/1250000000000 : ℚ),(6683769/10000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(2642943911/10000000000000 : ℚ),(330367989/1250000000000 : ℚ)⟩, ⟨(740295577/2500000000000 : ℚ),(2961182309/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-650631437579/80000000000000 : ℚ)]
              slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (7209714208279/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(2620792082197/96105000000000000 : ℚ), (-101800290186677/3485140000000000000 : ℚ), (-601193126179/361328125000 : ℚ)]
              pairSlope := ![(1584453464083/375410156250000 : ℚ), (10030412598219/1742570000000000 : ℚ), (962521251179/361328125000 : ℚ)]
              pairLower := ![(-2245/358912 : ℚ), (29/5616 : ℚ), (987/1024 : ℚ)]
              pairUpper := ![(1061/22432 : ℚ), (1109/22480 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46473674111/10000000000000 : ℚ),(363075579/78125000000 : ℚ)⟩]
              anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163857141097/5000000000000 : ℚ),(65542856439/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(4351089/5000000000000 : ℚ),(8702179/10000000000000 : ℚ)⟩, ⟨(5136531/10000000000000 : ℚ),(1284133/2500000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2268978161/10000000000000 : ℚ),(1134489081/5000000000000 : ℚ)⟩, ⟨(318443157/1250000000000 : ℚ),(2547545257/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3185248591937/200000000000000 : ℚ)]
              slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (28529461668663/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-54887616585803/76110000000000000 : ℚ), (-453563072743689/434043125000000000 : ℚ), (-140499076361/86669921875 : ℚ)]
              pairSlope := ![(1795270507663/74326171875000 : ℚ), (305993735317647/10851078125000000 : ℚ), (227168998236/86669921875 : ℚ)]
              pairLower := ![(24793/717824 : ℚ), (511/11232 : ℚ), (1977/2048 : ℚ)]
              pairUpper := ![(491/5608 : ℚ), (503/5620 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46841891057/5000000000000 : ℚ),(18736756423/2000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(264161682117/5000000000000 : ℚ),(105664672847/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(226188219/2000000000000 : ℚ),(141367637/1250000000000 : ℚ)⟩, ⟨(2379590763/10000000000000 : ℚ),(594897691/2500000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(1393600891/1000000000000 : ℚ),(13936008911/10000000000000 : ℚ)⟩, ⟨(14789228111/10000000000000 : ℚ),(924326757/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1202903202057/80000000000000 : ℚ)]
              slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (10660086477271/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-122916331363193/190275000000000000 : ℚ), (-816393377032343/868086250000000000 : ℚ), (-578020699841/346679687500 : ℚ)]
              pairSlope := ![(3989542886371/185815429687500 : ℚ), (1091756260367253/43404312500000000 : ℚ), (924700387341/346679687500 : ℚ)]
              pairLower := ![(24793/717824 : ℚ), (511/11232 : ℚ), (1977/2048 : ℚ)]
              pairUpper := ![(491/5608 : ℚ), (503/5620 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10740207161/1250000000000 : ℚ),(85921657289/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48454938533/1000000000000 : ℚ),(484549385331/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(955774723/10000000000000 : ℚ),(238943681/2500000000000 : ℚ)⟩, ⟨(509730327/2500000000000 : ℚ),(2038921309/10000000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(2467641613/2000000000000 : ℚ),(6169104033/5000000000000 : ℚ)⟩, ⟨(13108019871/10000000000000 : ℚ),(409625621/312500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 0 (253/256 : ℚ)
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2154531745323/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (4460858873937/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(934184487430943/5159730000000000000 : ℚ), (-3179657631771/67630000000000000 : ℚ), (-20443448434551/13984375000000 : ℚ)]
          pairSlope := ![(8119687287316/629849853515625 : ℚ), (280406364917/16511230468750 : ℚ), (64405824706/26220703125 : ℚ)]
          pairLower := ![(-2399/179456 : ℚ), (31/11168 : ℚ), (5919/6400 : ℚ)]
          pairUpper := ![(1907/22528 : ℚ), (5/56 : ℚ), (495/512 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63368580743/10000000000000 : ℚ),(7921072593/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(413042488327/10000000000000 : ℚ),(51630311041/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(43587817/5000000000000 : ℚ),(17435127/2000000000000 : ℚ)⟩, ⟨(125067/1000000000000 : ℚ),(1250671/10000000000000 : ℚ)⟩, ⟨(8098127089471/10000000000000 : ℚ),(126533235773/156250000000 : ℚ)⟩]
          upperPowers := ![⟨(6361591153/5000000000000 : ℚ),(12723182307/10000000000000 : ℚ)⟩, ⟨(7346514551/5000000000000 : ℚ),(14693029103/10000000000000 : ℚ)⟩, ⟨(9128620284767/10000000000000 : ℚ),(285269383899/312500000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-807785361457/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (8273921036623/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(2467973180392387/15479190000000000000 : ℚ), (-1409546434439/33815000000000000 : ℚ), (-2686237979522361/1790000000000000 : ℚ)]
          pairSlope := ![(21542991129143/1889549560546875 : ℚ), (7952118344667/528359375000000 : ℚ), (130833471107/52441406250 : ℚ)]
          pairLower := ![(-2399/179456 : ℚ), (31/11168 : ℚ), (5919/6400 : ℚ)]
          pairUpper := ![(1907/22528 : ℚ), (5/56 : ℚ), (495/512 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14424738597/2500000000000 : ℚ),(57698954389/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(188043659923/5000000000000 : ℚ),(376087319847/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(17564619/2500000000000 : ℚ),(70258477/10000000000000 : ℚ)⟩, ⟨(931777/10000000000000 : ℚ),(465889/5000000000000 : ℚ)⟩, ⟨(2016638318971/2500000000000 : ℚ),(1613310655177/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(702841133/625000000000 : ℚ),(11245458129/10000000000000 : ℚ)⟩, ⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(455661052237/500000000000 : ℚ),(9113221044741/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1832632660427/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (20143721455983/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(48785799069339/2276920000000000000 : ℚ), (-78734016117/4527500000000000 : ℚ), (-606705044787/375781250000 : ℚ)]
            pairSlope := ![(1195242159309/177884375000000 : ℚ), (3571069656371/565937500000000 : ℚ), (982486294787/375781250000 : ℚ)]
            pairLower := ![(-1135/358912 : ℚ), (31/11168 : ℚ), (12319/12800 : ℚ)]
            pairUpper := ![(307/5632 : ℚ), (11/224 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53900960599/10000000000000 : ℚ),(269504803/50000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(186515939407/5000000000000 : ℚ),(74606375763/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(889183/5000000000000 : ℚ),(1778367/10000000000000 : ℚ)⟩, ⟨(125067/1000000000000 : ℚ),(1250671/10000000000000 : ℚ)⟩, ⟨(2254378426303/2500000000000 : ℚ),(9017513705213/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3876898841/10000000000000 : ℚ),(1938449421/5000000000000 : ℚ)⟩, ⟨(91398827/312500000000 : ℚ),(584952493/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-685041794427/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (1490016754919/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(21068563303083/1138460000000000000 : ℚ), (-33894747343/2263750000000000 : ℚ), (-623958132713/375781250000 : ℚ)]
            pairSlope := ![(12918620696201/2223554687500000 : ℚ), (1535855719629/282968750000000 : ℚ), (999739382713/375781250000 : ℚ)]
            pairLower := ![(-1135/358912 : ℚ), (31/11168 : ℚ), (12319/12800 : ℚ)]
            pairUpper := ![(307/5632 : ℚ), (11/224 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48931556743/10000000000000 : ℚ),(6116444593/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(84660042893/2500000000000 : ℚ),(338640171573/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1333587/10000000000000 : ℚ),(333397/2500000000000 : ℚ)⟩, ⟨(931777/10000000000000 : ℚ),(465889/5000000000000 : ℚ)⟩, ⟨(4500130308643/5000000000000 : ℚ),(9000260617287/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3352032769/10000000000000 : ℚ),(335203277/1000000000000 : ℚ)⟩, ⟨(2515636189/10000000000000 : ℚ),(251563619/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3311517951261/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (29236414186701/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-105592215313877/118345000000000000 : ℚ), (-14071656448601/14410000000000000 : ℚ), (-583347721591/360546875000 : ℚ)]
            pairSlope := ![(60508694781271/2195854492187500 : ℚ), (30838772462771/1125781250000000 : ℚ), (943894596591/360546875000 : ℚ)]
            pairLower := ![(26923/717824 : ℚ), (965/22336 : ℚ), (24677/25600 : ℚ)]
            pairUpper := ![(133/1408 : ℚ), (5/56 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243493967/25000000000 : ℚ),(97397586801/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(541415077531/10000000000000 : ℚ),(135353769383/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1412813339/10000000000000 : ℚ),(70640667/500000000000 : ℚ)⟩, ⟨(413941681/2000000000000 : ℚ),(1034854203/5000000000000 : ℚ)⟩, ⟨(566006587713/625000000000 : ℚ),(9056105403409/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(17106937261/10000000000000 : ℚ),(8553468631/5000000000000 : ℚ)⟩, ⟨(7346514551/5000000000000 : ℚ),(14693029103/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1251489253837/80000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (10932108147169/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-37981465714109/47338000000000000 : ℚ), (-6326527092653/7205000000000000 : ℚ), (-149989950089/90136718750 : ℚ)]
            pairSlope := ![(107986926039399/4391708984375000 : ℚ), (1374475317159/56289062500000 : ℚ), (240126668839/90136718750 : ℚ)]
            pairLower := ![(26923/717824 : ℚ), (965/22336 : ℚ), (24677/25600 : ℚ)]
            pairUpper := ![(133/1408 : ℚ), (5/56 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44696044779/5000000000000 : ℚ),(89392089559/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(496914006689/10000000000000 : ℚ),(49691400669/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1198919601/10000000000000 : ℚ),(599459801/5000000000000 : ℚ)⟩, ⟨(1768826593/10000000000000 : ℚ),(884413297/5000000000000 : ℚ)⟩, ⟨(9039493324643/10000000000000 : ℚ),(2259873331161/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1520318961/1000000000000 : ℚ),(15203189611/10000000000000 : ℚ)⟩, ⟨(13021182853/10000000000000 : ℚ),(6510591427/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-2058155800617/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (21670793793423/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2910124415152369/15313855000000000000 : ℚ), (-126733560236543/3345870000000000000 : ℚ), (-5099829647887017/3485000000000000 : ℚ)]
          pairSlope := ![(44354861382546/3738734130859375 : ℚ), (68380208199443/4182337500000000 : ℚ), (16729603670967/6806640625000 : ℚ)]
          pairLower := ![(-1349/89856 : ℚ), (13/5600 : ℚ), (7819/8448 : ℚ)]
          pairUpper := ![(7373/90112 : ℚ), (491/5608 : ℚ), (495/512 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(30266997067/5000000000000 : ℚ),(12106798827/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(200655498087/5000000000000 : ℚ),(16052439847/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(119249109/10000000000000 : ℚ),(11924911/1000000000000 : ℚ)⟩, ⟨(771861/10000000000000 : ℚ),(385931/5000000000000 : ℚ)⟩, ⟨(8114704910769/10000000000000 : ℚ),(811470491077/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2321433939/2000000000000 : ℚ),(362724053/312500000000 : ℚ)⟩, ⟨(1393600891/1000000000000 : ℚ),(13936008911/10000000000000 : ℚ)⟩, ⟨(9128620284767/10000000000000 : ℚ),(285269383899/312500000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-770998049833/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (8032110123323/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(5113388078817147/30627710000000000000 : ℚ), (-56121101207429/1672935000000000000 : ℚ), (-10470659600239773/6970000000000000 : ℚ)]
          pairSlope := ![(39169732251078/3738734130859375 : ℚ), (3783799393381/261396093750000 : ℚ), (679699986603/272265625000 : ℚ)]
          pairLower := ![(-1349/89856 : ℚ), (13/5600 : ℚ), (7819/8448 : ℚ)]
          pairUpper := ![(7373/90112 : ℚ), (491/5608 : ℚ), (495/512 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6883911159/1250000000000 : ℚ),(55071289273/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45636989337/1250000000000 : ℚ),(365095914697/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(12083379/1250000000000 : ℚ),(96667033/10000000000000 : ℚ)⟩, ⟨(569937/10000000000000 : ℚ),(284969/5000000000000 : ℚ)⟩, ⟨(808337258019/1000000000000 : ℚ),(8083372580191/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1024163783/1000000000000 : ℚ),(10241637831/10000000000000 : ℚ)⟩, ⟨(2467641613/2000000000000 : ℚ),(6169104033/5000000000000 : ℚ)⟩, ⟨(455661052237/500000000000 : ℚ),(9113221044741/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1739458583067/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (19492675943733/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(8728661698743/296698000000000000 : ℚ), (-11970916196603/882810000000000000 : ℚ), (-9922146784321/6142578125000 : ℚ)]
            pairSlope := ![(4240852733403/724360351562500 : ℚ), (259302764987/44140500000000 : ℚ), (16064724909321/6142578125000 : ℚ)]
            pairLower := ![(-295/59904 : ℚ), (13/5600 : ℚ), (16267/16896 : ℚ)]
            pairUpper := ![(1157/22528 : ℚ), (1061/22432 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(51160546559/10000000000000 : ℚ),(39969177/7812500000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(360975480439/10000000000000 : ℚ),(9024387011/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2940077/5000000000000 : ℚ),(1176031/2000000000000 : ℚ)⟩, ⟨(771861/10000000000000 : ℚ),(385931/5000000000000 : ℚ)⟩, ⟨(361055212341/400000000000 : ℚ),(4513190154263/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3301026023/10000000000000 : ℚ),(412628253/1250000000000 : ℚ)⟩, ⟨(2642943911/10000000000000 : ℚ),(330367989/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-649585145157/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (7202334002039/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(37546643063889/1483490000000000000 : ℚ), (-5142843688039/441405000000000000 : ℚ), (-4081758894799/2457031250000 : ℚ)]
            pairSlope := ![(3656532586707/724360351562500 : ℚ), (347846223599/68969531250000 : ℚ), (6538790144799/2457031250000 : ℚ)]
            pairLower := ![(-295/59904 : ℚ), (13/5600 : ℚ), (16267/16896 : ℚ)]
            pairUpper := ![(1157/22528 : ℚ), (1061/22432 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(23199469469/5000000000000 : ℚ),(46398938939/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(163689409137/5000000000000 : ℚ),(13095152731/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(56353/125000000000 : ℚ),(4508241/10000000000000 : ℚ)⟩, ⟨(569937/10000000000000 : ℚ),(284969/5000000000000 : ℚ)⟩, ⟨(2252318555121/2500000000000 : ℚ),(1801854844097/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2845636901/10000000000000 : ℚ),(1422818451/5000000000000 : ℚ)⟩, ⟨(2268978161/10000000000000 : ℚ),(1134489081/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3181392538513/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (5701542167583/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-294677589387079/366545000000000000 : ℚ), (-3295130184038669/3516210000000000000 : ℚ), (-280587121687/173339843750 : ℚ)]
            pairSlope := ![(18562913893953/715908203125000 : ℚ), (58502258909437/2197631250000000 : ℚ), (453926965437/173339843750 : ℚ)]
            pairLower := ![(4291/119808 : ℚ), (479/11200 : ℚ), (32585/33792 : ℚ)]
            pairUpper := ![(515/5632 : ℚ), (491/5608 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(46785184389/5000000000000 : ℚ),(93570368779/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8248758923/156250000000 : ℚ),(527920571073/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(311843207/2500000000000 : ℚ),(1247372829/10000000000000 : ℚ)⟩, ⟨(2013804119/10000000000000 : ℚ),(50345103/250000000000 : ℚ)⟩, ⟨(9064635343947/10000000000000 : ℚ),(2266158835987/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(15670771347/10000000000000 : ℚ),(3917692837/2500000000000 : ℚ)⟩, ⟨(1393600891/1000000000000 : ℚ),(13936008911/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-240284004007/16000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (10651720296239/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-264512724579013/366545000000000000 : ℚ), (-1480230798376907/1758105000000000000 : ℚ), (-1154319620437/693359375000 : ℚ)]
            pairSlope := ![(4133896637013/178977050781250 : ℚ), (13025669789321/549407812500000 : ℚ), (1847678995437/693359375000 : ℚ)]
            pairLower := ![(4291/119808 : ℚ), (479/11200 : ℚ), (32585/33792 : ℚ)]
            pairUpper := ![(515/5632 : ℚ), (491/5608 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17163143143/2000000000000 : ℚ),(21453928929/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(242084552187/5000000000000 : ℚ),(774670567/16000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1056087529/10000000000000 : ℚ),(105608753/1000000000000 : ℚ)⟩, ⟨(1720176853/10000000000000 : ℚ),(860088427/5000000000000 : ℚ)⟩, ⟨(4524082682993/5000000000000 : ℚ),(9048165365987/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(111234009/80000000000 : ℚ),(6952125563/5000000000000 : ℚ)⟩, ⟨(2467641613/2000000000000 : ℚ),(6169104033/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 2 (-5/32 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (-5/32 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 3 (7/8 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (7/8 : ℚ)

private def cell100Data : CertificateTree :=
  (.cell
    { offset := ![(-919327040113/40000000000000 : ℚ), (-170493034225413/200000000000000 : ℚ), (-17/10 : ℚ), (-180821248639/200000000000000 : ℚ)]
      slope := ![(-35941111432047/200000000000000 : ℚ), (349661850772419/200000000000000 : ℚ), (27/10 : ℚ), (4686427273851/200000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(-18949273552201/49390000000000000 : ℚ), (493763041371/4930000000000000 : ℚ), (-211757733311157/173750000000000 : ℚ)]
      pairSlope := ![(-17089865506/548095703125 : ℚ), (-118079981327/9628906250000 : ℚ), (3812522676221/1737500000000 : ℚ)]
      pairLower := ![(-43/352 : ℚ), (-7/88 : ℚ), (659/784 : ℚ)]
      pairUpper := ![(-565/45056 : ℚ), (45/5632 : ℚ), (1457/1568 : ℚ)]
      anchorPowers := ![⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(1253625251657/2500000000000 : ℚ),(5014501006629/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5318272017/10000000000000 : ℚ),(2659136009/5000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(66557613763/1000000000000 : ℚ),(665576137631/10000000000000 : ℚ)⟩, ⟨(1618804864687/2500000000000 : ℚ),(6475219458749/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5424105641/625000000000 : ℚ),(86785690257/10000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(8563270193/2500000000000 : ℚ),(34253080773/10000000000000 : ℚ)⟩, ⟨(5378132499/5000000000000 : ℚ),(10756264999/10000000000000 : ℚ)⟩, ⟨(1251316714829/2000000000000 : ℚ),(3128291787073/5000000000000 : ℚ)⟩]
      upperPowers := ![⟨(114609/15625000000 : ℚ),(73349761/10000000000000 : ℚ)⟩, ⟨(21721241/10000000000000 : ℚ),(10860621/5000000000000 : ℚ)⟩, ⟨(820174820487/1000000000000 : ℚ),(8201748204871/10000000000000 : ℚ)⟩] }
    { offset := ![(-1747742012783/80000000000000 : ℚ), (-69311359929389/80000000000000 : ℚ), (-7/4 : ℚ), (-64753717123/80000000000000 : ℚ)]
      slope := ![(-13520993153701/80000000000000 : ℚ), (28129099558439/16000000000000 : ℚ), (11/4 : ℚ), (531357607/25600000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(-17097520668051/49390000000000000 : ℚ), (108532364737/1232500000000000 : ℚ), (-1733272431275291/1390000000000000 : ℚ)]
      pairSlope := ![(-30776213377/1096191406250 : ℚ), (-104064458069/9628906250000 : ℚ), (3859650196983/1737500000000 : ℚ)]
      pairLower := ![(-43/352 : ℚ), (-7/88 : ℚ), (659/784 : ℚ)]
      pairUpper := ![(-565/45056 : ℚ), (45/5632 : ℚ), (1457/1568 : ℚ)]
      anchorPowers := ![⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(2475405711763/5000000000000 : ℚ),(4950811423527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4625265507/10000000000000 : ℚ),(1156316377/2500000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(122918119579/2000000000000 : ℚ),(76823824737/1250000000000 : ℚ)⟩, ⟨(1598244293093/2500000000000 : ℚ),(6392977172373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18869233203/2500000000000 : ℚ),(75476932813/10000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(15417570131/5000000000000 : ℚ),(30835140263/10000000000000 : ℚ)⟩, ⟨(9477466579/10000000000000 : ℚ),(473873329/500000000000 : ℚ)⟩, ⟨(310124246499/500000000000 : ℚ),(6202484929981/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(11785377/2000000000000 : ℚ),(29463443/5000000000000 : ℚ)⟩, ⟨(170613/100000000000 : ℚ),(17061301/10000000000000 : ℚ)⟩, ⟨(1634338842831/2000000000000 : ℚ),(2042923553539/2500000000000 : ℚ)⟩] }
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 0 (255/256 : ℚ)
private def cell101RightLower : Fin 4 → ℚ := Function.update cell10RightLower 0 (255/256 : ℚ)

private def cell1010Data : CertificateTree :=
  (.split 1 (1/2 : ℚ)
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-196028966961/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (4930869273381/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-6633226246551/7330000000000000 : ℚ), (-180443041315121/326090000000000000 : ℚ), (-595309027223/390625000000 : ℚ)]
          pairSlope := ![(-6667713549549/229062500000000 : ℚ), (-1278960707607/63689453125000 : ℚ), (985934027223/390625000000 : ℚ)]
          pairLower := ![(-47/468 : ℚ), (-109/1406 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(-395/11232 : ℚ), (-33/1024 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(115311157/200000000000 : ℚ),(5765557851/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(91312393951/10000000000000 : ℚ),(2853512311/312500000000 : ℚ)⟩]
          lowerPowers := ![⟨(5045920709/2500000000000 : ℚ),(20183682837/10000000000000 : ℚ)⟩, ⟨(1003439467/1000000000000 : ℚ),(10034394671/10000000000000 : ℚ)⟩, ⟨(8028131945553/10000000000000 : ℚ),(4014065972777/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1187347937/10000000000000 : ℚ),(593673969/5000000000000 : ℚ)⟩, ⟨(37517833/400000000000 : ℚ),(468972913/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-14060959127/16000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (1749717719541/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-1493538873031/1832500000000000 : ℚ), (-160763967319713/326090000000000000 : ℚ), (-611602208449/390625000000 : ℚ)]
          pairSlope := ![(-93169727469/3579101562500 : ℚ), (-2826102811997/159223632812500 : ℚ), (1002227208449/390625000000 : ℚ)]
          pairLower := ![(-47/468 : ℚ), (-109/1406 : ℚ), (59/64 : ℚ)]
          pairUpper := ![(-395/11232 : ℚ), (-33/1024 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1004354223/2000000000000 : ℚ),(1255442779/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15906524723/2000000000000 : ℚ),(310674311/39062500000 : ℚ)⟩]
          lowerPowers := ![⟨(17992562227/10000000000000 : ℚ),(4498140557/2500000000000 : ℚ)⟩, ⟨(4415025759/5000000000000 : ℚ),(8830051519/10000000000000 : ℚ)⟩, ⟨(7995545583101/10000000000000 : ℚ),(3997772791551/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1004349811/10000000000000 : ℚ),(251087453/2500000000000 : ℚ)⟩, ⟨(19748243/250000000000 : ℚ),(789929721/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-582067108043/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (9784073368359/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-11715277753/270750000000000 : ℚ), (9329375701929/357190000000000000 : ℚ), (-29102267087893689/19970000000000000 : ℚ)]
            pairSlope := ![(-62793875937/7050781250000 : ℚ), (-10454295694249/3488183593750000 : ℚ), (23903053172663/9750976562500 : ℚ)]
            pairLower := ![(-443/7488 : ℚ), (-835/22496 : ℚ), (947/1024 : ℚ)]
            pairUpper := ![(-295/59904 : ℚ), (45/5632 : ℚ), (3025/3136 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17119620823/10000000000000 : ℚ),(2139952603/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90593271929/5000000000000 : ℚ),(181186543859/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4836178303/10000000000000 : ℚ),(37782643/78125000000 : ℚ)⟩, ⟨(686814047/5000000000000 : ℚ),(274725619/2000000000000 : ℚ)⟩, ⟨(2024300903997/2500000000000 : ℚ),(8097203615989/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2940077/5000000000000 : ℚ),(1176031/2000000000000 : ℚ)⟩, ⟨(21721241/10000000000000 : ℚ),(10860621/5000000000000 : ℚ)⟩, ⟨(4536419219681/5000000000000 : ℚ),(9072838439363/10000000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-213005387039/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (3542558508467/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1222608931021/32490000000000000 : ℚ), (7872799221151/357190000000000000 : ℚ), (-14936590650127933/9985000000000000 : ℚ)]
            pairSlope := ![(-27261577421/3525390625000 : ℚ), (-2219368131057/872045898437500 : ℚ), (48553555638469/19501953125000 : ℚ)]
            pairLower := ![(-443/7488 : ℚ), (-835/22496 : ℚ), (947/1024 : ℚ)]
            pairUpper := ![(-295/59904 : ℚ), (45/5632 : ℚ), (3025/3136 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15214670501/10000000000000 : ℚ),(7607335251/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(40256346687/2500000000000 : ℚ),(161025386749/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2099298537/5000000000000 : ℚ),(167943883/400000000000 : ℚ)⟩, ⟨(145632477/1250000000000 : ℚ),(1165059817/10000000000000 : ℚ)⟩, ⟨(201640409231/250000000000 : ℚ),(8065616369241/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(56353/125000000000 : ℚ),(4508241/10000000000000 : ℚ)⟩, ⟨(170613/100000000000 : ℚ),(17061301/10000000000000 : ℚ)⟩, ⟨(9056505259821/10000000000000 : ℚ),(4528252629911/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-148507263139/40000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (11405114756793/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(171178783297/6070000000000000 : ℚ), (9329375701929/357190000000000000 : ℚ), (-151750956019/93994140625 : ℚ)]
            pairSlope := ![(-1011374640783/189687500000000 : ℚ), (-10454295694249/3488183593750000 : ℚ), (245745096644/93994140625 : ℚ)]
            pairLower := ![(-61/1248 : ℚ), (-835/22496 : ℚ), (1971/2048 : ℚ)]
            pairUpper := ![(29/5616 : ℚ), (45/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21839303401/10000000000000 : ℚ),(10919651701/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(211205828829/10000000000000 : ℚ),(21120582883/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2888093001/10000000000000 : ℚ),(1444046501/5000000000000 : ℚ)⟩, ⟨(686814047/5000000000000 : ℚ),(274725619/2000000000000 : ℚ)⟩, ⟨(9017019613423/10000000000000 : ℚ),(563563725839/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(835471/1250000000000 : ℚ),(6683769/10000000000000 : ℚ)⟩, ⟨(21721241/10000000000000 : ℚ),(10860621/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-54591302617/16000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (4148157375307/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(367159689/15175000000000 : ℚ), (7872799221151/357190000000000000 : ℚ), (-499412079/300781250 : ℚ)]
            pairSlope := ![(-434955571011/94843750000000 : ℚ), (-2219368131057/872045898437500 : ℚ), (800193329/300781250 : ℚ)]
            pairLower := ![(-61/1248 : ℚ), (-835/22496 : ℚ), (1971/2048 : ℚ)]
            pairUpper := ![(29/5616 : ℚ), (45/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1949689379/1000000000000 : ℚ),(19496893791/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5892268999/312500000000 : ℚ),(188552607969/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2483515853/10000000000000 : ℚ),(1241757927/5000000000000 : ℚ)⟩, ⟨(145632477/1250000000000 : ℚ),(1165059817/10000000000000 : ℚ)⟩, ⟨(8999758338749/10000000000000 : ℚ),(7199806671/8000000000 : ℚ)⟩]
            upperPowers := ![⟨(5136531/10000000000000 : ℚ),(1284133/2500000000000 : ℚ)⟩, ⟨(170613/100000000000 : ℚ),(17061301/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-194826418309/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (4911802134363/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-25641569512753/32086000000000000 : ℚ), (-781172172019/1232500000000000 : ℚ), (-29696640373501/19531250000000 : ℚ)]
          pairSlope := ![(-4341070074251/156669921875000 : ℚ), (-1648389846519/77031250000000 : ℚ), (49227890373501/19531250000000 : ℚ)]
          pairLower := ![(-2229/22496 : ℚ), (-37/468 : ℚ), (1443/1568 : ℚ)]
          pairUpper := ![(-33/1024 : ℚ), (-395/11232 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1432547193/2500000000000 : ℚ),(5730188773/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2842478087/312500000000 : ℚ),(18191859757/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(152055767/78125000000 : ℚ),(19463138177/10000000000000 : ℚ)⟩, ⟨(423195307/400000000000 : ℚ),(2644970669/2500000000000 : ℚ)⟩, ⟨(7990698352101/10000000000000 : ℚ),(3995349176051/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(37517833/400000000000 : ℚ),(468972913/5000000000000 : ℚ)⟩, ⟨(1187347937/10000000000000 : ℚ),(593673969/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-13973109169/16000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (1742753147531/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-115297739660993/160430000000000000 : ℚ), (-164071851597/290000000000000 : ℚ), (-61016316453567/39062500000000 : ℚ)]
          pairSlope := ![(-2908422322159/117502441406250 : ℚ), (-171677206701/9062500000000 : ℚ), (100078816453567/39062500000000 : ℚ)]
          pairLower := ![(-2229/22496 : ℚ), (-37/468 : ℚ), (1443/1568 : ℚ)]
          pairUpper := ![(-33/1024 : ℚ), (-395/11232 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(499039613/1000000000000 : ℚ),(4990396131/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(247550163/31250000000 : ℚ),(79216052161/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4334640783/2500000000000 : ℚ),(17338563133/10000000000000 : ℚ)⟩, ⟨(4659600139/5000000000000 : ℚ),(9319200279/10000000000000 : ℚ)⟩, ⟨(497348448401/625000000000 : ℚ),(7957575174417/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(19748243/250000000000 : ℚ),(789929721/10000000000000 : ℚ)⟩, ⟨(1004349811/10000000000000 : ℚ),(251087453/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-578624420227/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (9747597457323/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-653928017968421/35217890000000000000 : ℚ), (36568841391/1966000000000000 : ℚ), (-1408967680400391/970000000000000 : ℚ)]
            pairSlope := ![(-35226930455574/4299058837890625 : ℚ), (-533380998033/153593750000000 : ℚ), (6952029454951/2841796875000 : ℚ)]
            pairLower := ![(-20829/359936 : ℚ), (-289/7488 : ℚ), (3309/3584 : ℚ)]
            pairUpper := ![(-205/90112 : ℚ), (29/5616 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17018365299/10000000000000 : ℚ),(170183653/100000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22563883003/1250000000000 : ℚ),(7220442561/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2278066859/5000000000000 : ℚ),(4556133719/10000000000000 : ℚ)⟩, ⟨(1526287751/10000000000000 : ℚ),(190785969/1250000000000 : ℚ)⟩, ⟨(806097675231/1000000000000 : ℚ),(8060976752311/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(18271/250000000000 : ℚ),(730841/10000000000000 : ℚ)⟩, ⟨(835471/1250000000000 : ℚ),(6683769/10000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-211722287739/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (3528963835441/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-567437263010357/35217890000000000000 : ℚ), (38728339091/2457500000000000 : ℚ), (-1446204095726787/970000000000000 : ℚ)]
            pairSlope := ![(-30549729422157/4299058837890625 : ℚ), (-3542720571/1199951171875 : ℚ), (882537817007/355224609375 : ℚ)]
            pairLower := ![(-20829/359936 : ℚ), (-289/7488 : ℚ), (3309/3584 : ℚ)]
            pairUpper := ![(-205/90112 : ℚ), (29/5616 : ℚ), (987/1024 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15123020551/10000000000000 : ℚ),(1890377569/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(32081489413/2000000000000 : ℚ),(80203723533/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(395110543/1000000000000 : ℚ),(3951105431/10000000000000 : ℚ)⟩, ⟨(1297068819/10000000000000 : ℚ),(64853441/500000000000 : ℚ)⟩, ⟨(2007216025203/2500000000000 : ℚ),(8028864100813/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(539101/10000000000000 : ℚ),(269551/5000000000000 : ℚ)⟩, ⟨(5136531/10000000000000 : ℚ),(1284133/2500000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-741196885593/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (11392156924947/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(88626322217829/2196745000000000000 : ℚ), (36568841391/1966000000000000 : ℚ), (-2165548333811/1342773437500 : ℚ)]
            pairSlope := ![(-1024891012959/214525878906250 : ℚ), (-533380998033/153593750000000 : ℚ), (3508321771311/1342773437500 : ℚ)]
            pairLower := ![(-34189/719872 : ℚ), (-289/7488 : ℚ), (6893/7168 : ℚ)]
            pairUpper := ![(45/5632 : ℚ), (29/5616 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10899954199/5000000000000 : ℚ),(21799908399/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10548293449/500000000000 : ℚ),(210965868981/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2672415701/10000000000000 : ℚ),(1336207851/5000000000000 : ℚ)⟩, ⟨(1526287751/10000000000000 : ℚ),(190785969/1250000000000 : ℚ)⟩, ⟨(8997622351053/10000000000000 : ℚ),(4498811175527/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(21721241/10000000000000 : ℚ),(10860621/5000000000000 : ℚ)⟩, ⟨(835471/1250000000000 : ℚ),(6683769/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-272455028619/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (4143305945251/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(151605293737829/4393490000000000000 : ℚ), (38728339091/2457500000000000 : ℚ), (-4454172560401/2685546875000 : ℚ)]
            pairSlope := ![(-8806687279181/2145258789062500 : ℚ), (-3542720571/1199951171875 : ℚ), (7139719435401/2685546875000 : ℚ)]
            pairLower := ![(-34189/719872 : ℚ), (-289/7488 : ℚ), (6893/7168 : ℚ)]
            pairUpper := ![(45/5632 : ℚ), (29/5616 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19461073471/10000000000000 : ℚ),(304079273/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9416604421/500000000000 : ℚ),(188332088421/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1147375507/5000000000000 : ℚ),(458950203/2000000000000 : ℚ)⟩, ⟨(1297068819/10000000000000 : ℚ),(64853441/500000000000 : ℚ)⟩, ⟨(561252505041/625000000000 : ℚ),(8980040080657/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(170613/100000000000 : ℚ),(17061301/10000000000000 : ℚ)⟩, ⟨(5136531/10000000000000 : ℚ),(1284133/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell101LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1010Data) reserveBounds (by decide +kernel)

private def cell1011Data : CertificateTree :=
  (.split 0 (511/512 : ℚ)
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-177342663963/200000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (925891662627/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-431662330961177/467885000000000000 : ℚ), (-101719784370943/157142500000000000 : ℚ), (-58272141428337/38281250000000 : ℚ)]
          pairSlope := ![(-13404801710329/456918945312500 : ℚ), (-1326789003287/61383789062500 : ℚ), (96553391428337/38281250000000 : ℚ)]
          pairLower := ![(-283/2812 : ℚ), (-223/2812 : ℚ), (2859/3104 : ℚ)]
          pairUpper := ![(-73/2048 : ℚ), (-73/2048 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5215960703/10000000000000 : ℚ),(40749693/78125000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42865354751/5000000000000 : ℚ),(85730709503/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(20299344861/10000000000000 : ℚ),(10149672431/5000000000000 : ℚ)⟩, ⟨(10667969763/10000000000000 : ℚ),(2666992441/2500000000000 : ℚ)⟩, ⟨(8009208424157/10000000000000 : ℚ),(4004604212079/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(615674059/5000000000000 : ℚ),(1231348119/10000000000000 : ℚ)⟩, ⟨(615674059/5000000000000 : ℚ),(1231348119/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-63485163333/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (1639717355287/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3535131906221/4253500000000000 : ℚ), (-3633056794927/6285700000000000 : ℚ), (-23946304590989/15312500000000 : ℚ)]
          pairSlope := ![(-544994755519/20769042968750 : ℚ), (-2937121123149/153459472656250 : ℚ), (39258804590989/15312500000000 : ℚ)]
          pairLower := ![(-283/2812 : ℚ), (-223/2812 : ℚ), (2859/3104 : ℚ)]
          pairUpper := ![(-73/2048 : ℚ), (-73/2048 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2267327261/5000000000000 : ℚ),(4534654523/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(37266303529/5000000000000 : ℚ),(74532607059/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18097583027/10000000000000 : ℚ),(4524395757/2500000000000 : ℚ)⟩, ⟨(9398233987/10000000000000 : ℚ),(2349558497/2500000000000 : ℚ)⟩, ⟨(3988175139407/5000000000000 : ℚ),(1595270055763/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1042270621/10000000000000 : ℚ),(521135311/5000000000000 : ℚ)⟩, ⟨(1042270621/10000000000000 : ℚ),(521135311/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-546004577501/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (9397895688387/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3256150366981189/68431410000000000000 : ℚ), (7425324329851/430913750000000000 : ℚ), (-29054583746587787/19970000000000000 : ℚ)]
            pairSlope := ![(-75383434129718/8353443603515625 : ℚ), (-1195681556047/336651367187500 : ℚ), (95514337345229/39003906250000 : ℚ)]
            pairLower := ![(-2671/44992 : ℚ), (-1747/44992 : ℚ), (45891/49664 : ℚ)]
            pairUpper := ![(-965/180224 : ℚ), (53/11264 : ℚ), (2993/3104 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(200736977/125000000000 : ℚ),(16058958161/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8701755267/500000000000 : ℚ),(174035105341/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2440755039/5000000000000 : ℚ),(4881510079/10000000000000 : ℚ)⟩, ⟨(1551406247/10000000000000 : ℚ),(193925781/1250000000000 : ℚ)⟩, ⟨(8078890664299/10000000000000 : ℚ),(80788906643/100000000000 : ℚ)⟩]
            upperPowers := ![⟨(1474211/2000000000000 : ℚ),(460691/625000000000 : ℚ)⟩, ⟨(5199657/10000000000000 : ℚ),(2599829/5000000000000 : ℚ)⟩, ⟨(1132946819307/1250000000000 : ℚ),(9063574554457/10000000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-199571916373/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (3398705752497/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-157378771421497/3801745000000000000 : ℚ), (50360628239237/3447310000000000000 : ℚ), (-29823335837530577/19970000000000000 : ℚ)]
            pairSlope := ![(-1454838427944/185632080078125 : ℚ), (-2541906998587/841628417968750 : ℚ), (97004797274389/39003906250000 : ℚ)]
            pairLower := ![(-2671/44992 : ℚ), (-1747/44992 : ℚ), (45891/49664 : ℚ)]
            pairUpper := ![(-965/180224 : ℚ), (53/11264 : ℚ), (2993/3104 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7127568441/5000000000000 : ℚ),(14255136883/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(154486625113/10000000000000 : ℚ),(77243312557/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4238684773/10000000000000 : ℚ),(2119342387/5000000000000 : ℚ)⟩, ⟨(659406799/5000000000000 : ℚ),(1318813599/10000000000000 : ℚ)⟩, ⟨(8047037440069/10000000000000 : ℚ),(804703744007/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5674993/10000000000000 : ℚ),(2837497/5000000000000 : ℚ)⟩, ⟨(1988721/5000000000000 : ℚ),(3977443/10000000000000 : ℚ)⟩, ⟨(4523543448253/5000000000000 : ℚ),(9047086896507/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-700426068269/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (2198695793229/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(110938205168519/4260430000000000000 : ℚ), (7425324329851/430913750000000000 : ℚ), (-59454179093173/36845703125000 : ℚ)]
            pairSlope := ![(-902605433983/166423046875000 : ℚ), (-1195681556047/336651367187500 : ℚ), (96299882218173/36845703125000 : ℚ)]
            pairLower := ![(-2209/44992 : ℚ), (-1747/44992 : ℚ), (95555/99328 : ℚ)]
            pairUpper := ![(53/11264 : ℚ), (53/11264 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2575095839/1250000000000 : ℚ),(20600766713/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(203582943817/10000000000000 : ℚ),(101791471909/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(730807733/2500000000000 : ℚ),(2923230933/10000000000000 : ℚ)⟩, ⟨(1551406247/10000000000000 : ℚ),(193925781/1250000000000 : ℚ)⟩, ⟨(900721770909/1000000000000 : ℚ),(9007217709091/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5199657/10000000000000 : ℚ),(2599829/5000000000000 : ℚ)⟩, ⟨(5199657/10000000000000 : ℚ),(2599829/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-257198552167/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (3994120568097/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(47613232599183/2130215000000000000 : ℚ), (50360628239237/3447310000000000000 : ℚ), (-1091861898878/657958984375 : ℚ)]
            pairSlope := ![(-19412281848179/4160576171875000 : ℚ), (-2541906998587/841628417968750 : ℚ), (1749820883253/657958984375 : ℚ)]
            pairLower := ![(-2209/44992 : ℚ), (-1747/44992 : ℚ), (95555/99328 : ℚ)]
            pairUpper := ![(53/11264 : ℚ), (53/11264 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(18371325153/10000000000000 : ℚ),(9185662577/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181550934913/10000000000000 : ℚ),(90775467457/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(502858901/2000000000000 : ℚ),(1257147253/5000000000000 : ℚ)⟩, ⟨(659406799/5000000000000 : ℚ),(1318813599/10000000000000 : ℚ)⟩, ⟨(1797958825851/2000000000000 : ℚ),(1123724266157/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1988721/5000000000000 : ℚ),(3977443/10000000000000 : ℚ)⟩, ⟨(1988721/5000000000000 : ℚ),(3977443/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 2 (-13/64 : ℚ)
      (.cell
        { offset := ![(-1234572471923/40000000000000 : ℚ), (-274129121122007/200000000000000 : ℚ), (-17/10 : ℚ), (-33178897571/40000000000000 : ℚ)]
          slope := ![(-43272641611809/200000000000000 : ℚ), (471529034795169/200000000000000 : ℚ), (27/10 : ℚ), (4438975113603/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-14004596058211/14305000000000000 : ℚ), (-13094809162853/19010000000000000 : ℚ), (-57711073603853/37890625000000 : ℚ)]
          pairSlope := ![(-104597766713/3492431640625 : ℚ), (-102948425833/4641113281250 : ℚ), (95601698603853/37890625000000 : ℚ)]
          pairLower := ![(-71/704 : ℚ), (-7/88 : ℚ), (5691/6176 : ℚ)]
          pairUpper := ![(-153/4096 : ℚ), (-153/4096 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(181554775281/10000000000000 : ℚ),(90777387641/5000000000000 : ℚ)⟩, ⟨(8062621209469/10000000000000 : ℚ),(806262120947/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4879249641/10000000000000 : ℚ),(2439624821/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(801345215033/10000000000000 : ℚ),(400672607517/5000000000000 : ℚ)⟩, ⟨(8732019162873/10000000000000 : ℚ),(4366009581437/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(20550810711/2500000000000 : ℚ),(16440648569/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(20415092961/10000000000000 : ℚ),(10207546481/5000000000000 : ℚ)⟩, ⟨(5378132499/5000000000000 : ℚ),(10756264999/10000000000000 : ℚ)⟩, ⟨(1603723529103/2000000000000 : ℚ),(2004654411379/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(279463439/2000000000000 : ℚ),(349329299/2500000000000 : ℚ)⟩, ⟨(279463439/2000000000000 : ℚ),(349329299/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2359908222011/80000000000000 : ℚ), (-112427452783321/80000000000000 : ℚ), (-7/4 : ℚ), (-59313599321/80000000000000 : ℚ)]
          slope := ![(-3273646085281/16000000000000 : ℚ), (191339854672681/80000000000000 : ℚ), (11/4 : ℚ), (1570307972629/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2524809616733/2861000000000000 : ℚ), (-2925411557039/4752500000000000 : ℚ), (-118579927644437/75781250000000 : ℚ)]
          pairSlope := ![(-187188822997/6984863281250 : ℚ), (-91211331519/4641113281250 : ℚ), (194361177644437/75781250000000 : ℚ)]
          pairLower := ![(-71/704 : ℚ), (-7/88 : ℚ), (5691/6176 : ℚ)]
          pairUpper := ![(-153/4096 : ℚ), (-153/4096 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(168564872999/10000000000000 : ℚ),(168564873/10000000000 : ℚ)⟩, ⟨(250954135677/312500000000 : ℚ),(1606106468333/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132396427/312500000000 : ℚ),(847337133/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(744010473927/10000000000000 : ℚ),(93001309241/1250000000000 : ℚ)⟩, ⟨(1739453224297/2000000000000 : ℚ),(4348633060743/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(71377635119/10000000000000 : ℚ),(892220439/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18202693077/10000000000000 : ℚ),(9101346539/5000000000000 : ℚ)⟩, ⟨(9477466579/10000000000000 : ℚ),(473873329/500000000000 : ℚ)⟩, ⟨(7985894532181/10000000000000 : ℚ),(3992947266091/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(23710547/200000000000 : ℚ),(1185527351/10000000000000 : ℚ)⟩, ⟨(23710547/200000000000 : ℚ),(1185527351/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (15/16 : ℚ)
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-49553783097689/40000000000000 : ℚ), (-17/10 : ℚ), (-20953584223/8000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (442448206902729/200000000000000 : ℚ), (27/10 : ℚ), (9155848035141/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-11930372751011/189870000000000000 : ℚ), (110228627623/9490000000000000 : ℚ), (-57005969934368961/39170000000000000 : ℚ)]
            pairSlope := ![(-216145316596/23177490234375 : ℚ), (-8662938119/2316894531250 : ℚ), (93689578363173/38251953125000 : ℚ)]
            pairLower := ![(-61/1024 : ℚ), (-5/128 : ℚ), (91347/98816 : ℚ)]
            pairUpper := ![(-2485/360448 : ℚ), (69/22528 : ℚ), (2977/3088 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(113864391309/156250000000 : ℚ),(7287321043777/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15407047221/10000000000000 : ℚ),(7703523611/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(8193485313013/10000000000000 : ℚ),(4096742656507/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169552741391/10000000000000 : ℚ),(10597046337/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(98539571/200000000000 : ℚ),(4926978551/10000000000000 : ℚ)⟩, ⟨(788355493/5000000000000 : ℚ),(1576710987/10000000000000 : ℚ)⟩, ⟨(505499777123/625000000000 : ℚ),(8087996433969/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(14584991/10000000000000 : ℚ),(455781/312500000000 : ℚ)⟩, ⟨(50979/312500000000 : ℚ),(1631329/10000000000000 : ℚ)⟩, ⟨(905887289369/1000000000000 : ℚ),(9058872893691/10000000000000 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-101426373994747/80000000000000 : ℚ), (-7/4 : ℚ), (-191323439283/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (179203431500973/80000000000000 : ℚ), (11/4 : ℚ), (661726035729/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-5194445622769/94935000000000000 : ℚ), (46792457511/4745000000000000 : ℚ), (-58514592252499673/39170000000000000 : ℚ)]
            pairSlope := ![(-187771251844/23177490234375 : ℚ), (-7367276543/2316894531250 : ℚ), (95152043368557/38251953125000 : ℚ)]
            pairLower := ![(-61/1024 : ℚ), (-5/128 : ℚ), (91347/98816 : ℚ)]
            pairUpper := ![(-2485/360448 : ℚ), (69/22528 : ℚ), (2977/3088 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(7244740999623/10000000000000 : ℚ),(905592624953/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13665959947/10000000000000 : ℚ),(3416489987/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(8145610522771/10000000000000 : ℚ),(2036402630693/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(150392280847/10000000000000 : ℚ),(9399517553/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4278900281/10000000000000 : ℚ),(2139450141/5000000000000 : ℚ)⟩, ⟨(1340726197/10000000000000 : ℚ),(670363099/5000000000000 : ℚ)⟩, ⟨(1007034420581/1250000000000 : ℚ),(8056275364649/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1137183/1000000000000 : ℚ),(11371831/10000000000000 : ℚ)⟩, ⟨(1221371/10000000000000 : ℚ),(305343/2500000000000 : ℚ)⟩, ⟨(4521153451073/5000000000000 : ℚ),(9042306902147/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-3301240437687/200000000000000 : ℚ), (-307209030599469/200000000000000 : ℚ), (-17/10 : ℚ), (-673627496409/200000000000000 : ℚ)]
            slope := ![(-29179250517807/200000000000000 : ℚ), (506596005547587/200000000000000 : ℚ), (27/10 : ℚ), (10726737500133/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1745350687/100000000000000 : ℚ), (110228627623/9490000000000000 : ℚ), (-117726708137251/72939453125000 : ℚ)]
            pairSlope := ![(-275643643/48828125000 : ℚ), (-8662938119/2316894531250 : ℚ), (190666161262251/72939453125000 : ℚ)]
            pairLower := ![(-101/2048 : ℚ), (-5/128 : ℚ), (190163/197632 : ℚ)]
            pairUpper := ![(69/22528 : ℚ), (69/22528 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(97095306989/10000000000000 : ℚ),(9709530699/1000000000000 : ℚ)⟩, ⟨(1129444965439/1250000000000 : ℚ),(9035559723513/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9906286711/5000000000000 : ℚ),(19812573423/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(54035649107/1000000000000 : ℚ),(540356491071/10000000000000 : ℚ)⟩, ⟨(469070375507/500000000000 : ℚ),(9381407510141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(198643287039/10000000000000 : ℚ),(38797517/1953125000 : ℚ)⟩]
            lowerPowers := ![⟨(1479267931/5000000000000 : ℚ),(2958535863/10000000000000 : ℚ)⟩, ⟨(788355493/5000000000000 : ℚ),(1576710987/10000000000000 : ℚ)⟩, ⟨(2253023107173/2500000000000 : ℚ),(9012092428693/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(50979/312500000000 : ℚ),(1631329/10000000000000 : ℚ)⟩, ⟨(50979/312500000000 : ℚ),(1631329/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-1247533361099/80000000000000 : ℚ), (-25252096783821/16000000000000 : ℚ), (-7/4 : ℚ), (-247179400451/80000000000000 : ℚ)]
            slope := ![(-10910105418641/80000000000000 : ℚ), (206003706806381/80000000000000 : ℚ), (11/4 : ℚ), (3894394325041/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(176977561821/11800000000000000 : ℚ), (46792457511/4745000000000000 : ℚ), (-6053694263643/3646972656250 : ℚ)]
            pairSlope := ![(-27984054659/5761718750000 : ℚ), (-7367276543/2316894531250 : ℚ), (9700666919893/3646972656250 : ℚ)]
            pairLower := ![(-101/2048 : ℚ), (-5/128 : ℚ), (190163/197632 : ℚ)]
            pairUpper := ![(69/22528 : ℚ), (69/22528 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(89109525791/10000000000000 : ℚ),(2784672681/312500000000 : ℚ)⟩, ⟨(450930299711/500000000000 : ℚ),(9018605994221/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17655671459/10000000000000 : ℚ),(882783573/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(99182776533/2000000000000 : ℚ),(247956941333/5000000000000 : ℚ)⟩, ⟨(1872760970967/2000000000000 : ℚ),(2340951213709/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(35403584773/2000000000000 : ℚ),(88508961933/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(127261317/500000000000 : ℚ),(2545226341/10000000000000 : ℚ)⟩, ⟨(1340726197/10000000000000 : ℚ),(670363099/5000000000000 : ℚ)⟩, ⟨(8994749541979/10000000000000 : ℚ),(449737477099/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1221371/10000000000000 : ℚ),(305343/2500000000000 : ℚ)⟩, ⟨(1221371/10000000000000 : ℚ),(305343/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell101RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1011Data) reserveBounds (by decide +kernel)

private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 0 cell1010Proof cell1011Proof

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 3 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (7/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (7/8 : ℚ)

private def cell110Data : CertificateTree :=
  (.cell
    { offset := ![(-864087445719/200000000000000 : ℚ), (-181144578490329/200000000000000 : ℚ), (-17/10 : ℚ), (-1507984095729/200000000000000 : ℚ)]
      slope := ![(-12547421060067/200000000000000 : ℚ), (363261427874019/200000000000000 : ℚ), (27/10 : ℚ), (17816546002239/200000000000000 : ℚ)]
      radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
      pairOffset := ![(8702238376771/24230000000000000 : ℚ), (-28600450289/1225000000000000 : ℚ), (-1618769442544649/1292500000000000 : ℚ)]
      pairSlope := ![(66266081541/11831054687500 : ℚ), (157440532007/9570312500000 : ℚ), (90132539276969/40390625000000 : ℚ)]
      pairLower := ![(-107/2816 : ℚ), (1/704 : ℚ), (5347/6272 : ℚ)]
      pairUpper := ![(1567/22528 : ℚ), (249/2816 : ℚ), (733/784 : ℚ)]
      anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(2663890860151/5000000000000 : ℚ),(5327781720303/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22176236701/5000000000000 : ℚ),(44352473403/10000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(1681765869787/2500000000000 : ℚ),(6727063479149/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(164968018539/5000000000000 : ℚ),(329936037079/10000000000000 : ℚ)⟩]
      lowerPowers := ![⟨(365820511/2500000000000 : ℚ),(292656409/2000000000000 : ℚ)⟩, ⟨(40981/2000000000000 : ℚ),(102453/5000000000000 : ℚ)⟩, ⟨(3249908750941/5000000000000 : ℚ),(6499817501883/10000000000000 : ℚ)⟩]
      upperPowers := ![⟨(299498851/400000000000 : ℚ),(1871867819/2500000000000 : ℚ)⟩, ⟨(7156490271/5000000000000 : ℚ),(14312980543/10000000000000 : ℚ)⟩, ⟨(8339257078963/10000000000000 : ℚ),(2084814269741/2500000000000 : ℚ)⟩] }
    { offset := ![(-63706348487/16000000000000 : ℚ), (-14744854782033/16000000000000 : ℚ), (-7/4 : ℚ), (-112331169389/16000000000000 : ℚ)]
      slope := ![(-4576456054269/80000000000000 : ℚ), (29255952838607/16000000000000 : ℚ), (11/4 : ℚ), (1313127312937/16000000000000 : ℚ)]
      radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
      pairOffset := ![(1511322141737/4846000000000000 : ℚ), (-10135227061/490000000000000 : ℚ), (-6628236515546959/5170000000000000 : ℚ)]
      pairSlope := ![(14604235107/2957763671875 : ℚ), (5578353539/382812500000 : ℚ), (18258277121903/8078125000000 : ℚ)]
      pairLower := ![(-107/2816 : ℚ), (1/704 : ℚ), (5347/6272 : ℚ)]
      pairUpper := ![(1567/22528 : ℚ), (249/2816 : ℚ), (733/784 : ℚ)]
      anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(526601956501/1000000000000 : ℚ),(5266019565011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2005913739/500000000000 : ℚ),(40118274781/10000000000000 : ℚ)⟩]
      anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(51945938989/78125000000 : ℚ),(6649080190593/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(298438025667/10000000000000 : ℚ),(74609506417/2500000000000 : ℚ)⟩]
      lowerPowers := ![⟨(621277469/5000000000000 : ℚ),(1242554939/10000000000000 : ℚ)⟩, ⟨(14763/1000000000000 : ℚ),(147631/10000000000000 : ℚ)⟩, ⟨(6448168380857/10000000000000 : ℚ),(3224084190429/5000000000000 : ℚ)⟩]
      upperPowers := ![⟨(3276592943/5000000000000 : ℚ),(6553185887/10000000000000 : ℚ)⟩, ⟨(2535644771/2000000000000 : ℚ),(792388991/625000000000 : ℚ)⟩, ⟨(2077814470773/2500000000000 : ℚ),(8311257883093/10000000000000 : ℚ)⟩] }
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111LeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (255/256 : ℚ)
private def cell111RightLower : Fin 4 → ℚ := Function.update cell11RightLower 0 (255/256 : ℚ)

private def cell1110Data : CertificateTree :=
  (.split 1 (1/2 : ℚ)
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-78860984919/8000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (21091906153611/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(2819086568993/14145000000000000 : ℚ), (-2509726331129/45550000000000000 : ℚ), (-14650064113936123/9970000000000000 : ℚ)]
          pairSlope := ![(185400510789/18417968750000 : ℚ), (1495499758533/88964843750000 : ℚ), (5997950641991/2434082031250 : ℚ)]
          pairLower := ![(-67/3744 : ℚ), (1/304 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(2293/29952 : ℚ), (249/2816 : ℚ), (1517/1568 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57986018321/10000000000000 : ℚ),(28993009161/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(48823856837/1250000000000 : ℚ),(390590854697/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(38319973/2000000000000 : ℚ),(95799933/5000000000000 : ℚ)⟩, ⟨(494517/2500000000000 : ℚ),(1978069/10000000000000 : ℚ)⟩, ⟨(204166206761/250000000000 : ℚ),(8166648270441/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9699318367/10000000000000 : ℚ),(303103699/312500000000 : ℚ)⟩, ⟨(7156490271/5000000000000 : ℚ),(14312980543/10000000000000 : ℚ)⟩, ⟨(285809547441/312500000000 : ℚ),(9145905518113/10000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-737957557929/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (312453075297/3200000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(4931268866557/28290000000000000 : ℚ), (-1112167927643/22775000000000000 : ℚ), (-15040446284569617/9970000000000000 : ℚ)]
          pairSlope := ![(40819049661/4604492187500 : ℚ), (1324719077737/88964843750000 : ℚ), (12185323551961/4868164062500 : ℚ)]
          pairLower := ![(-67/3744 : ℚ), (1/304 : ℚ), (475/512 : ℚ)]
          pairUpper := ![(2293/29952 : ℚ), (249/2816 : ℚ), (1517/1568 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6588906767/1250000000000 : ℚ),(52711254137/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(355060312837/10000000000000 : ℚ),(177530156419/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(9792919/625000000000 : ℚ),(31337341/2000000000000 : ℚ)⟩, ⟨(1486269/10000000000000 : ℚ),(148627/1000000000000 : ℚ)⟩, ⟨(4068038347119/5000000000000 : ℚ),(8136076694239/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1066228137/1250000000000 : ℚ),(8529825097/10000000000000 : ℚ)⟩, ⟨(2535644771/2000000000000 : ℚ),(792388991/625000000000 : ℚ)⟩, ⟨(4565398492097/5000000000000 : ℚ),(1826159396839/2000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1651452652757/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (18865772615349/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(225348311323/6010000000000000 : ℚ), (-1938265846511/96130000000000000 : ℚ), (-73068507212/45166015625 : ℚ)]
            pairSlope := ![(827553412881/187812500000000 : ℚ), (581067803943/93876953125000 : ℚ), (118234522837/45166015625 : ℚ)]
            pairLower := ![(-5/624 : ℚ), (1/304 : ℚ), (987/1024 : ℚ)]
            pairUpper := ![(511/11232 : ℚ), (543/11264 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12143034211/2500000000000 : ℚ),(9714427369/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(349366159543/10000000000000 : ℚ),(43670769943/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5472183/2500000000000 : ℚ),(21888733/10000000000000 : ℚ)⟩, ⟨(494517/2500000000000 : ℚ),(1978069/10000000000000 : ℚ)⟩, ⟨(9054123817303/10000000000000 : ℚ),(1131765477163/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2379590763/10000000000000 : ℚ),(594897691/2500000000000 : ℚ)⟩, ⟨(556441359/2000000000000 : ℚ),(695551699/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-616127458769/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (6964001169653/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(24036214897/751250000000000 : ℚ), (-833897620333/48065000000000000 : ℚ), (-601193126179/361328125000 : ℚ)]
            pairSlope := ![(709625827053/187812500000000 : ℚ), (249684158823/46938476562500 : ℚ), (962521251179/361328125000 : ℚ)]
            pairLower := ![(-5/624 : ℚ), (1/304 : ℚ), (987/1024 : ℚ)]
            pairUpper := ![(511/11232 : ℚ), (543/11264 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(11002276049/2500000000000 : ℚ),(44009104197/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(316545507711/10000000000000 : ℚ),(2473011779/78125000000 : ℚ)⟩]
            lowerPowers := ![⟨(3439061/2000000000000 : ℚ),(8597653/5000000000000 : ℚ)⟩, ⟨(1486269/10000000000000 : ℚ),(148627/1000000000000 : ℚ)⟩, ⟨(451873937441/500000000000 : ℚ),(9037478748821/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(509730327/2500000000000 : ℚ),(2038921309/10000000000000 : ℚ)⟩, ⟨(2390808363/10000000000000 : ℚ),(597702091/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-611508188353/40000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (27803815404327/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4612534349/7000000000000 : ℚ), (-432283105700479/442715000000000000 : ℚ), (-140499076361/86669921875 : ℚ)]
            pairSlope := ![(50453659269/2187500000000 : ℚ), (94179457525373/3458710937500000 : ℚ), (227168998236/86669921875 : ℚ)]
            pairLower := ![(41/1248 : ℚ), (983/22496 : ℚ), (1977/2048 : ℚ)]
            pairUpper := ![(241/2808 : ℚ), (249/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22481918689/2500000000000 : ℚ),(89927674757/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10297709409/200000000000 : ℚ),(514885470451/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(493977351/5000000000000 : ℚ),(987954703/10000000000000 : ℚ)⟩, ⟨(2134077461/10000000000000 : ℚ),(1067038731/5000000000000 : ℚ)⟩, ⟨(1818264801411/2000000000000 : ℚ),(568207750441/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(13206077317/10000000000000 : ℚ),(6603038659/5000000000000 : ℚ)⟩, ⟨(7156490271/5000000000000 : ℚ),(14312980543/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1153800004039/80000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (10381077991427/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3507173979793/5950000000000000 : ℚ), (-388639286684711/442715000000000000 : ℚ), (-578020699841/346679687500 : ℚ)]
            pairSlope := ![(1903731852321/92968750000000 : ℚ), (8392896397897/345871093750000 : ℚ), (924700387341/346679687500 : ℚ)]
            pairLower := ![(41/1248 : ℚ), (983/22496 : ℚ), (1977/2048 : ℚ)]
            pairUpper := ![(241/2808 : ℚ), (249/2816 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82414286001/10000000000000 : ℚ),(41207143001/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117966795357/2500000000000 : ℚ),(471867181429/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(416423759/5000000000000 : ℚ),(832847519/10000000000000 : ℚ)⟩, ⟨(364974553/2000000000000 : ℚ),(912436383/5000000000000 : ℚ)⟩, ⟨(4537649806329/5000000000000 : ℚ),(9075299612659/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(584016123/500000000000 : ℚ),(11680322461/10000000000000 : ℚ)⟩, ⟨(2535644771/2000000000000 : ℚ),(792388991/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-1964540198067/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (21044828509677/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(161139050553799/818770000000000000 : ℚ), (-27691282701/943000000000000 : ℚ), (-1655319516456951/1130000000000000 : ℚ)]
          pairSlope := ![(434599320683/39979003906250 : ℚ), (4635182107881/294687500000000 : ℚ), (5427987088153/2207031250000 : ℚ)]
          pairLower := ![(-81/4864 : ℚ), (7/3744 : ℚ), (11619/12544 : ℚ)]
          pairUpper := ![(3559/45056 : ℚ), (241/2808 : ℚ), (495/512 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(57780594059/10000000000000 : ℚ),(2889029703/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(15588761859/400000000000 : ℚ),(97429761619/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(78885453/5000000000000 : ℚ),(157770907/10000000000000 : ℚ)⟩, ⟨(215143/5000000000000 : ℚ),(430287/10000000000000 : ℚ)⟩, ⟨(4065821532247/5000000000000 : ℚ),(1626328612899/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10554883841/10000000000000 : ℚ),(5277441921/5000000000000 : ℚ)⟩, ⟨(13206077317/10000000000000 : ℚ),(6603038659/5000000000000 : ℚ)⟩, ⟨(9128620284767/10000000000000 : ℚ),(285269383899/312500000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-735294905377/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (7793379605539/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(141228063928927/818770000000000000 : ℚ), (-244983784553/9430000000000000 : ℚ), (-106208287258667/70625000000000 : ℚ)]
          pairSlope := ![(1916156783057/199895019531250 : ℚ), (4099682863809/294687500000000 : ℚ), (49620483167171/19863281250000 : ℚ)]
          pairLower := ![(-81/4864 : ℚ), (7/3744 : ℚ), (11619/12544 : ℚ)]
          pairUpper := ![(3559/45056 : ℚ), (241/2808 : ℚ), (495/512 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13130266167/2500000000000 : ℚ),(52521064669/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(88561131881/2500000000000 : ℚ),(14169781101/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(64279353/5000000000000 : ℚ),(128558707/10000000000000 : ℚ)⟩, ⟨(314301/10000000000000 : ℚ),(157151/5000000000000 : ℚ)⟩, ⟨(8100558122961/10000000000000 : ℚ),(4050279061481/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9296772979/10000000000000 : ℚ),(464838649/500000000000 : ℚ)⟩, ⟨(584016123/500000000000 : ℚ),(11680322461/10000000000000 : ℚ)⟩, ⟨(455661052237/500000000000 : ℚ),(9113221044741/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1649324726411/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (18850463366247/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(2058417306859/58735000000000000 : ℚ), (-7107361341/700000000000000 : ℚ), (-29197351303957/18066406250000 : ℚ)]
            pairSlope := ![(289339995219/57358398437500 : ℚ), (835085327427/153125000000000 : ℚ), (47263757553957/18066406250000 : ℚ)]
            pairLower := ![(-65/9728 : ℚ), (7/3744 : ℚ), (24163/25088 : ℚ)]
            pairUpper := ![(543/11264 : ℚ), (511/11232 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1940382031/400000000000 : ℚ),(6063693847/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34908265493/1000000000000 : ℚ),(349082654931/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13403013/10000000000000 : ℚ),(6701507/5000000000000 : ℚ)⟩, ⟨(215143/5000000000000 : ℚ),(430287/10000000000000 : ℚ)⟩, ⟨(4517716759653/5000000000000 : ℚ),(9035433519307/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(556441359/2000000000000 : ℚ),(695551699/2500000000000 : ℚ)⟩, ⟨(2379590763/10000000000000 : ℚ),(594897691/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-123063775091/16000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (6958183861453/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(3526502579039/117470000000000000 : ℚ), (-6093819881/700000000000000 : ℚ), (-3753523342363/2258300781250 : ℚ)]
            pairSlope := ![(497498261513/114716796875000 : ℚ), (715551059457/153125000000000 : ℚ), (6011824123613/2258300781250 : ℚ)]
            pairLower := ![(-65/9728 : ℚ), (7/3744 : ℚ), (24163/25088 : ℚ)]
            pairUpper := ![(543/11264 : ℚ), (511/11232 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8790269649/2000000000000 : ℚ),(21975674123/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(316281084611/10000000000000 : ℚ),(79070271153/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(5216953/5000000000000 : ℚ),(10433907/10000000000000 : ℚ)⟩, ⟨(314301/10000000000000 : ℚ),(157151/5000000000000 : ℚ)⟩, ⟨(9018477694103/10000000000000 : ℚ),(1127309711763/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2390808363/10000000000000 : ℚ),(597702091/2500000000000 : ℚ)⟩, ⟨(509730327/2500000000000 : ℚ),(2038921309/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-3054534346653/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (5557319571033/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3101430354873781/4299290000000000000 : ℚ), (-4390849320769/4885000000000000 : ℚ), (-28072131319219/17333984375000 : ℚ)]
            pairSlope := ![(102213808668873/4198525390625000 : ℚ), (3947664263283/152656250000000 : ℚ), (45406115694219/17333984375000 : ℚ)]
            pairLower := ![(24569/719872 : ℚ), (317/7488 : ℚ), (48401/50176 : ℚ)]
            pairUpper := ![(249/2816 : ℚ), (241/2808 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5614952843/625000000000 : ℚ),(89839245489/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(514566626947/10000000000000 : ℚ),(128641656737/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1095107961/10000000000000 : ℚ),(547553981/5000000000000 : ℚ)⟩, ⟨(244896323/1250000000000 : ℚ),(391834117/2000000000000 : ℚ)⟩, ⟨(2268336144417/2500000000000 : ℚ),(9073344577669/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7156490271/5000000000000 : ℚ),(14312980543/10000000000000 : ℚ)⟩, ⟨(13206077317/10000000000000 : ℚ),(6603038659/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1152644428947/80000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (10374460482089/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-34734652934809/53741125000000000 : ℚ), (-7883103736907/9770000000000000 : ℚ), (-3609005412986/2166748046875 : ℚ)]
            pairSlope := ![(11361018038238/524815673828125 : ℚ), (3512690535393/152656250000000 : ℚ), (5775753459861/2166748046875 : ℚ)]
            pairLower := ![(24569/719872 : ℚ), (317/7488 : ℚ), (48401/50176 : ℚ)]
            pairUpper := ![(249/2816 : ℚ), (241/2808 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(82331744923/10000000000000 : ℚ),(20582936231/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(471566385549/10000000000000 : ℚ),(9431327711/200000000000 : ℚ)⟩]
            lowerPowers := ![⟨(924939967/10000000000000 : ℚ),(14452187/156250000000 : ℚ)⟩, ⟨(1672657117/10000000000000 : ℚ),(836328559/5000000000000 : ℚ)⟩, ⟨(9057019843287/10000000000000 : ℚ),(1132127480411/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(2535644771/2000000000000 : ℚ),(792388991/625000000000 : ℚ)⟩, ⟨(584016123/500000000000 : ℚ),(11680322461/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector cell111LeftUpper) :=
  CertificateTree.sound_checked (tree := cell1110Data) reserveBounds (by decide +kernel)

private def cell1111Data : CertificateTree :=
  (.split 0 (511/512 : ℚ)
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-1897826197849/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (20591980793451/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(161005648909253/806865000000000000 : ℚ), (-2290805046447/89630000000000000 : ℚ), (-1828422716431743/1246250000000000 : ℚ)]
          pairSlope := ![(391558624996/39397705078125 : ℚ), (34044637627/2188232421875 : ℚ), (95874415128153/38945312500000 : ℚ)]
          pairLower := ![(-11/608 : ℚ), (1/608 : ℚ), (23019/24832 : ℚ)]
          pairUpper := ![(6863/90112 : ℚ), (481/5632 : ℚ), (1501/1552 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(27909208791/5000000000000 : ℚ),(55818417583/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47666622207/1250000000000 : ℚ),(381332977657/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(197342481/10000000000000 : ℚ),(98671241/5000000000000 : ℚ)⟩, ⟨(30441/1000000000000 : ℚ),(304411/10000000000000 : ℚ)⟩, ⟨(814895339507/1000000000000 : ℚ),(8148953395071/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(9564773701/10000000000000 : ℚ),(4782386851/5000000000000 : ℚ)⟩, ⟨(260634893/200000000000 : ℚ),(13031744651/10000000000000 : ℚ)⟩, ⟨(9137349427319/10000000000000 : ℚ),(228433735683/250000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-709870639251/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (7620802440889/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(281542688139361/1613730000000000000 : ℚ), (-253260100041/11203750000000000 : ℚ), (-15016731898281357/9970000000000000 : ℚ)]
          pairSlope := ![(1723801974851/196988525390625 : ℚ), (1204161248257/87529296875000 : ℚ), (19477114132529/7789062500000 : ℚ)]
          pairLower := ![(-11/608 : ℚ), (1/608 : ℚ), (23019/24832 : ℚ)]
          pairUpper := ![(6863/90112 : ℚ), (481/5632 : ℚ), (1501/1552 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(50705045659/10000000000000 : ℚ),(2535252283/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(346400110949/10000000000000 : ℚ),(6928002219/200000000000 : ℚ)⟩]
          lowerPowers := ![⟨(40367797/2500000000000 : ℚ),(161471189/10000000000000 : ℚ)⟩, ⟨(44187/2000000000000 : ℚ),(27617/1250000000000 : ℚ)⟩, ⟨(8118121963313/10000000000000 : ℚ),(4059060981657/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(8409327527/10000000000000 : ℚ),(1051165941/1250000000000 : ℚ)⟩, ⟨(11523295081/10000000000000 : ℚ),(5761647541/5000000000000 : ℚ)⟩, ⟨(4561048459299/5000000000000 : ℚ),(9122096918599/10000000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1584212828021/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (18378418764717/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(1722407011067/45610000000000000 : ℚ), (-1625977992073/185810000000000000 : ℚ), (-14313988222997/8852539062500 : ℚ)]
            pairSlope := ![(95909586487/22270507812500 : ℚ), (484391418819/90727539062500 : ℚ), (23166527285497/8852539062500 : ℚ)]
            pairLower := ![(-5/608 : ℚ), (1/608 : ℚ), (47851/49664 : ℚ)]
            pairUpper := ![(1015/22528 : ℚ), (1015/22528 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2329724747/500000000000 : ℚ),(46594494941/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(68068217647/2000000000000 : ℚ),(85085272059/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11739493/5000000000000 : ℚ),(23478987/10000000000000 : ℚ)⟩, ⟨(30441/1000000000000 : ℚ),(304411/10000000000000 : ℚ)⟩, ⟨(1808935857439/2000000000000 : ℚ),(2261169821799/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2317966701/10000000000000 : ℚ),(1158983351/5000000000000 : ℚ)⟩, ⟨(2317966701/10000000000000 : ℚ),(1158983351/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-590586690607/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (6778882016467/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1468782109393/45610000000000000 : ℚ), (-174161022571/23226250000000000 : ℚ), (-588857653313/354101562500 : ℚ)]
            pairSlope := ![(411037413083/111352539062500 : ℚ), (103712790841/22681884765625 : ℚ), (942959215813/354101562500 : ℚ)]
            pairLower := ![(-5/608 : ℚ), (1/608 : ℚ), (47851/49664 : ℚ)]
            pairUpper := ![(1015/22528 : ℚ), (1015/22528 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(42184763613/10000000000000 : ℚ),(21092381807/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(77032750187/2500000000000 : ℚ),(308131000749/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(288571/156250000000 : ℚ),(3693709/2000000000000 : ℚ)⟩, ⟨(44187/2000000000000 : ℚ),(27617/1250000000000 : ℚ)⟩, ⟨(9027877097099/10000000000000 : ℚ),(90278770971/100000000000 : ℚ)⟩]
            upperPowers := ![⟨(1985154731/10000000000000 : ℚ),(496288683/2500000000000 : ℚ)⟩, ⟨(1985154731/10000000000000 : ℚ),(496288683/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-2962251179759/200000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (27255034568601/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-52157515004511/80335000000000000 : ℚ), (-303954494011657/342766000000000000 : ℚ), (-13762056417817/8493652343750 : ℚ)]
            pairSlope := ![(93260994175217/4079511718750000 : ℚ), (42915916423479/1673662109375000 : ℚ), (22255708761567/8493652343750 : ℚ)]
            pairLower := ![(1469/44992 : ℚ), (1895/44992 : ℚ), (95849/99328 : ℚ)]
            pairUpper := ![(481/5632 : ℚ), (481/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(87125034697/10000000000000 : ℚ),(43562517349/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(504722862381/10000000000000 : ℚ),(252361431191/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(971613501/10000000000000 : ℚ),(485806751/5000000000000 : ℚ)⟩, ⟨(483080581/2500000000000 : ℚ),(77292893/400000000000 : ℚ)⟩, ⟨(1816447762791/2000000000000 : ℚ),(2270559703489/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(260634893/200000000000 : ℚ),(13031744651/10000000000000 : ℚ)⟩, ⟨(260634893/200000000000 : ℚ),(13031744651/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-223437207397/16000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (10170215549241/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-93289347497343/160670000000000000 : ℚ), (-1363920804400791/1713830000000000000 : ℚ), (-28308660624917/16987304687500 : ℚ)]
            pairSlope := ![(82777714199411/4079511718750000 : ℚ), (76355498003807/3347324218750000 : ℚ), (45295965312417/16987304687500 : ℚ)]
            pairLower := ![(1469/44992 : ℚ), (1895/44992 : ℚ), (95849/99328 : ℚ)]
            pairUpper := ![(481/5632 : ℚ), (481/5632 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(997487533/125000000000 : ℚ),(79799002641/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(92456504993/2000000000000 : ℚ),(231141262483/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(409409457/5000000000000 : ℚ),(163763783/2000000000000 : ℚ)⟩, ⟨(824656851/5000000000000 : ℚ),(1649313703/10000000000000 : ℚ)⟩, ⟨(9066062570877/10000000000000 : ℚ),(4533031285439/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(11523295081/10000000000000 : ℚ),(5761647541/5000000000000 : ℚ)⟩, ⟨(11523295081/10000000000000 : ℚ),(5761647541/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 3 (15/16 : ℚ)
      (.cell
        { offset := ![(-864087445719/200000000000000 : ℚ), (-252758303074687/200000000000000 : ℚ), (-17/10 : ℚ), (-1851912077751/200000000000000 : ℚ)]
          slope := ![(-12547421060067/200000000000000 : ℚ), (448037285680899/200000000000000 : ℚ), (27/10 : ℚ), (20276889645411/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(4088250812801/20958750000000000 : ℚ), (-99257268987/4645000000000000 : ℚ), (-1511604266405183/1030000000000000 : ℚ)]
          pairSlope := ![(195566134478/20467529296875 : ℚ), (68304807879/4536132812500 : ℚ), (4953268020213/2011718750000 : ℚ)]
          pairLower := ![(-103/5632 : ℚ), (1/704 : ℚ), (45819/49408 : ℚ)]
          pairUpper := ![(13471/180224 : ℚ), (945/11264 : ℚ), (1493/1544 : ℚ)]
          anchorPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(7434067737489/10000000000000 : ℚ),(743406773749/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(10893600457/2000000000000 : ℚ),(27234001143/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(11617982463/500000000000 : ℚ),(232359649261/10000000000000 : ℚ)⟩, ⟨(2074246692967/2500000000000 : ℚ),(8296986771869/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(93874489099/2500000000000 : ℚ),(375497956397/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(203175511/10000000000000 : ℚ),(25396939/1250000000000 : ℚ)⟩, ⟨(40981/2000000000000 : ℚ),(102453/5000000000000 : ℚ)⟩, ⟨(1019718996303/1250000000000 : ℚ),(326310078817/400000000000 : ℚ)⟩]
          upperPowers := ![⟨(454627263/500000000000 : ℚ),(9092545261/10000000000000 : ℚ)⟩, ⟨(12419260883/10000000000000 : ℚ),(3104815221/2500000000000 : ℚ)⟩, ⟨(4566503406891/5000000000000 : ℚ),(9133006813783/10000000000000 : ℚ)⟩] }
        { offset := ![(-63706348487/16000000000000 : ℚ), (-103507031957403/80000000000000 : ℚ), (-7/4 : ℚ), (-692382649291/80000000000000 : ℚ)]
          slope := ![(-4576456054269/80000000000000 : ℚ), (181534170177987/80000000000000 : ℚ), (11/4 : ℚ), (7500789056431/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(238039081177/1397250000000000 : ℚ), (-175411239473/9290000000000000 : ℚ), (-77592406523221/51500000000000 : ℚ)]
          pairSlope := ![(11469802168/1364501953125 : ℚ), (30172379303/2268066406250 : ℚ), (10062731821857/4023437500000 : ℚ)]
          pairLower := ![(-103/5632 : ℚ), (1/704 : ℚ), (45819/49408 : ℚ)]
          pairUpper := ![(13471/180224 : ℚ), (945/11264 : ℚ), (1493/1544 : ℚ)]
          anchorPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(7393359425527/10000000000000 : ℚ),(924169928191/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(49455903519/10000000000000 : ℚ),(309099397/62500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(208020729739/10000000000000 : ℚ),(10401036487/500000000000 : ℚ)⟩, ⟨(2062888297477/2500000000000 : ℚ),(8251553189909/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(34094495711/1000000000000 : ℚ),(340944957111/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(166333639/10000000000000 : ℚ),(4158341/250000000000 : ℚ)⟩, ⟨(14763/1000000000000 : ℚ),(147631/10000000000000 : ℚ)⟩, ⟨(507940603671/625000000000 : ℚ),(8127049658737/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7986653299/10000000000000 : ℚ),(79866533/100000000000 : ℚ)⟩, ⟨(5485960961/5000000000000 : ℚ),(10971921923/10000000000000 : ℚ)⟩, ⟨(9117681288867/10000000000000 : ℚ),(2279420322217/2500000000000 : ℚ)⟩] }
      )
      (.split 2 (-7/64 : ℚ)
        (.cell
          { offset := ![(-1459567171677/200000000000000 : ℚ), (-308472204857237/200000000000000 : ℚ), (-17/10 : ℚ), (-1541039068653/200000000000000 : ℚ)]
            slope := ![(-3490840238859/40000000000000 : ℚ), (507906532665819/200000000000000 : ℚ), (27/10 : ℚ), (3612290432823/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(849340357467/23390000000000000 : ℚ), (-67176166797/9475000000000000 : ℚ), (-113372716151407/70097656250000 : ℚ)]
            pairSlope := ![(11442155912/2855224609375 : ℚ), (23158545861/4626464843750 : ℚ), (183470372401407/70097656250000 : ℚ)]
            pairLower := ![(-95/11264 : ℚ), (1/704 : ℚ), (95227/98816 : ℚ)]
            pairUpper := ![(1959/45056 : ℚ), (1959/45056 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(2683027889/625000000000 : ℚ),(1717137849/400000000000 : ℚ)⟩, ⟨(2268177976891/2500000000000 : ℚ),(1814542381513/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5665584811/1250000000000 : ℚ),(45324678489/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(161612974021/5000000000000 : ℚ),(323225948043/10000000000000 : ℚ)⟩, ⟨(293927391589/312500000000 : ℚ),(9405676530849/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(83617834093/2500000000000 : ℚ),(334471336373/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3141909/1250000000000 : ℚ),(25135273/10000000000000 : ℚ)⟩, ⟨(40981/2000000000000 : ℚ),(102453/5000000000000 : ℚ)⟩, ⟨(5655860193/6250000000 : ℚ),(9049376308801/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(263190907/1250000000000 : ℚ),(2105527257/10000000000000 : ℚ)⟩, ⟨(263190907/1250000000000 : ℚ),(2105527257/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-543294305397/80000000000000 : ℚ), (-126789272636093/80000000000000 : ℚ), (-7/4 : ℚ), (-574197846191/80000000000000 : ℚ)]
            slope := ![(-6428221697293/80000000000000 : ℚ), (206552318324143/80000000000000 : ℚ), (11/4 : ℚ), (1331712184121/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(90348114581/2923750000000000 : ℚ), (-22982288299/3790000000000000 : ℚ), (-116600462132713/70097656250000 : ℚ)]
            pairSlope := ![(9791175977/2855224609375 : ℚ), (3959697577/925292968750 : ℚ), (186698118382713/70097656250000 : ℚ)]
            pairLower := ![(-95/11264 : ℚ), (1/704 : ℚ), (95227/98816 : ℚ)]
            pairUpper := ![(1959/45056 : ℚ), (1959/45056 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(19403368049/5000000000000 : ℚ),(38806736099/10000000000000 : ℚ)⟩, ⟨(4528188308431/5000000000000 : ℚ),(9056376616863/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41014131869/10000000000000 : ℚ),(4101413187/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(292191895331/10000000000000 : ℚ),(73047973833/2500000000000 : ℚ)⟩, ⟨(4694370871003/5000000000000 : ℚ),(9388741742007/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(302661860027/10000000000000 : ℚ),(75665465007/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19796351/10000000000000 : ℚ),(154659/78125000000 : ℚ)⟩, ⟨(14763/1000000000000 : ℚ),(147631/10000000000000 : ℚ)⟩, ⟨(4516326118179/5000000000000 : ℚ),(9032652236359/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(360002033/2000000000000 : ℚ),(900005083/5000000000000 : ℚ)⟩, ⟨(360002033/2000000000000 : ℚ),(900005083/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-450580350969/200000000000000 : ℚ), (-309738644370319/200000000000000 : ℚ), (-17/10 : ℚ), (-580149267247/40000000000000 : ℚ)]
            slope := ![(-8327303169921/200000000000000 : ℚ), (509218453644309/200000000000000 : ℚ), (27/10 : ℚ), (5379469711677/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1818151264431/2897500000000000 : ℚ), (-1015231742397/1182500000000000 : ℚ), (-109000008968301/67255859375000 : ℚ)]
            pairSlope := ![(31525372043/1414794921875 : ℚ), (1314184837/52490234375 : ℚ), (176255868343301/67255859375000 : ℚ)]
            pairLower := ![(731/22528 : ℚ), (59/1408 : ℚ), (190745/197632 : ℚ)]
            pairUpper := ![(945/11264 : ℚ), (945/11264 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(6626181631/5000000000000 : ℚ),(13252363263/10000000000000 : ℚ)⟩, ⟨(9109960128537/10000000000000 : ℚ),(4554980064269/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(85316068711/10000000000000 : ℚ),(10664508589/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(154209317961/10000000000000 : ℚ),(77104658981/5000000000000 : ℚ)⟩, ⟨(9429971363783/10000000000000 : ℚ),(1178746420473/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(498099047377/10000000000000 : ℚ),(249049523689/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(955489231/10000000000000 : ℚ),(59718077/625000000000 : ℚ)⟩, ⟨(1905782187/10000000000000 : ℚ),(476445547/2500000000000 : ℚ)⟩, ⟨(4543378579421/5000000000000 : ℚ),(9086757158843/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(12419260883/10000000000000 : ℚ),(3104815221/2500000000000 : ℚ)⟩, ⟨(12419260883/10000000000000 : ℚ),(3104815221/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-164108283651/80000000000000 : ℚ), (-127319468507249/80000000000000 : ℚ), (-7/4 : ℚ), (-1093565063511/80000000000000 : ℚ)]
            slope := ![(-3000837186457/80000000000000 : ℚ), (207101555040303/80000000000000 : ℚ), (11/4 : ℚ), (10032846048797/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6499061172133/11590000000000000 : ℚ), (-3641946481661/4730000000000000 : ℚ), (-28026863210279/16813964843750 : ℚ)]
            pairSlope := ![(111836352111/5659179687500 : ℚ), (1168209729/52490234375 : ℚ), (44840828054029/16813964843750 : ℚ)]
            pairLower := ![(731/22528 : ℚ), (59/1408 : ℚ), (190745/197632 : ℚ)]
            pairUpper := ![(945/11264 : ℚ), (945/11264 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(11722020259/10000000000000 : ℚ),(586101013/500000000000 : ℚ)⟩, ⟨(2273561937629/2500000000000 : ℚ),(9094247750517/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(78111790249/10000000000000 : ℚ),(312447161/40000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(136401690293/10000000000000 : ℚ),(68200845147/5000000000000 : ℚ)⟩, ⟨(4706853523643/5000000000000 : ℚ),(9413707047287/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(456038456763/10000000000000 : ℚ),(114009614191/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(804980821/10000000000000 : ℚ),(402490411/5000000000000 : ℚ)⟩, ⟨(162624409/1000000000000 : ℚ),(1626244091/10000000000000 : ℚ)⟩, ⟨(9070656413387/10000000000000 : ℚ),(2267664103347/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(5485960961/5000000000000 : ℚ),(10971921923/10000000000000 : ℚ)⟩, ⟨(5485960961/5000000000000 : ℚ),(10971921923/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell1111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell111RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell1111Data) reserveBounds (by decide +kernel)

private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  covered_rational_split 0 cell1110Proof cell1111Proof

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 2 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![63/64,0,-1/4,3/4] : Fin 4 → ℝ) i) ((![1,1,-1/16,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![63/64,0,-1/4,3/4] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1,1,-1/16,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![63/64,0,-1/4,3/4] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1,1,-1/16,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart050
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![1/2,1/4,1/8,0] : Fin 4 → ℝ) i) ((![3/4,1/2,1/2,1] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![63/64,0,-1/4,3/4] : Fin 4 → ℝ) i) ((![1,1,-1/16,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart036.checkedPacket, HlawkaHalfFarEta12CoverPart050.checkedPacket⟩

#print axioms solution
