-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_half_far_relative_gap_bundle_006
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:08:51.021416+00:00
-- url     : https://prove2.me/submissions/c93cd317-cbed-4dae-a87f-807273696731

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
namespace HlawkaHalfFarEta12CoverPart023
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 1 (1/2 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 3 (1/2 : ℚ)) 2 (1/8 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/4 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/4 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 1 (3/4 : ℚ)

private def cell00Data : CertificateTree :=
  (.split 3 (1/4 : ℚ)
    (.split 2 (-1/16 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-12387690138971/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (67093233954327/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(10564806145003/785000000000000 : ℚ), (-182003420485303/648500000000000 : ℚ), (-10642496408521/142000000000000 : ℚ)]
          pairSlope := ![(-100330060827/2453125000000 : ℚ), (408530255940807/405312500000000 : ℚ), (757242438843/1386718750000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (17/52 : ℚ), (13/88 : ℚ)]
          pairUpper := ![(61/384 : ℚ), (173/224 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(72868765523/2000000000000 : ℚ),(11385744613/312500000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24849345909/200000000000 : ℚ),(1242467295451/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(2860973537/500000000000 : ℚ),(57219470741/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(543858949/78125000000 : ℚ),(69613945473/10000000000000 : ℚ)⟩, ⟨(311124954633/625000000000 : ℚ),(4977999274129/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-4797343043973/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (25708040137351/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(19574836377341/1570000000000000 : ℚ), (-3638993742606149/12970000000000000 : ℚ), (-31339959106607/426000000000000 : ℚ)]
          pairSlope := ![(-472424689833/12265625000000 : ℚ), (202566897255359/202656250000000 : ℚ), (1109097082753/2080078125000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (17/52 : ℚ), (13/88 : ℚ)]
          pairUpper := ![(61/384 : ℚ), (173/224 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(171333680141/5000000000000 : ℚ),(342667360283/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(116854727897/1000000000000 : ℚ),(1168547278971/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(812525307/156250000000 : ℚ),(52001619649/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(63495972509/10000000000000 : ℚ),(6349597251/1000000000000 : ℚ)⟩, ⟨(1228527102437/2500000000000 : ℚ),(4914108409749/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩] }
      )
      (.split 1 (5/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-36489845012297/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (132461423058681/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(13575604919589/1870000000000000 : ℚ), (-749574598480729/1510000000000000 : ℚ), (-283679105997057/1055000000000000 : ℚ)]
            pairSlope := ![(39146076891/365234375000 : ℚ), (123966174399869/94375000000000 : ℚ), (7490706560711/8242187500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (113/232 : ℚ), (131/352 : ℚ)]
            pairUpper := ![(155/512 : ℚ), (13/16 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(536615367827/5000000000000 : ℚ),(214646147131/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2452989315901/10000000000000 : ℚ),(1226494657951/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(716909346703/5000000000000 : ℚ),(1433818693407/10000000000000 : ℚ)⟩, ⟨(693373607793/10000000000000 : ℚ),(346686803897/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(99267411899/2500000000000 : ℚ),(397069647597/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-14416870905581/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (51780734877971/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(12726163588407/1870000000000000 : ℚ), (-94418322003417/188750000000000 : ℚ), (-11310917935053/42200000000000 : ℚ)]
            pairSlope := ![(73831735317/730468750000 : ℚ), (24745068172911/18875000000000 : ℚ), (14795273065397/16484375000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (113/232 : ℚ), (131/352 : ℚ)]
            pairUpper := ![(155/512 : ℚ), (13/16 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(514888246627/5000000000000 : ℚ),(205955298651/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(117683488359/500000000000 : ℚ),(2353669767181/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(1383164268233/10000000000000 : ℚ),(691582134117/5000000000000 : ℚ)⟩, ⟨(659938915117/10000000000000 : ℚ),(329969457559/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(74808297817/2000000000000 : ℚ),(187020744543/5000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-24619326340523/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (103392330226839/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(5291913938073/710000000000000 : ℚ), (-195189146884923/490000000000000 : ℚ), (-98323881160507/601250000000000 : ℚ)]
            pairSlope := ![(76463805489/693359375000 : ℚ), (8935997586581/7656250000000 : ℚ), (26500989372627/37578125000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (89/208 : ℚ), (97/352 : ℚ)]
            pairUpper := ![(59/192 : ℚ), (25/32 : ℚ), (79/128 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(724097833543/10000000000000 : ℚ),(90512229193/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(957336390989/5000000000000 : ℚ),(1914672781979/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(5053031643/50000000000 : ℚ),(1010606328601/10000000000000 : ℚ)⟩, ⟨(308048069259/10000000000000 : ℚ),(15402403463/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(206707920647/5000000000000 : ℚ),(82683168259/2000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-9656292621063/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (40123829720667/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(4964854720359/710000000000000 : ℚ), (-147001084538587/367500000000000 : ℚ), (-778164182759423/4810000000000000 : ℚ)]
            pairSlope := ![(1154543758197/11093750000000 : ℚ), (26671538042747/22968750000000 : ℚ), (12999951113457/18789062500000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (89/208 : ℚ), (97/352 : ℚ)]
            pairUpper := ![(59/192 : ℚ), (25/32 : ℚ), (79/128 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(689735187217/10000000000000 : ℚ),(344867593609/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(227976305231/1250000000000 : ℚ),(1823810441849/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(36102722871/1250000000000 : ℚ),(288821782969/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(389730731899/10000000000000 : ℚ),(3897307319/100000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (1/8 : ℚ)
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-8222693341559/40000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (142794617311107/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(3006955653079/405000000000000 : ℚ), (-6918426613020447/16270000000000000 : ℚ), (-773918668440757/2630000000000000 : ℚ)]
            pairSlope := ![(146547160679/843750000000 : ℚ), (60764982672947/50843750000000 : ℚ), (40779221808809/41093750000000 : ℚ)]
            pairLower := ![(-1/24 : ℚ), (21/46 : ℚ), (127/352 : ℚ)]
            pairUpper := ![(73/192 : ℚ), (173/224 : ℚ), (47/64 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1209219609051/10000000000000 : ℚ),(302304902263/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(132217238251/500000000000 : ℚ),(2644344765021/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩, ⟨(601888373929/5000000000000 : ℚ),(1203776747859/10000000000000 : ℚ)⟩, ⟨(318841511681/5000000000000 : ℚ),(637683023363/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(91826581719/1250000000000 : ℚ),(734612653753/10000000000000 : ℚ)⟩, ⟨(311124954633/625000000000 : ℚ),(4977999274129/10000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-16279556603363/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (55943561751429/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(5716383362347/810000000000000 : ℚ), (-6952311438296453/16270000000000000 : ℚ), (-30935878973919/105200000000000 : ℚ)]
            pairSlope := ![(349168379677/2109375000000 : ℚ), (151203700501021/127109375000000 : ℚ), (8079138330703/8218750000000 : ℚ)]
            pairLower := ![(-1/24 : ℚ), (21/46 : ℚ), (127/352 : ℚ)]
            pairUpper := ![(73/192 : ℚ), (173/224 : ℚ), (47/64 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1162825471667/10000000000000 : ℚ),(290706367917/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2542889170519/10000000000000 : ℚ),(63572229263/250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩, ⟨(36171710397/312500000000 : ℚ),(231498946541/2000000000000 : ℚ)⟩, ⟨(37874588709/625000000000 : ℚ),(121198683869/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(174984465417/2500000000000 : ℚ),(699937861669/10000000000000 : ℚ)⟩, ⟨(1228527102437/2500000000000 : ℚ),(4914108409749/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-13225424987191/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (192603682315017/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-7319234223587/180000000000000 : ℚ), (-56939533427063/101000000000000 : ℚ), (-1976385078193989/4570000000000000 : ℚ)]
            pairSlope := ![(28501510279/75000000000 : ℚ), (44075203264223/31562500000000 : ℚ), (8646080553407/7140625000000 : ℚ)]
            pairLower := ![(11/96 : ℚ), (99/184 : ℚ), (643/1408 : ℚ)]
            pairUpper := ![(47/96 : ℚ), (13/16 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1944915439291/10000000000000 : ℚ),(486228859823/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(713346971537/2000000000000 : ℚ),(1783367428843/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩, ⟨(375177598313/2000000000000 : ℚ),(937943995783/5000000000000 : ℚ)⟩, ⟨(1204876291837/10000000000000 : ℚ),(602438145919/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(145389113079/1000000000000 : ℚ),(1453891130791/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-26415586303593/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (76124596184747/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14216480357101/360000000000000 : ℚ), (-71854662814007/126250000000000 : ℚ), (-993408613904569/2285000000000000 : ℚ)]
            pairSlope := ![(1377031355711/3750000000000 : ℚ), (17622190632269/12625000000000 : ℚ), (5380857093777/4462890625000 : ℚ)]
            pairLower := ![(11/96 : ℚ), (99/184 : ℚ), (643/1408 : ℚ)]
            pairUpper := ![(47/96 : ℚ), (13/16 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(235853449139/1250000000000 : ℚ),(1886827593113/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216263057343/625000000000 : ℚ),(3460208917489/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩, ⟨(1818644325513/10000000000000 : ℚ),(909322162757/5000000000000 : ℚ)⟩, ⟨(1158571590309/10000000000000 : ℚ),(115857159031/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(8768054403/62500000000 : ℚ),(1402888704481/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (-1/16 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-28822312635571/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (114179502426831/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(122015314709799/12610000000000000 : ℚ), (-26851326823601/124375000000000 : ℚ), (-1503794890273/5000000000000 : ℚ)]
            pairSlope := ![(5829822415149/49257812500000 : ℚ), (100723949113749/124375000000000 : ℚ), (229764837079/229492187500 : ℚ)]
            pairLower := ![(-19/256 : ℚ), (17/52 : ℚ), (47/128 : ℚ)]
            pairUpper := ![(385/1184 : ℚ), (31/48 : ℚ), (47/64 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169543015503/2000000000000 : ℚ),(211928769379/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1057217615063/5000000000000 : ℚ),(2114435230127/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(8920451087/10000000000000 : ℚ),(557528193/625000000000 : ℚ)⟩, ⟨(488655802251/10000000000000 : ℚ),(122163950563/2500000000000 : ℚ)⟩, ⟨(668647612717/10000000000000 : ℚ),(334323806359/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(240804377509/5000000000000 : ℚ),(481608755019/10000000000000 : ℚ)⟩, ⟨(1535660582071/5000000000000 : ℚ),(3071321164143/10000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-11337850323573/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (44439569502361/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(172101137140849/18915000000000000 : ℚ), (-426779596317499/1990000000000000 : ℚ), (-300637419523/1000000000000 : ℚ)]
            pairSlope := ![(16556373768803/147773437500000 : ℚ), (49584986711559/62187500000000 : ℚ), (1937421069/1953125000 : ℚ)]
            pairLower := ![(-19/256 : ℚ), (17/52 : ℚ), (47/128 : ℚ)]
            pairUpper := ![(385/1184 : ℚ), (31/48 : ℚ), (47/64 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(404923225841/5000000000000 : ℚ),(809846451683/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(80799217277/400000000000 : ℚ),(1009990215963/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3916359063/5000000000000 : ℚ),(7832718127/10000000000000 : ℚ)⟩, ⟨(9241773797/200000000000 : ℚ),(462088689851/10000000000000 : ℚ)⟩, ⟨(635977414489/10000000000000 : ℚ),(63597741449/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(91060455889/2000000000000 : ℚ),(227651139723/5000000000000 : ℚ)⟩, ⟨(751227130303/2500000000000 : ℚ),(3004908521213/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-51779099444149/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (165113310600351/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3453042258978097/135390000000000000 : ℚ), (-302822267379007/875000000000000 : ℚ), (-3586656255978209/8170000000000000 : ℚ)]
            pairSlope := ![(40876678276091/132216796875000 : ℚ), (114297846622713/109375000000000 : ℚ), (972735012627/797851562500 : ℚ)]
            pairLower := ![(89/1024 : ℚ), (89/208 : ℚ), (1183/2560 : ℚ)]
            pairUpper := ![(263/592 : ℚ), (17/24 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(380728672383/2500000000000 : ℚ),(1522914689533/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1528826950003/5000000000000 : ℚ),(3057653900007/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13662907717/10000000000000 : ℚ),(6831453859/5000000000000 : ℚ)⟩, ⟨(5053031643/50000000000 : ℚ),(1010606328601/10000000000000 : ℚ)⟩, ⟨(621986428257/5000000000000 : ℚ),(248794571303/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(55921899813/500000000000 : ℚ),(1118437996261/10000000000000 : ℚ)⟩, ⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-20590551261809/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (64964390587701/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1666531414528199/67695000000000000 : ℚ), (-86602669871421/250000000000000 : ℚ), (-1803168781953889/4085000000000000 : ℚ)]
            pairSlope := ![(39289620541583/132216796875000 : ℚ), (16186882275057/15625000000000 : ℚ), (1937524501137/1595703125000 : ℚ)]
            pairLower := ![(89/1024 : ℚ), (89/208 : ℚ), (1183/2560 : ℚ)]
            pairUpper := ![(263/592 : ℚ), (17/24 : ℚ), (25/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(367688415389/2500000000000 : ℚ),(1470753661557/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(590585368979/2000000000000 : ℚ),(92278963903/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(241839721/200000000000 : ℚ),(12091986051/10000000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(1196873201691/10000000000000 : ℚ),(299218300423/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1073973622309/10000000000000 : ℚ),(107397362231/1000000000000 : ℚ)⟩, ⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell00Data) reserveBounds (by decide +kernel)

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (1/4 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 3 (1/4 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-735452673781/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (31229911725399/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(36745129428071/2645000000000000 : ℚ), (-2595252341680181/16270000000000000 : ℚ), (-340751603483/34000000000000 : ℚ)]
          pairSlope := ![(-161853714359/4132812500000 : ℚ), (76762419993373/101687500000000 : ℚ), (947274794939/3187500000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (11/46 : ℚ), (3/88 : ℚ)]
          pairUpper := ![(209/1280 : ℚ), (109/160 : ℚ), (15/32 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(54077402483/5000000000000 : ℚ),(108154804967/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(289165849309/5000000000000 : ℚ),(578331698619/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(3281966399/156250000000 : ℚ),(210045849537/10000000000000 : ℚ)⟩, ⟨(272938111/2500000000000 : ℚ),(218350489/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(37488499579/5000000000000 : ℚ),(74976999159/10000000000000 : ℚ)⟩, ⟨(3547542370987/10000000000000 : ℚ),(886885592747/2500000000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-278482103639/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (11700195506703/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(68097072675409/5290000000000000 : ℚ), (-643066520486813/4067500000000000 : ℚ), (-4928360285273/510000000000000 : ℚ)]
          pairSlope := ![(-30497823181/826562500000 : ℚ), (75544993970267/101687500000000 : ℚ), (6841154391203/23906250000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (11/46 : ℚ), (3/88 : ℚ)]
          pairUpper := ![(209/1280 : ℚ), (109/160 : ℚ), (15/32 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(19891578831/2000000000000 : ℚ),(24864473539/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(265913534243/5000000000000 : ℚ),(531827068487/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(195544608883/10000000000000 : ℚ),(48886152221/2500000000000 : ℚ)⟩, ⟨(46102673/500000000000 : ℚ),(922053461/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(13696350643/2000000000000 : ℚ),(535013697/78125000000 : ℚ)⟩, ⟨(217506847757/625000000000 : ℚ),(3480109564113/10000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-1017299283297/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (13905594901233/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(41828920664493/2935000000000000 : ℚ), (-118003409199/1906250000000 : ℚ), (203903845679803/13570000000000000 : ℚ)]
          pairSlope := ![(-346011171913/9171875000000 : ℚ), (2499020851177/4765625000000 : ℚ), (58102219164/331298828125 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (1/8 : ℚ), (-7/88 : ℚ)]
          pairUpper := ![(235/1408 : ℚ), (77/128 : ℚ), (103/256 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(14960283577/5000000000000 : ℚ),(5984113431/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(257511016689/10000000000000 : ℚ),(25751101669/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(5378132499/5000000000000 : ℚ),(10756264999/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(39776454051/5000000000000 : ℚ),(79552908103/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(427939726419/5000000000000 : ℚ),(855879452839/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-376146095049/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (5087181056133/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(77532989388907/5870000000000000 : ℚ), (-37020338054199/610000000000000 : ℚ), (32868340891/2300000000000 : ℚ)]
          pairSlope := ![(-326105692407/9171875000000 : ℚ), (121950114199/238281250000 : ℚ), (7535128557/44921875000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (1/8 : ℚ), (-7/88 : ℚ)]
          pairUpper := ![(235/1408 : ℚ), (77/128 : ℚ), (103/256 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3358447277/1250000000000 : ℚ),(26867578217/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(231235502551/10000000000000 : ℚ),(28904437819/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(9477466579/10000000000000 : ℚ),(473873329/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(14548201787/2000000000000 : ℚ),(9092626117/1250000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(817791257239/10000000000000 : ℚ),(20444781431/250000000000 : ℚ)⟩] }
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-15529362768547/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (77354440469037/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(18187890348353/2390000000000000 : ℚ), (-1019667384028981/3535000000000000 : ℚ), (-2115386698479/25000000000000 : ℚ)]
          pairSlope := ![(210592104277/1867187500000 : ℚ), (872303332113/883750000000 : ℚ), (462695980549/878906250000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (65/184 : ℚ), (63/352 : ℚ)]
          pairUpper := ![(199/640 : ℚ), (59/80 : ℚ), (9/16 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(456745963779/10000000000000 : ℚ),(22837298189/500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(286497927663/2000000000000 : ℚ),(358122409579/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(602362519033/10000000000000 : ℚ),(301181259517/5000000000000 : ℚ)⟩, ⟨(96062590089/10000000000000 : ℚ),(9606259009/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(10669827181/250000000000 : ℚ),(426793087241/10000000000000 : ℚ)⟩, ⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩, ⟨(2115099596121/10000000000000 : ℚ),(1057549798061/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-6039234806063/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (5952827902461/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(17074836533179/2390000000000000 : ℚ), (-145543714318113/505000000000000 : ℚ), (-311166443887/3750000000000 : ℚ)]
          pairSlope := ![(99424027159/933593750000 : ℚ), (6171814650361/6312500000000 : ℚ), (4327344092731/8437500000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (65/184 : ℚ), (63/352 : ℚ)]
          pairUpper := ![(199/640 : ℚ), (59/80 : ℚ), (9/16 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(431373914717/10000000000000 : ℚ),(215686957359/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1352915432377/10000000000000 : ℚ),(676457716189/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(571824445473/10000000000000 : ℚ),(285912222737/5000000000000 : ℚ)⟩, ⟨(22036072629/2500000000000 : ℚ),(88144290517/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(25161182571/625000000000 : ℚ),(402578921137/10000000000000 : ℚ)⟩, ⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩, ⟨(2055118878121/10000000000000 : ℚ),(1027559439061/5000000000000 : ℚ)⟩] }
      )
      (.split 0 (1/8 : ℚ)
        (.split 2 (1/32 : ℚ)
          (.cell
            { offset := ![(-4516406177/200000000000000 : ℚ), (-906383795953/200000000000000 : ℚ), (-17/10 : ℚ), (-6503349169781/200000000000000 : ℚ)]
              slope := ![(-459079398603/200000000000000 : ℚ), (12930701336073/200000000000000 : ℚ), (27/10 : ℚ), (44717222491119/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(41302620834043/8530000000000000 : ℚ), (-1914415087973/8750000000000 : ℚ), (-989512310308443/40957000000000000 : ℚ)]
              pairSlope := ![(2282390457127/33320312500000 : ℚ), (220890420091/273437500000 : ℚ), (12303225986623/39997070312500 : ℚ)]
              pairLower := ![(-1/16 : ℚ), (43/128 : ℚ), (29/352 : ℚ)]
              pairUpper := ![(677/2816 : ℚ), (163/256 : ℚ), (4567/10240 : ℚ)]
              anchorPowers := ![⟨(66417737/5000000000000 : ℚ),(5313419/400000000000 : ℚ)⟩, ⟨(13329173469/5000000000000 : ℚ),(26658346939/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9563748779/500000000000 : ℚ),(191274975581/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1062683793/1250000000000 : ℚ),(1700294069/2000000000000 : ℚ)⟩, ⟨(239457432149/10000000000000 : ℚ),(4789148643/200000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(414048356399/5000000000000 : ℚ),(828096712799/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(11825224729/10000000000000 : ℚ),(1182522473/1000000000000 : ℚ)⟩]
              upperPowers := ![⟨(213098920243/10000000000000 : ℚ),(53274730061/2500000000000 : ℚ)⟩, ⟨(1477844126503/5000000000000 : ℚ),(2955688253007/10000000000000 : ℚ)⟩, ⟨(565150157211/5000000000000 : ℚ),(1130300314423/10000000000000 : ℚ)⟩] }
            { offset := ![(-1510543073/80000000000000 : ℚ), (-13376777009/3200000000000 : ℚ), (-7/4 : ℚ), (-497731401893/16000000000000 : ℚ)]
              slope := ![(-151917472531/80000000000000 : ℚ), (944085314689/16000000000000 : ℚ), (11/4 : ℚ), (135447995793/640000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(7646218106213/1706000000000000 : ℚ), (-167345518453329/770000000000000 : ℚ), (-4774896813030647/204785000000000000 : ℚ)]
              pairSlope := ![(532282054183/8330078125000 : ℚ), (239174284259/300781250000 : ℚ), (11826526612417/39997070312500 : ℚ)]
              pairLower := ![(-1/16 : ℚ), (43/128 : ℚ), (29/352 : ℚ)]
              pairUpper := ![(677/2816 : ℚ), (163/256 : ℚ), (4567/10240 : ℚ)]
              anchorPowers := ![⟨(26973983/2500000000000 : ℚ),(107895933/10000000000000 : ℚ)⟩, ⟨(119435509/50000000000 : ℚ),(23887101801/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2222015187/125000000000 : ℚ),(177761214961/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(345266983/500000000000 : ℚ),(6905339661/10000000000000 : ℚ)⟩, ⟨(214564844247/10000000000000 : ℚ),(26820605531/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(769590885187/10000000000000 : ℚ),(192397721297/2500000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(10437636537/10000000000000 : ℚ),(5218818269/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(24804990389/1250000000000 : ℚ),(198439923113/10000000000000 : ℚ)⟩, ⟨(722430405483/2500000000000 : ℚ),(2889721621933/10000000000000 : ℚ)⟩, ⟨(271394104871/2500000000000 : ℚ),(217115283897/2000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-348346939337/200000000000000 : ℚ), (-4024065561871/200000000000000 : ℚ), (-17/10 : ℚ), (-13408263253749/200000000000000 : ℚ)]
              slope := ![(7081688365533/200000000000000 : ℚ), (6610657436343/40000000000000 : ℚ), (27/10 : ℚ), (70522349752467/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-2360970820343/497500000000000 : ℚ), (-102761879545707/355000000000000 : ℚ), (-150201678853477/2367250000000000 : ℚ)]
              pairSlope := ![(4807826802757/31093750000000 : ℚ), (162845097811/173339843750 : ℚ), (16066835443087/36988281250000 : ℚ)]
              pairLower := ![(1/32 : ℚ), (101/256 : ℚ), (115/704 : ℚ)]
              pairUpper := ![(221/704 : ℚ), (43/64 : ℚ), (1279/2560 : ℚ)]
              anchorPowers := ![⟨(5122749107/5000000000000 : ℚ),(2049099643/2000000000000 : ℚ)⟩, ⟨(23670973893/2000000000000 : ℚ),(59177434733/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(98590170983/2500000000000 : ℚ),(394360683933/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(131142377139/10000000000000 : ℚ),(6557118857/500000000000 : ℚ)⟩, ⟨(153024477693/2500000000000 : ℚ),(612097910773/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(65298471993/500000000000 : ℚ),(1305969439861/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(75065086479/10000000000000 : ℚ),(938313581/125000000000 : ℚ)⟩]
              upperPowers := ![⟨(27371145709/625000000000 : ℚ),(87587666269/2000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩, ⟨(383921622599/2500000000000 : ℚ),(1535686490397/10000000000000 : ℚ)⟩] }
            { offset := ![(-126270127561/80000000000000 : ℚ), (-1526273726037/80000000000000 : ℚ), (-7/4 : ℚ), (-5200195566059/80000000000000 : ℚ)]
              slope := ![(2539833422621/80000000000000 : ℚ), (2480800468949/16000000000000 : ℚ), (11/4 : ℚ), (27061615868683/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-8931950553291/1990000000000000 : ℚ), (-51268182809379/177500000000000 : ℚ), (-5858637362738539/94690000000000000 : ℚ)]
              pairSlope := ![(907639160307/6218750000000 : ℚ), (160945464839/173339843750 : ℚ), (15562290751491/36988281250000 : ℚ)]
              pairLower := ![(1/32 : ℚ), (101/256 : ℚ), (115/704 : ℚ)]
              pairUpper := ![(221/704 : ℚ), (43/64 : ℚ), (1279/2560 : ℚ)]
              anchorPowers := ![⟨(1127411853/1250000000000 : ℚ),(360771793/400000000000 : ℚ)⟩, ⟨(54509775929/5000000000000 : ℚ),(109019551859/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(371442540431/10000000000000 : ℚ),(23215158777/625000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(23089394751/2000000000000 : ℚ),(28861743439/2500000000000 : ℚ)⟩, ⟨(563818288397/10000000000000 : ℚ),(281909144199/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(9609948817/78125000000 : ℚ),(1230073448577/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(4285231273/625000000000 : ℚ),(68563700369/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(82657817821/2000000000000 : ℚ),(206644544553/5000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩, ⟨(1483317405049/10000000000000 : ℚ),(29666348101/200000000000 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-8275826603567/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (52045222293387/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(17309323776757/2510000000000000 : ℚ), (-2332141711155509/18410000000000000 : ℚ), (-11692590134377/328750000000000 : ℚ)]
            pairSlope := ![(198768690329/1960937500000 : ℚ), (68248937852199/115062500000000 : ℚ), (1586406043073/4109375000000 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (41/160 : ℚ), (31/320 : ℚ)]
            pairUpper := ![(207/704 : ℚ), (43/78 : ℚ), (65/128 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(243406664809/10000000000000 : ℚ),(24340666481/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24095010321/250000000000 : ℚ),(963800412841/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(18313511769/10000000000000 : ℚ),(1831351177/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(183503248733/5000000000000 : ℚ),(367006497467/10000000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(802359777421/5000000000000 : ℚ),(1604719554843/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-3181103278133/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (19793703328597/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(16200341364591/2510000000000000 : ℚ), (-573873018452597/4602500000000000 : ℚ), (-90881843358507/2630000000000000 : ℚ)]
            pairSlope := ![(374368885671/3921875000000 : ℚ), (16651726027521/28765625000000 : ℚ), (19187036939/51367187500 : ℚ)]
            pairLower := ![(-1/16 : ℚ), (41/160 : ℚ), (31/320 : ℚ)]
            pairUpper := ![(207/704 : ℚ), (43/78 : ℚ), (65/128 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(113610831361/5000000000000 : ℚ),(227221662723/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(899713787663/10000000000000 : ℚ),(56232111729/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(1629604509/1000000000000 : ℚ),(16296045091/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(34521816311/1000000000000 : ℚ),(345218163111/10000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(155125900021/1000000000000 : ℚ),(1551259000211/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (-1/16 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 2 (-1/16 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-24235024349703/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (102373193243169/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(409562878944867/97330000000000000 : ℚ), (-5272489003865389/20110000000000000 : ℚ), (-445773575140451/2575500000000000 : ℚ)]
          pairSlope := ![(14455696531561/76039062500000 : ℚ), (113821988182773/125687500000000 : ℚ), (14887177600933/20121093750000 : ℚ)]
          pairLower := ![(-13/592 : ℚ), (14/39 : ℚ), (97/352 : ℚ)]
          pairUpper := ![(249/640 : ℚ), (109/160 : ℚ), (821/1280 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(712794833813/10000000000000 : ℚ),(356397416907/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1895799874873/10000000000000 : ℚ),(947899937437/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(166474779/5000000000000 : ℚ),(332949559/10000000000000 : ℚ)⟩, ⟨(15725746337/250000000000 : ℚ),(629029853481/10000000000000 : ℚ)⟩, ⟨(308048069259/10000000000000 : ℚ),(15402403463/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(24428810977/312500000000 : ℚ),(156344390253/2000000000000 : ℚ)⟩, ⟨(3547542370987/10000000000000 : ℚ),(886885592747/2500000000000 : ℚ)⟩, ⟨(602961526613/2000000000000 : ℚ),(1507403816533/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-9502791087577/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (39716756451669/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(390288612402359/97330000000000000 : ℚ), (-5254966865583903/20110000000000000 : ℚ), (-2944076376554107/17170000000000000 : ℚ)]
          pairSlope := ![(5516006329957/30415625000000 : ℚ), (56208565133097/62843750000000 : ℚ), (9752530195111/13414062500000 : ℚ)]
          pairLower := ![(-13/592 : ℚ), (14/39 : ℚ), (97/352 : ℚ)]
          pairUpper := ![(249/640 : ℚ), (109/160 : ℚ), (821/1280 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(21211587249/312500000000 : ℚ),(678770791969/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1805307111439/10000000000000 : ℚ),(22566338893/125000000000 : ℚ)⟩]
          lowerPowers := ![⟨(137540161/5000000000000 : ℚ),(275080323/10000000000000 : ℚ)⟩, ⟨(298809522233/5000000000000 : ℚ),(597619044467/10000000000000 : ℚ)⟩, ⟨(36102722871/1250000000000 : ℚ),(288821782969/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(745681341127/10000000000000 : ℚ),(93210167641/1250000000000 : ℚ)⟩, ⟨(217506847757/625000000000 : ℚ),(3480109564113/10000000000000 : ℚ)⟩, ⟨(2948602745271/10000000000000 : ℚ),(368575343159/1250000000000 : ℚ)⟩] }
      )
      (.split 3 (3/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-4716948448831/200000000000000 : ℚ), (-17/10 : ℚ), (-10158308479771/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (36530585633619/200000000000000 : ℚ), (27/10 : ℚ), (59213974206087/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(549683827555947/337885000000000000 : ℚ), (-2081324624017/17500000000000 : ℚ), (-319605814459697/4270625000000000 : ℚ)]
            pairSlope := ![(290909840764653/2639726562500000 : ℚ), (2370324605721/3828125000000 : ℚ), (7553234147833/16682128906250 : ℚ)]
            pairLower := ![(-19/1296 : ℚ), (7/32 : ℚ), (67/352 : ℚ)]
            pairUpper := ![(793/2816 : ℚ), (77/128 : ℚ), (1011/2048 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(27746755581/2000000000000 : ℚ),(69366888953/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59754755763/2000000000000 : ℚ),(2334170147/78125000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(169123081637/2500000000000 : ℚ),(676492326549/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(109655507789/1000000000000 : ℚ),(1096555077891/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(22368209/2000000000000 : ℚ),(55920523/5000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(113432309871/10000000000000 : ℚ),(7089519367/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(81652494707/2500000000000 : ℚ),(326609978829/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1486747609477/10000000000000 : ℚ),(743373804739/5000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-1794346101461/80000000000000 : ℚ), (-7/4 : ℚ), (-3919549171577/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (13749329582791/80000000000000 : ℚ), (11/4 : ℚ), (22605740229127/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(1030943740697739/675770000000000000 : ℚ), (-8203756798659/70000000000000 : ℚ), (-4993012420634451/68330000000000000 : ℚ)]
            pairSlope := ![(68265438372747/659931640625000 : ℚ), (1159395700003/1914062500000 : ℚ), (3659654071106/8341064453125 : ℚ)]
            pairLower := ![(-19/1296 : ℚ), (7/32 : ℚ), (67/352 : ℚ)]
            pairUpper := ![(793/2816 : ℚ), (77/128 : ℚ), (1011/2048 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(64083789337/5000000000000 : ℚ),(5126703147/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(17497987373/625000000000 : ℚ),(279967797969/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(62496952649/1000000000000 : ℚ),(624969526491/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(513766823389/5000000000000 : ℚ),(1027533646779/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(9055421/1000000000000 : ℚ),(90554211/10000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(26100774319/2500000000000 : ℚ),(104403097277/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(153278584339/5000000000000 : ℚ),(306557168679/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(71759319793/500000000000 : ℚ),(1435186395861/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-19913757126537/200000000000000 : ℚ), (-17/10 : ℚ), (-23395429942399/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (18093182945571/40000000000000 : ℚ), (27/10 : ℚ), (100125590560461/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1445954641302417/55750000000000000 : ℚ), (-2081324624017/17500000000000 : ℚ), (-14463028461786649/75930000000000000 : ℚ)]
            pairSlope := ![(7425290230479/27221679687500 : ℚ), (2370324605721/3828125000000 : ℚ), (5440971640973/7415039062500 : ℚ)]
            pairLower := ![(89/864 : ℚ), (7/32 : ℚ), (229/704 : ℚ)]
            pairUpper := ![(279/704 : ℚ), (77/128 : ℚ), (1523/2560 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(292849369507/5000000000000 : ℚ),(117139747803/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(688100880657/10000000000000 : ℚ),(344050440329/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(837647358591/5000000000000 : ℚ),(1675294717183/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1854177602971/10000000000000 : ℚ),(463544400743/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2701941403/1250000000000 : ℚ),(864621249/400000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(241034732023/5000000000000 : ℚ),(482069464047/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(102705850231/1250000000000 : ℚ),(821646801849/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩, ⟨(1230302303109/5000000000000 : ℚ),(2460604606219/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-7780033700107/80000000000000 : ℚ), (-7/4 : ℚ), (-9167590132733/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (6993958467507/16000000000000 : ℚ), (11/4 : ℚ), (38819420757799/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-695345781554191/27875000000000000 : ℚ), (-8203756798659/70000000000000 : ℚ), (-955086884376217/5062000000000000 : ℚ)]
            pairSlope := ![(113631510240369/435546875000000 : ℚ), (1159395700003/1914062500000 : ℚ), (7119890835343/9886718750000 : ℚ)]
            pairLower := ![(89/864 : ℚ), (7/32 : ℚ), (229/704 : ℚ)]
            pairUpper := ![(279/704 : ℚ), (77/128 : ℚ), (1523/2560 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(555716692863/10000000000000 : ℚ),(4341536663/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(327413933311/5000000000000 : ℚ),(654827866623/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(794768007671/5000000000000 : ℚ),(1589536015343/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(882259562677/5000000000000 : ℚ),(352903825071/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19293442561/10000000000000 : ℚ),(9646721281/5000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(56968236643/1250000000000 : ℚ),(91149178629/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(156897759543/2000000000000 : ℚ),(196122199429/2500000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩, ⟨(2397534302783/10000000000000 : ℚ),(37461473481/156250000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-17103946886607/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (82204126376913/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1439785402884871/192170000000000000 : ℚ), (-5613139320431/50000000000000 : ℚ), (-505045776340501/2770000000000000 : ℚ)]
          pairSlope := ![(203658226392141/1501328125000000 : ℚ), (38314369266667/68750000000000 : ℚ), (8200413742791/10820312500000 : ℚ)]
          pairLower := ![(-1/19 : ℚ), (11/46 : ℚ), (73/256 : ℚ)]
          pairUpper := ![(875/2592 : ℚ), (99/184 : ℚ), (31/48 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(503057261369/10000000000000 : ℚ),(50305726137/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1522298636609/10000000000000 : ℚ),(152229863661/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1763336843/5000000000000 : ℚ),(3526673687/10000000000000 : ℚ)⟩, ⟨(3281966399/156250000000 : ℚ),(210045849537/10000000000000 : ℚ)⟩, ⟨(67569983309/2000000000000 : ℚ),(168924958273/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(266426399081/5000000000000 : ℚ),(532852798163/10000000000000 : ℚ)⟩, ⟨(375177598313/2000000000000 : ℚ),(937943995783/5000000000000 : ℚ)⟩, ⟨(1535660582071/5000000000000 : ℚ),(3071321164143/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-6663483644213/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (31686802534783/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1358764619427453/192170000000000000 : ℚ), (-55146758221/500000000000 : ℚ), (-100138261483779/554000000000000 : ℚ)]
          pairSlope := ![(193008882749031/1501328125000000 : ℚ), (3733129348249/6875000000000 : ℚ), (8062808272953/10820312500000 : ℚ)]
          pairLower := ![(-1/19 : ℚ), (11/46 : ℚ), (73/256 : ℚ)]
          pairUpper := ![(875/2592 : ℚ), (99/184 : ℚ), (31/48 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(237981558721/5000000000000 : ℚ),(475963117443/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(720154603063/5000000000000 : ℚ),(1440309206127/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(760970123/2500000000000 : ℚ),(3043880493/10000000000000 : ℚ)⟩, ⟨(195544608883/10000000000000 : ℚ),(48886152221/2500000000000 : ℚ)⟩, ⟨(317305763561/10000000000000 : ℚ),(158652881781/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(15771606219/312500000000 : ℚ),(504691399009/10000000000000 : ℚ)⟩, ⟨(1818644325513/10000000000000 : ℚ),(909322162757/5000000000000 : ℚ)⟩, ⟨(751227130303/2500000000000 : ℚ),(3004908521213/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-11306173290523/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (63342961123131/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(380142027984591/56605000000000000 : ℚ), (-41385950770673/1030000000000000 : ℚ), (-3700808465663/34000000000000 : ℚ)]
          pairSlope := ![(64977422343141/442226562500000 : ℚ), (45139950697569/128750000000000 : ℚ), (200022691621/332031250000 : ℚ)]
          pairLower := ![(-29/656 : ℚ), (1/8 : ℚ), (13/64 : ℚ)]
          pairUpper := ![(245/704 : ℚ), (71/156 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(332534508543/10000000000000 : ℚ),(324740731/9765625000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(73313612411/625000000000 : ℚ),(1173017798577/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2202085757/10000000000000 : ℚ),(1101042879/5000000000000 : ℚ)⟩, ⟨(36446601231/10000000000000 : ℚ),(2277912577/625000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(578498514521/10000000000000 : ℚ),(289249257261/5000000000000 : ℚ)⟩, ⟨(596940617251/5000000000000 : ℚ),(1193881234503/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-4371106240393/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (24230026471871/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(719142910397589/113210000000000000 : ℚ), (-5012502112787/128750000000000 : ℚ), (-2732775686749/25500000000000 : ℚ)]
          pairSlope := ![(246640720215571/1768906250000000 : ℚ), (43483311073059/128750000000000 : ℚ), (2347011085003/3984375000000 : ℚ)]
          pairLower := ![(-29/656 : ℚ), (1/8 : ℚ), (13/64 : ℚ)]
          pairUpper := ![(245/704 : ℚ), (71/156 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(39027734289/1250000000000 : ℚ),(312221874313/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110136483963/1000000000000 : ℚ),(1101364839631/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(58878801/312500000000 : ℚ),(1884121633/10000000000000 : ℚ)⟩, ⟨(1642375811/500000000000 : ℚ),(32847516221/10000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(548759332753/10000000000000 : ℚ),(274379666377/5000000000000 : ℚ)⟩, ⟨(1147804210401/10000000000000 : ℚ),(573902105201/5000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 0 (1/8 : ℚ)
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-46122769617067/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (153514728980757/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-421567502998791/8656000000000000 : ℚ), (-3493758976438877/8810000000000000 : ℚ), (-845530908428051/2820000000000000 : ℚ)]
          pairSlope := ![(54443580077733/135250000000000 : ℚ), (124843074237609/110125000000000 : ℚ), (861022093921/881250000000 : ℚ)]
          pairLower := ![(311/2368 : ℚ), (71/156 : ℚ), (541/1408 : ℚ)]
          pairUpper := ![(159/320 : ℚ), (59/80 : ℚ), (451/640 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1356552047559/10000000000000 : ℚ),(33913801189/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(568573070299/2000000000000 : ℚ),(355358168937/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(41650715429/10000000000000 : ℚ),(4165071543/1000000000000 : ℚ)⟩, ⟨(596940617251/5000000000000 : ℚ),(1193881234503/10000000000000 : ℚ)⟩, ⟨(755797494381/10000000000000 : ℚ),(377898747191/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(756549412819/5000000000000 : ℚ),(1513098825639/10000000000000 : ℚ)⟩, ⟨(4394985702133/10000000000000 : ℚ),(2197492851067/5000000000000 : ℚ)⟩, ⟨(3886786926821/10000000000000 : ℚ),(1943393463411/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-18301998079663/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (60271635964441/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2050628035862209/43280000000000000 : ℚ), (-1752743900244619/4405000000000000 : ℚ), (-6756957677361437/22560000000000000 : ℚ)]
          pairSlope := ![(52668330969423/135250000000000 : ℚ), (12405030217203/11012500000000 : ℚ), (6817486992547/7050000000000 : ℚ)]
          pairLower := ![(311/2368 : ℚ), (71/156 : ℚ), (541/1408 : ℚ)]
          pairUpper := ![(159/320 : ℚ), (59/80 : ℚ), (451/640 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1307285577117/10000000000000 : ℚ),(653642788559/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(547923963313/2000000000000 : ℚ),(1369809908283/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(18815311143/5000000000000 : ℚ),(37630622287/10000000000000 : ℚ)⟩, ⟨(1147804210401/10000000000000 : ℚ),(573902105201/5000000000000 : ℚ)⟩, ⟨(720501979497/10000000000000 : ℚ),(360250989749/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(292219805373/2000000000000 : ℚ),(730549513433/5000000000000 : ℚ)⟩, ⟨(4328581189171/10000000000000 : ℚ),(1082145297293/2500000000000 : ℚ)⟩, ⟨(1909679851691/5000000000000 : ℚ),(3819359703383/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (3/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-17601088250793/200000000000000 : ℚ), (-17/10 : ℚ), (-5366838859281/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (83700531124263/200000000000000 : ℚ), (27/10 : ℚ), (21831032261421/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-602497299257/15800000000000 : ℚ), (-1182739819293/5000000000000 : ℚ), (-214350311309093/1222000000000000 : ℚ)]
            pairSlope := ![(44225979967323/141953125000000 : ℚ), (45177707353/52490234375 : ℚ), (1044918957247/1491699218750 : ℚ)]
            pairLower := ![(713/5184 : ℚ), (43/128 : ℚ), (439/1408 : ℚ)]
            pairUpper := ![(575/1408 : ℚ), (43/64 : ℚ), (597/1024 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(258839533099/5000000000000 : ℚ),(517679066199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(197310252179/2500000000000 : ℚ),(789241008717/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(775004917817/5000000000000 : ℚ),(310001967127/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2021391876057/10000000000000 : ℚ),(1010695938029/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(47178730423/10000000000000 : ℚ),(5897341303/1250000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(21497949631/500000000000 : ℚ),(429958992621/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(111374566253/1250000000000 : ℚ),(35639861201/400000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩, ⟨(29122645527/125000000000 : ℚ),(2329811642161/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-1372160591569/16000000000000 : ℚ), (-7/4 : ℚ), (-2108364187263/16000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (32280737058009/80000000000000 : ℚ), (11/4 : ℚ), (42427862538743/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-494534971498473/13430000000000000 : ℚ), (-1177015502343/5000000000000 : ℚ), (-662599785872403/3818750000000000 : ℚ)]
            pairSlope := ![(721047260953503/2413203125000000 : ℚ), (2852009784029/3359375000000 : ℚ), (20483959396417/29833984375000 : ℚ)]
            pairLower := ![(713/5184 : ℚ), (43/128 : ℚ), (439/1408 : ℚ)]
            pairUpper := ![(575/1408 : ℚ), (43/64 : ℚ), (597/1024 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(49005735413/1000000000000 : ℚ),(490057354131/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(150597441947/2000000000000 : ℚ),(94123401217/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1467306229909/10000000000000 : ℚ),(146730622991/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(964269603153/5000000000000 : ℚ),(1928539206307/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4272356423/1000000000000 : ℚ),(42723564231/10000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(405620718447/10000000000000 : ℚ),(25351294903/625000000000 : ℚ)⟩]
            upperPowers := ![⟨(851979749363/10000000000000 : ℚ),(212994937341/2500000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩, ⟨(1133899422697/5000000000000 : ℚ),(453559769079/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1623196137169/8000000000000 : ℚ), (-17/10 : ℚ), (-45063936304227/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (141624989902827/200000000000000 : ℚ), (27/10 : ℚ), (30257249161113/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5083990335230203/50425000000000000 : ℚ), (-1182739819293/5000000000000 : ℚ), (-2668358457588253/8445000000000000 : ℚ)]
            pairSlope := ![(201412944180261/393945312500000 : ℚ), (45177707353/52490234375 : ℚ), (12875160676301/13195312500000 : ℚ)]
            pairLower := ![(821/3456 : ℚ), (43/128 : ℚ), (1201/2816 : ℚ)]
            pairUpper := ![(177/352 : ℚ), (43/64 : ℚ), (853/1280 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(596763285723/5000000000000 : ℚ),(1193526571447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1325409891299/10000000000000 : ℚ),(13254098913/100000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(13113424991/50000000000 : ℚ),(2622684998201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2801597144547/10000000000000 : ℚ),(700399286137/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(206337157279/10000000000000 : ℚ),(1289607233/62500000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩, ⟨(6260917499/62500000000 : ℚ),(1001746799841/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(312530655941/2000000000000 : ℚ),(781326639853/5000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩, ⟨(1671342552311/5000000000000 : ℚ),(3342685104623/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-16064396906961/80000000000000 : ℚ), (-7/4 : ℚ), (-17874152916113/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (55471908877913/80000000000000 : ℚ), (11/4 : ℚ), (59371168021979/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-38924405388223/393945312500000 : ℚ), (-1177015502343/5000000000000 : ℚ), (-2665570942020697/8445000000000000 : ℚ)]
            pairSlope := ![(391393322159301/787890625000000 : ℚ), (2852009784029/3359375000000 : ℚ), (1591958195509/1649414062500 : ℚ)]
            pairLower := ![(821/3456 : ℚ), (43/128 : ℚ), (1201/2816 : ℚ)]
            pairUpper := ![(177/352 : ℚ), (43/64 : ℚ), (853/1280 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(286864230481/2500000000000 : ℚ),(45898276877/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(319181302073/2500000000000 : ℚ),(1276725208293/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2521450403541/10000000000000 : ℚ),(1260725201771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(337336181943/1250000000000 : ℚ),(539737891109/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(19202859931/1000000000000 : ℚ),(192028599311/10000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩, ⟨(959960761493/10000000000000 : ℚ),(479980380747/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1509851232843/10000000000000 : ℚ),(377462808211/2500000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩, ⟨(3275536318597/10000000000000 : ℚ),(1637768159299/5000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (7/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-36831703502277/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (133241429186631/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-353263939802749/10748750000000000 : ℚ), (-27448432983841/122500000000000 : ℚ), (-1881475211004597/6066250000000000 : ℚ)]
          pairSlope := ![(1795006940354631/5374375000000000 : ℚ), (24647064565113/30625000000000 : ℚ), (2356091175567/2369628906250 : ℚ)]
          pairLower := ![(2/19 : ℚ), (65/184 : ℚ), (2009/5120 : ℚ)]
          pairUpper := ![(589/1296 : ℚ), (57/92 : ℚ), (17/24 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(270821349281/2500000000000 : ℚ),(8666283177/80000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1233716936913/5000000000000 : ℚ),(2467433873827/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(602362519033/10000000000000 : ℚ),(301181259517/5000000000000 : ℚ)⟩, ⟨(799865443811/10000000000000 : ℚ),(199966360953/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(297315670813/2500000000000 : ℚ),(1189262683253/10000000000000 : ℚ)⟩, ⟨(549117104939/2000000000000 : ℚ),(343198190587/1250000000000 : ℚ)⟩, ⟨(3941320344567/10000000000000 : ℚ),(492665043071/1250000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-14554449810219/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (10418928732663/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-2734231726060207/85990000000000000 : ℚ), (-109053947877109/490000000000000 : ℚ), (-15043434447681803/48530000000000000 : ℚ)]
          pairSlope := ![(863998553532483/2687187500000000 : ℚ), (48502876172657/61250000000000 : ℚ), (1166487712347/1184814453125 : ℚ)]
          pairLower := ![(2/19 : ℚ), (65/184 : ℚ), (2009/5120 : ℚ)]
          pairUpper := ![(589/1296 : ℚ), (57/92 : ℚ), (17/24 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1039603557871/10000000000000 : ℚ),(64975222367/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(591984587083/2500000000000 : ℚ),(2367938348333/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(571824445473/10000000000000 : ℚ),(285912222737/5000000000000 : ℚ)⟩, ⟨(95414075447/1250000000000 : ℚ),(763312603577/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(142910230419/1250000000000 : ℚ),(1143281843353/10000000000000 : ℚ)⟩, ⟨(335080643579/1250000000000 : ℚ),(2680645148633/10000000000000 : ℚ)⟩, ⟨(1891575441/4882812500 : ℚ),(3873946503169/10000000000000 : ℚ)⟩] }
      )
      (.split 3 (3/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-17601088250793/200000000000000 : ℚ), (-17/10 : ℚ), (-22023645912693/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (83700531124263/200000000000000 : ℚ), (27/10 : ℚ), (96387888498507/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4113561608646283/153630000000000000 : ℚ), (-2332141711155509/18410000000000000 : ℚ), (-8845841758101/47500000000000 : ℚ)]
            pairSlope := ![(315080683074289/1200234375000000 : ℚ), (68248937852199/115062500000000 : ℚ), (107371116187/148437500000 : ℚ)]
            pairLower := ![(295/2624 : ℚ), (41/160 : ℚ), (413/1280 : ℚ)]
            pairUpper := ![(533/1408 : ℚ), (43/78 : ℚ), (151/256 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(258839533099/5000000000000 : ℚ),(517679066199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(161938572887/2500000000000 : ℚ),(647754291549/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(775004917817/5000000000000 : ℚ),(310001967127/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(44624022453/250000000000 : ℚ),(1784960898121/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1710791633/625000000000 : ℚ),(27372666129/10000000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(58953315479/1250000000000 : ℚ),(471626523833/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(725999457867/10000000000000 : ℚ),(181499864467/2500000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(1202153307599/5000000000000 : ℚ),(2404306615199/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-1372160591569/16000000000000 : ℚ), (-7/4 : ℚ), (-8620399921459/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (32280737058009/80000000000000 : ℚ), (11/4 : ℚ), (37328493855873/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3952100566030711/153630000000000000 : ℚ), (-573873018452597/4602500000000000 : ℚ), (-630614195825437/3420000000000000 : ℚ)]
            pairSlope := ![(9401108803757/37507324218750 : ℚ), (16651726027521/28765625000000 : ℚ), (1895983040141/2671875000000 : ℚ)]
            pairLower := ![(295/2624 : ℚ), (41/160 : ℚ), (413/1280 : ℚ)]
            pairUpper := ![(533/1408 : ℚ), (43/78 : ℚ), (151/256 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(49005735413/1000000000000 : ℚ),(490057354131/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(615742851531/10000000000000 : ℚ),(153935712883/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1467306229909/10000000000000 : ℚ),(146730622991/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1696749720721/10000000000000 : ℚ),(848374860361/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12269588961/5000000000000 : ℚ),(24539177923/10000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(445692396937/10000000000000 : ℚ),(222846198469/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(345790078673/5000000000000 : ℚ),(691580157347/10000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(1170837718539/5000000000000 : ℚ),(2341675437079/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1623196137169/8000000000000 : ℚ), (-17/10 : ℚ), (-7250347433043/40000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (141624989902827/200000000000000 : ℚ), (27/10 : ℚ), (131916541244949/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5487116814960883/75965000000000000 : ℚ), (-2332141711155509/18410000000000000 : ℚ), (-198668157353869/605000000000000 : ℚ)]
            pairSlope := ![(252898585464173/593476562500000 : ℚ), (68248937852199/115062500000000 : ℚ), (1178525595817/1181640625000 : ℚ)]
            pairLower := ![(1049/5248 : ℚ), (41/160 : ℚ), (223/512 : ℚ)]
            pairUpper := ![(163/352 : ℚ), (43/78 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(596763285723/5000000000000 : ℚ),(1193526571447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1066227563681/10000000000000 : ℚ),(533113781841/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(13113424991/50000000000 : ℚ),(2622684998201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2442898911943/10000000000000 : ℚ),(305362363993/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(25890502679/2000000000000 : ℚ),(32363128349/2500000000000 : ℚ)⟩, ⟨(253158468649/10000000000000 : ℚ),(5063169373/200000000000 : ℚ)⟩, ⟨(1060215710963/10000000000000 : ℚ),(265053927741/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1250954001041/10000000000000 : ℚ),(625477000521/5000000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-16064396906961/80000000000000 : ℚ), (-7/4 : ℚ), (-14321059914641/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (55471908877913/80000000000000 : ℚ), (11/4 : ℚ), (10312296539017/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1337099530037531/18991250000000000 : ℚ), (-573873018452597/4602500000000000 : ℚ), (-99294821951429/302500000000000 : ℚ)]
            pairSlope := ![(489007946691517/1186953125000000 : ℚ), (16651726027521/28765625000000 : ℚ), (583232488353/590820312500 : ℚ)]
            pairLower := ![(1049/5248 : ℚ), (41/160 : ℚ), (223/512 : ℚ)]
            pairUpper := ![(163/352 : ℚ), (43/78 : ℚ), (43/64 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(286864230481/2500000000000 : ℚ),(45898276877/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(255733212761/2500000000000 : ℚ),(204586570209/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2521450403541/10000000000000 : ℚ),(1260725201771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2343703758867/10000000000000 : ℚ),(585925939717/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(29859984551/2500000000000 : ℚ),(23887987641/2000000000000 : ℚ)⟩, ⟨(47299401923/2000000000000 : ℚ),(14781063101/625000000000 : ℚ)⟩, ⟨(1017058609959/10000000000000 : ℚ),(25426465249/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1203714764571/10000000000000 : ℚ),(300928691143/2500000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 1 (3/4 : ℚ)

private def cell10Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-4991081829117/200000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (37853295151959/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(11650285897/1350000000000 : ℚ), (-59695367421049/1010000000000000 : ℚ), (-143963489290883/1670000000000000 : ℚ)]
          pairSlope := ![(-2032186042793/33750000000000 : ℚ), (2248425866/4931640625 : ℚ), (3684328271709/6523437500000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (9/64 : ℚ), (1/6 : ℚ)]
          pairUpper := ![(2/19 : ℚ), (137/256 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4587391387/312500000000 : ℚ),(29359304877/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(350493473629/5000000000000 : ℚ),(700986947259/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(39624302301/5000000000000 : ℚ),(79248604603/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(22916393223/10000000000000 : ℚ),(2864549153/1250000000000 : ℚ)⟩, ⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩, ⟨(316933431551/1250000000000 : ℚ),(2535467452409/10000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-1900614774489/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (14262081181337/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(718941452863/90000000000000 : ℚ), (-58288108063923/1010000000000000 : ℚ), (-17682584640047/208750000000000 : ℚ)]
          pairSlope := ![(-634898184613/11250000000000 : ℚ), (873260197929/1972656250000 : ℚ), (7198176542259/13046875000000 : ℚ)]
          pairLower := ![(-1/4 : ℚ), (9/64 : ℚ), (1/6 : ℚ)]
          pairUpper := ![(2/19 : ℚ), (137/256 : ℚ), (77/128 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4242443693/312500000000 : ℚ),(135758198177/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(648276417333/10000000000000 : ℚ),(324138208667/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(72457619447/10000000000000 : ℚ),(9057202431/1250000000000 : ℚ)⟩]
          upperPowers := ![⟨(10238352779/5000000000000 : ℚ),(20476705559/10000000000000 : ℚ)⟩, ⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩, ⟨(12359249001/50000000000 : ℚ),(2471849800201/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-3041065564953/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (76334206782519/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(33729839764209/2746250000000000 : ℚ), (-59695367421049/1010000000000000 : ℚ), (-14202528407247/46000000000000 : ℚ)]
          pairSlope := ![(2233183780683/34328125000000 : ℚ), (2248425866/4931640625 : ℚ), (3637127599443/3593750000000 : ℚ)]
          pairLower := ![(-37/288 : ℚ), (9/64 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(83/304 : ℚ), (137/256 : ℚ), (47/64 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(13975485133/312500000000 : ℚ),(447215524257/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(706798210949/5000000000000 : ℚ),(1413596421899/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(7849010927/2000000000000 : ℚ),(9811263659/2500000000000 : ℚ)⟩, ⟨(1001841093/200000000000 : ℚ),(50092054651/10000000000000 : ℚ)⟩, ⟨(353878703269/5000000000000 : ℚ),(707757406539/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(60087228019/2000000000000 : ℚ),(4694314689/156250000000 : ℚ)⟩, ⟨(36976654949/200000000000 : ℚ),(1848832747451/10000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-5910911788849/80000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (29360110767361/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(250847438320997/21970000000000000 : ℚ), (-58288108063923/1010000000000000 : ℚ), (-3550364361691/11500000000000 : ℚ)]
          pairSlope := ![(42089314263291/686562500000000 : ℚ), (873260197929/1972656250000 : ℚ), (72088874379/71875000000 : ℚ)]
          pairLower := ![(-37/288 : ℚ), (9/64 : ℚ), (3/8 : ℚ)]
          pairUpper := ![(83/304 : ℚ), (137/256 : ℚ), (47/64 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(105551996229/2500000000000 : ℚ),(422207984917/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(53382019577/400000000000 : ℚ),(667275244713/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(35418111421/10000000000000 : ℚ),(17709055711/5000000000000 : ℚ)⟩, ⟨(2838258779/625000000000 : ℚ),(9082428093/2000000000000 : ℚ)⟩, ⟨(673885305259/10000000000000 : ℚ),(33694265263/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(140777226071/5000000000000 : ℚ),(281554452143/10000000000000 : ℚ)⟩, ⟨(895966268161/5000000000000 : ℚ),(1791932536323/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (1/4 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-18122795748743/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (85254142566897/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(468074448101/82500000000000 : ℚ), (-5665710659361/35600000000000 : ℚ), (-9065330734519/45625000000000 : ℚ)]
          pairSlope := ![(1687204795733/20625000000000 : ℚ), (2427064180261/3476562500000 : ℚ), (4587276460953/5703125000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (69/256 : ℚ), (7/24 : ℚ)]
          pairUpper := ![(5/19 : ℚ), (79/128 : ℚ), (43/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(533023404373/10000000000000 : ℚ),(266511702187/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(315756083581/2000000000000 : ℚ),(789390208953/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(71816519059/2000000000000 : ℚ),(11221331103/312500000000 : ℚ)⟩]
          upperPowers := ![⟨(272009635907/10000000000000 : ℚ),(68002408977/2500000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(3417266902597/10000000000000 : ℚ),(1708633451299/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-7067983741417/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (32897707832561/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(1306273306609/247500000000000 : ℚ), (-140081950882719/890000000000000 : ℚ), (-144045323561411/730000000000000 : ℚ)]
          pairSlope := ![(4741694788837/61875000000000 : ℚ), (2380695790237/3476562500000 : ℚ), (9037081132269/11406250000000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (69/256 : ℚ), (7/24 : ℚ)]
          pairUpper := ![(5/19 : ℚ), (79/128 : ℚ), (43/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(63106997691/1250000000000 : ℚ),(504855981529/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59814014241/400000000000 : ℚ),(747675178013/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(84407046487/2500000000000 : ℚ),(337628185949/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(254445696123/10000000000000 : ℚ),(63611424031/2500000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(3349988563371/10000000000000 : ℚ),(837497140843/2500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-34218123025971/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (127207518114519/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-57189551326601/6070000000000000 : ℚ), (-5665710659361/35600000000000 : ℚ), (-8940588175169/20000000000000 : ℚ)]
          pairSlope := ![(2231457934113/9484375000000 : ℚ), (2427064180261/3476562500000 : ℚ), (3842082797843/3125000000000 : ℚ)]
          pairLower := ![(47/1152 : ℚ), (69/256 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(61/152 : ℚ), (79/128 : ℚ), (25/32 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(201283076623/2000000000000 : ℚ),(251603845779/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1177847389949/5000000000000 : ℚ),(2355694779899/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1773137941/10000000000000 : ℚ),(886568971/5000000000000 : ℚ)⟩, ⟨(58032948211/2000000000000 : ℚ),(4533824079/156250000000 : ℚ)⟩, ⟨(1292830109179/10000000000000 : ℚ),(64641505459/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(679307230329/2500000000000 : ℚ),(2717228921317/10000000000000 : ℚ)⟩, ⟨(2567456453511/5000000000000 : ℚ),(5134912907023/10000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-13503247080397/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (49667764440921/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-177973767970777/19727500000000000 : ℚ), (-140081950882719/890000000000000 : ℚ), (-8991925079863/20000000000000 : ℚ)]
          pairSlope := ![(3465089312661/15412109375000 : ℚ), (2380695790237/3476562500000 : ℚ), (3827153897559/3125000000000 : ℚ)]
          pairLower := ![(47/1152 : ℚ), (69/256 : ℚ), (15/32 : ℚ)]
          pairUpper := ![(61/152 : ℚ), (79/128 : ℚ), (25/32 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(482258824299/5000000000000 : ℚ),(964517648599/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(451525131281/2000000000000 : ℚ),(1128812828203/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1511035931/10000000000000 : ℚ),(377758983/2500000000000 : ℚ)⟩, ⟨(54350693581/2000000000000 : ℚ),(135876733953/5000000000000 : ℚ)⟩, ⟨(622384153203/5000000000000 : ℚ),(1244768306407/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(1326224629071/5000000000000 : ℚ),(2652449258143/10000000000000 : ℚ)⟩, ⟨(1014384440793/2000000000000 : ℚ),(2535961101983/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell10Data) reserveBounds (by decide +kernel)

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (1/4 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 3 (1/4 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.cell
      { offset := ![(-2263565089567/200000000000000 : ℚ), (-415420961/40000000000000 : ℚ), (-17/10 : ℚ), (-840136068913/200000000000000 : ℚ)]
        slope := ![(-23008473380601/200000000000000 : ℚ), (-281508784641/200000000000000 : ℚ), (27/10 : ℚ), (12327298507611/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(8447449521259/865000000000000 : ℚ), (-348761116909/79600000000000 : ℚ), (81815659598013/7115000000000000 : ℚ)]
        pairSlope := ![(-376200224939/6757812500000 : ℚ), (7662320042377/31093750000000 : ℚ), (30180105213111/111171875000000 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (1/56 : ℚ), (-1/24 : ℚ)]
        pairUpper := ![(167/1408 : ℚ), (89/208 : ℚ), (437/896 : ℚ)]
        anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(15272829/2500000000000 : ℚ),(61091317/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(12354942189/5000000000000 : ℚ),(24709884379/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(5213125641/10000000000000 : ℚ),(2606562821/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7133853303/312500000000 : ℚ),(228283305697/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(236830713517/10000000000000 : ℚ),(118415356759/5000000000000 : ℚ)⟩, ⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩, ⟨(1876850357/10000000000000 : ℚ),(938425179/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(31630590823/10000000000000 : ℚ),(3953823853/1250000000000 : ℚ)⟩, ⟨(5053031643/50000000000 : ℚ),(1010606328601/10000000000000 : ℚ)⟩, ⟨(89939044853/625000000000 : ℚ),(1439024717649/10000000000000 : ℚ)⟩] }
      { offset := ![(-849440780871/80000000000000 : ℚ), (-136956167/16000000000000 : ℚ), (-7/4 : ℚ), (-309541282047/80000000000000 : ℚ)]
        slope := ![(-8542947281671/80000000000000 : ℚ), (-91825845793/80000000000000 : ℚ), (11/4 : ℚ), (35950641859/640000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(15636775945037/1730000000000000 : ℚ), (-1567923788843/373125000000000 : ℚ), (157586354287413/14230000000000000 : ℚ)]
        pairSlope := ![(-705974512903/13515625000000 : ℚ), (2754037903799/11660156250000 : ℚ), (29120247317469/111171875000000 : ℚ)]
        pairLower := ![(-1/4 : ℚ), (1/56 : ℚ), (-1/24 : ℚ)]
        pairUpper := ![(167/1408 : ℚ), (89/208 : ℚ), (437/896 : ℚ)]
        anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(9782583/2000000000000 : ℚ),(12228229/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(22110091573/10000000000000 : ℚ),(11055045787/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(4173902081/10000000000000 : ℚ),(2086951041/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102132505281/5000000000000 : ℚ),(204265010563/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(345266983/15625000000 : ℚ),(220970869121/10000000000000 : ℚ)⟩, ⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(800551157/5000000000000 : ℚ),(320220463/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(28432365601/10000000000000 : ℚ),(14216182801/5000000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(1388279546003/10000000000000 : ℚ),(347069886501/2500000000000 : ℚ)⟩] }
    )
    (.split 0 (3/8 : ℚ)
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-9132615242569/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (55375645590711/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(14448814408399/2370000000000000 : ℚ), (-48623805701323/542000000000000 : ℚ), (-65345364687273/1270000000000000 : ℚ)]
          pairSlope := ![(655975507979/7406250000000 : ℚ), (10759881344537/21171875000000 : ℚ), (117622070499/248046875000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (13/64 : ℚ), (11/96 : ℚ)]
          pairUpper := ![(193/704 : ℚ), (55/104 : ℚ), (583/1024 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(134303165331/5000000000000 : ℚ),(268606330663/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(512737459173/5000000000000 : ℚ),(1025474918347/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(720390421/250000000000 : ℚ),(28815616841/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(303779564131/10000000000000 : ℚ),(75944891033/2500000000000 : ℚ)⟩, ⟨(895280756827/5000000000000 : ℚ),(358112302731/2000000000000 : ℚ)⟩, ⟨(437044048531/2000000000000 : ℚ),(68288132583/312500000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-3516849956561/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (21098777075563/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(13471211288153/2370000000000000 : ℚ), (-238188917343927/2710000000000000 : ℚ), (-31936881572369/635000000000000 : ℚ)]
          pairSlope := ![(1539248090677/18515625000000 : ℚ), (4184926294809/8468750000000 : ℚ), (1574007338403/3410644531250 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (13/64 : ℚ), (11/96 : ℚ)]
          pairUpper := ![(193/704 : ℚ), (55/104 : ℚ), (583/1024 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(62800892081/2500000000000 : ℚ),(10048142733/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(59939707601/625000000000 : ℚ),(959035321617/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(25857348769/10000000000000 : ℚ),(2585734877/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(142373050857/5000000000000 : ℚ),(56949220343/2000000000000 : ℚ)⟩, ⟨(867212875831/5000000000000 : ℚ),(1734425751663/10000000000000 : ℚ)⟩, ⟨(2124533799973/10000000000000 : ℚ),(1062266899987/5000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-29347693599/200000000000000 : ℚ), (-2114002271797/200000000000000 : ℚ), (-17/10 : ℚ), (-7521827285377/200000000000000 : ℚ)]
          slope := ![(1491553366587/200000000000000 : ℚ), (22039191104481/200000000000000 : ℚ), (27/10 : ℚ), (49007074467267/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(11911098967541/2230000000000000 : ℚ), (-1064935153848761/18950000000000000 : ℚ), (-36420958511523/565000000000000 : ℚ)]
          pairSlope := ![(533015951017/6968750000000 : ℚ), (114603088209883/296093750000000 : ℚ), (1115539250857/2207031250000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (37/224 : ℚ), (35/256 : ℚ)]
          pairUpper := ![(179/704 : ℚ), (53/116 : ℚ), (37/64 : ℚ)]
          anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(15544134351/2500000000000 : ℚ),(12435307481/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(110615107137/5000000000000 : ℚ),(8849208571/400000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(408133168601/10000000000000 : ℚ),(204066584301/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(45376920803/500000000000 : ℚ),(907538416061/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩, ⟨(46423279087/10000000000000 : ℚ),(2901454943/625000000000 : ℚ)⟩]
          upperPowers := ![⟨(247888856421/10000000000000 : ℚ),(123944428211/5000000000000 : ℚ)⟩, ⟨(75402942567/625000000000 : ℚ),(1206447081073/10000000000000 : ℚ)⟩, ⟨(2277501780801/10000000000000 : ℚ),(1138750890401/5000000000000 : ℚ)⟩] }
        { offset := ![(-2032336381/16000000000000 : ℚ), (-792311209687/80000000000000 : ℚ), (-7/4 : ℚ), (-2886166933843/80000000000000 : ℚ)]
          slope := ![(510987432219/80000000000000 : ℚ), (8172704638879/80000000000000 : ℚ), (11/4 : ℚ), (18605299679901/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(11059320475947/2230000000000000 : ℚ), (-517491502891829/9475000000000000 : ℚ), (-71338245051089/1130000000000000 : ℚ)]
          pairSlope := ![(311576665257/4355468750000 : ℚ), (55287943581437/148046875000000 : ℚ), (434784475589/882812500000 : ℚ)]
          pairLower := ![(-1/16 : ℚ), (37/224 : ℚ), (35/256 : ℚ)]
          pairUpper := ![(179/704 : ℚ), (53/116 : ℚ), (37/64 : ℚ)]
          anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(56593657833/10000000000000 : ℚ),(28296828917/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(206154780987/10000000000000 : ℚ),(51538695247/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(185743287247/5000000000000 : ℚ),(74297314899/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(169139087999/2000000000000 : ℚ),(211423859999/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(42026886521/10000000000000 : ℚ),(21013443261/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(57871005899/2500000000000 : ℚ),(231484023597/10000000000000 : ℚ)⟩, ⟨(1160110001753/10000000000000 : ℚ),(580055000877/5000000000000 : ℚ)⟩, ⟨(1107974632233/5000000000000 : ℚ),(2215949264467/10000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 2 (-1/16 : ℚ)
    (.split 0 (3/8 : ℚ)
      (.split 3 (3/8 : ℚ)
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-4716948448831/200000000000000 : ℚ), (-17/10 : ℚ), (-6321241415739/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (36530585633619/200000000000000 : ℚ), (27/10 : ℚ), (43924672370529/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(65800293763303/13311250000000000 : ℚ), (-1263869206867/76000000000000 : ℚ), (-47783446152307/442187500000000 : ℚ)]
            pairSlope := ![(9634406461537/207988281250000 : ℚ), (6532483424441/23750000000000 : ℚ), (1967352014439/3454589843750 : ℚ)]
            pairLower := ![(-17/208 : ℚ), (1/16 : ℚ), (7/32 : ℚ)]
            pairUpper := ![(589/2816 : ℚ), (89/208 : ℚ), (2311/4096 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(27746755581/2000000000000 : ℚ),(69366888953/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(185918865167/10000000000000 : ℚ),(11619929073/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(169123081637/2500000000000 : ℚ),(676492326549/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(813419858713/10000000000000 : ℚ),(406709929357/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11572870231/10000000000000 : ℚ),(1446608779/1250000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(146319813749/10000000000000 : ℚ),(117055851/8000000000 : ℚ)⟩, ⟨(5053031643/50000000000 : ℚ),(1010606328601/10000000000000 : ℚ)⟩, ⟨(1066247430563/5000000000000 : ℚ),(2132494861127/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-1794346101461/80000000000000 : ℚ), (-7/4 : ℚ), (-2417697324823/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (13749329582791/80000000000000 : ℚ), (11/4 : ℚ), (16622176376619/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(483029277977981/106490000000000000 : ℚ), (-486293690139/30400000000000 : ℚ), (-1503094330664107/14150000000000000 : ℚ)]
            pairSlope := ![(17889066780013/415976562500000 : ℚ), (12528436003551/47500000000000 : ℚ), (1919276748817/3454589843750 : ℚ)]
            pairLower := ![(-17/208 : ℚ), (1/16 : ℚ), (7/32 : ℚ)]
            pairUpper := ![(589/2816 : ℚ), (89/208 : ℚ), (2311/4096 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(64083789337/5000000000000 : ℚ),(5126703147/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(172692666057/10000000000000 : ℚ),(86346333029/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(62496952649/1000000000000 : ℚ),(624969526491/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(47222091979/625000000000 : ℚ),(151110694333/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(510540697/500000000000 : ℚ),(10210813941/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(135309183031/10000000000000 : ℚ),(16913647879/1250000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(2072335149011/10000000000000 : ℚ),(518083787253/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-2263565089567/200000000000000 : ℚ), (-19913757126537/200000000000000 : ℚ), (-17/10 : ℚ), (-13358563165787/200000000000000 : ℚ)]
            slope := ![(-23008473380601/200000000000000 : ℚ), (18093182945571/40000000000000 : ℚ), (27/10 : ℚ), (70357649193567/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1416671104261/4535000000000000 : ℚ), (-1263869206867/76000000000000 : ℚ), (-2203083566433259/9290000000000000 : ℚ)]
            pairSlope := ![(9210862170367/70859375000000 : ℚ), (6532483424441/23750000000000 : ℚ), (384020464659/453613281250 : ℚ)]
            pairLower := ![(1/416 : ℚ), (1/16 : ℚ), (67/192 : ℚ)]
            pairUpper := ![(211/704 : ℚ), (89/208 : ℚ), (667/1024 : ℚ)]
            anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(292849369507/5000000000000 : ℚ),(117139747803/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(392898916639/10000000000000 : ℚ),(2455618229/62500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(837647358591/5000000000000 : ℚ),(1675294717183/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(130291942951/1000000000000 : ℚ),(1302919429511/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(848101/10000000000000 : ℚ),(424051/5000000000000 : ℚ)⟩, ⟨(2804439343/5000000000000 : ℚ),(5608878687/10000000000000 : ℚ)⟩, ⟨(145689636077/2500000000000 : ℚ),(582758544309/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(77294117903/2000000000000 : ℚ),(96617647379/2500000000000 : ℚ)⟩, ⟨(5053031643/50000000000 : ℚ),(1010606328601/10000000000000 : ℚ)⟩, ⟨(392861871921/1250000000000 : ℚ),(3142894975369/10000000000000 : ℚ)⟩] }
          { offset := ![(-849440780871/80000000000000 : ℚ), (-7780033700107/80000000000000 : ℚ), (-7/4 : ℚ), (-5180563847841/80000000000000 : ℚ)]
            slope := ![(-8542947281671/80000000000000 : ℚ), (6993958467507/16000000000000 : ℚ), (11/4 : ℚ), (5399311708087/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-8003524098967/27210000000000000 : ℚ), (-486293690139/30400000000000 : ℚ), (-438286528416129/1858000000000000 : ℚ)]
            pairSlope := ![(52034001862271/425156250000000 : ℚ), (12528436003551/47500000000000 : ℚ), (946264212417/1134033203125 : ℚ)]
            pairLower := ![(1/416 : ℚ), (1/16 : ℚ), (67/192 : ℚ)]
            pairUpper := ![(211/704 : ℚ), (89/208 : ℚ), (667/1024 : ℚ)]
            anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(555716692863/10000000000000 : ℚ),(4341536663/78125000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(92510068711/2500000000000 : ℚ),(74008054969/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(794768007671/5000000000000 : ℚ),(1589536015343/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(306779074323/2500000000000 : ℚ),(1227116297293/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(313663/5000000000000 : ℚ),(627327/10000000000000 : ℚ)⟩, ⟨(1/2048 : ℚ),(4882812501/10000000000000 : ℚ)⟩, ⟨(55287547881/1000000000000 : ℚ),(552875478811/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(363874766223/10000000000000 : ℚ),(22742172889/625000000000 : ℚ)⟩, ⟨(968608658927/10000000000000 : ℚ),(60538041183/625000000000 : ℚ)⟩, ⟨(1538123355961/5000000000000 : ℚ),(3076246711923/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-2263565089567/200000000000000 : ℚ), (-10656842621691/200000000000000 : ℚ), (-17/10 : ℚ), (-1184927507923/40000000000000 : ℚ)]
          slope := ![(-23008473380601/200000000000000 : ℚ), (61027420216167/200000000000000 : ℚ), (27/10 : ℚ), (42168716358363/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(1438463230769/158750000000000 : ℚ), (-15713455962803/5240000000000000 : ℚ), (-94706584568417/627500000000000 : ℚ)]
          pairSlope := ![(591434649509/9921875000000 : ℚ), (110692941473737/655000000000000 : ℚ), (7066293010721/9804687500000 : ℚ)]
          pairLower := ![(-7/64 : ℚ), (1/56 : ℚ), (61/256 : ℚ)]
          pairUpper := ![(177/704 : ℚ), (79/232 : ℚ), (295/448 : ℚ)]
          anchorPowers := ![⟨(66575443809/10000000000000 : ℚ),(6657544381/1000000000000 : ℚ)⟩, ⟨(62687309539/2000000000000 : ℚ),(19589784231/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(174254045281/10000000000000 : ℚ),(87127022641/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(426082840381/10000000000000 : ℚ),(213041420191/5000000000000 : ℚ)⟩, ⟨(113013741141/1000000000000 : ℚ),(1130137411411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(24403192337/312500000000 : ℚ),(156180430957/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(25414336637/10000000000000 : ℚ),(12707168319/5000000000000 : ℚ)⟩, ⟨(47624709/2500000000000 : ℚ),(190498837/10000000000000 : ℚ)⟩, ⟨(104018994781/5000000000000 : ℚ),(208037989563/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(240481481913/10000000000000 : ℚ),(120240740957/5000000000000 : ℚ)⟩, ⟨(109095184963/2000000000000 : ℚ),(34092245301/625000000000 : ℚ)⟩, ⟨(3236449279871/10000000000000 : ℚ),(25284759999/78125000000 : ℚ)⟩] }
        { offset := ![(-849440780871/80000000000000 : ℚ), (-4115556706741/80000000000000 : ℚ), (-7/4 : ℚ), (-452658013001/16000000000000 : ℚ)]
          slope := ![(-8542947281671/80000000000000 : ℚ), (23318727738713/80000000000000 : ℚ), (11/4 : ℚ), (3187708570431/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(21309087416131/2540000000000000 : ℚ), (-2980626273271/1048000000000000 : ℚ), (-562448285269397/3765000000000000 : ℚ)]
          pairSlope := ![(2218573073981/39687500000000 : ℚ), (4195731310029/26200000000000 : ℚ), (20831281717309/29414062500000 : ℚ)]
          pairLower := ![(-7/64 : ℚ), (1/56 : ℚ), (61/256 : ℚ)]
          pairUpper := ![(177/704 : ℚ), (79/232 : ℚ), (295/448 : ℚ)]
          anchorPowers := ![⟨(60674341489/10000000000000 : ℚ),(6067434149/1000000000000 : ℚ)⟩, ⟨(146984168097/5000000000000 : ℚ),(58793667239/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(16166357607/1000000000000 : ℚ),(161663576071/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(38831578553/1000000000000 : ℚ),(388315785531/10000000000000 : ℚ)⟩, ⟨(1059942169941/10000000000000 : ℚ),(529971084971/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90559902569/1250000000000 : ℚ),(724479220553/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(4550453463/2000000000000 : ℚ),(5688066829/2500000000000 : ℚ)⟩, ⟨(155769679/10000000000000 : ℚ),(1947121/125000000000 : ℚ)⟩, ⟨(96820460967/5000000000000 : ℚ),(38728184387/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(112220364293/5000000000000 : ℚ),(224440728587/10000000000000 : ℚ)⟩, ⟨(258435724127/5000000000000 : ℚ),(103374289651/2000000000000 : ℚ)⟩, ⟨(3169538310121/10000000000000 : ℚ),(1584769155061/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (3/8 : ℚ)
      (.split 1 (7/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-28816626314343/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (114165318655017/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2368158693867249/113450000000000000 : ℚ), (-364901279099821/2762000000000000 : ℚ), (-171232407825251/530000000000000 : ℚ)]
            pairSlope := ![(483969567615131/1772656250000000 : ℚ), (253929699982439/431562500000000 : ℚ), (1051427275853/1035156250000 : ℚ)]
            pairLower := ![(67/832 : ℚ), (59/212 : ℚ), (103/256 : ℚ)]
            pairUpper := ![(271/656 : ℚ), (55/104 : ℚ), (365/512 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(847547832773/10000000000000 : ℚ),(423773916387/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(422834513537/2000000000000 : ℚ),(1057086283843/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(11119083363/10000000000000 : ℚ),(2779770841/2500000000000 : ℚ)⟩, ⟨(6327375413/200000000000 : ℚ),(316368770651/10000000000000 : ℚ)⟩, ⟨(427939726419/5000000000000 : ℚ),(855879452839/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(91912952917/1000000000000 : ℚ),(919129529171/10000000000000 : ℚ)⟩, ⟨(895280756827/5000000000000 : ℚ),(358112302731/2000000000000 : ℚ)⟩, ⟨(4010161280397/10000000000000 : ℚ),(2005080640199/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-11335572073347/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (44433886710279/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1138764766783981/56725000000000000 : ℚ), (-1795525712821687/13810000000000000 : ℚ), (-17124613183197/53000000000000 : ℚ)]
            pairSlope := ![(463488127626823/1772656250000000 : ℚ), (495272543511707/863125000000000 : ℚ), (208338901423/207031250000 : ℚ)]
            pairLower := ![(67/832 : ℚ), (59/212 : ℚ), (103/256 : ℚ)]
            pairUpper := ![(271/656 : ℚ), (55/104 : ℚ), (365/512 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(809683719523/10000000000000 : ℚ),(202420929881/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1009861061597/5000000000000 : ℚ),(403944424639/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(980317059/1000000000000 : ℚ),(9803170591/10000000000000 : ℚ)⟩, ⟨(37096200267/1250000000000 : ℚ),(296769602137/10000000000000 : ℚ)⟩, ⟨(817791257239/10000000000000 : ℚ),(20444781431/250000000000 : ℚ)⟩]
            upperPowers := ![⟨(879386899721/10000000000000 : ℚ),(439693449861/5000000000000 : ℚ)⟩, ⟨(867212875831/5000000000000 : ℚ),(1734425751663/10000000000000 : ℚ)⟩, ⟨(492859347323/1250000000000 : ℚ),(788574955717/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1103973659167/8000000000000 : ℚ), (-17/10 : ℚ), (-22801013222599/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (111104629181001/200000000000000 : ℚ), (27/10 : ℚ), (19703246415507/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-4693975740400663/195970000000000000 : ℚ), (-290524163359307/3890000000000000 : ℚ), (-32408340561823/135000000000000 : ℚ)]
            pairSlope := ![(883341783529843/3062031250000000 : ℚ), (1319673376383/3039062500000 : ℚ), (57424279933/65917968750 : ℚ)]
            pairLower := ![(467/5312 : ℚ), (13/64 : ℚ), (43/128 : ℚ)]
            pairUpper := ![(149/352 : ℚ), (43/92 : ℚ), (695/1024 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(811745337621/10000000000000 : ℚ),(405872668811/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(670618035957/10000000000000 : ℚ),(335309017979/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(2057493132981/10000000000000 : ℚ),(1028746566491/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(912187334051/5000000000000 : ℚ),(1824374668103/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(14091551051/10000000000000 : ℚ),(3522887763/2500000000000 : ℚ)⟩, ⟨(33798788239/2500000000000 : ℚ),(135195152957/10000000000000 : ℚ)⟩, ⟨(105178726401/2000000000000 : ℚ),(262946816003/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(490803597831/5000000000000 : ℚ),(981607195663/10000000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(3511956188521/10000000000000 : ℚ),(1755978094261/5000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-10848055763283/80000000000000 : ℚ), (-7/4 : ℚ), (-8930408495523/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (43208097637001/80000000000000 : ℚ), (11/4 : ℚ), (38177261608123/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-141303656754051/6124062500000000 : ℚ), (-141668754271279/1945000000000000 : ℚ), (-64525556655259/270000000000000 : ℚ)]
            pairSlope := ![(52944245032327/191376953125000 : ℚ), (1276537572133/3039062500000 : ℚ), (22665983633/26367187500 : ℚ)]
            pairLower := ![(467/5312 : ℚ), (13/64 : ℚ), (43/128 : ℚ)]
            pairUpper := ![(149/352 : ℚ), (43/92 : ℚ), (695/1024 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(774861125947/10000000000000 : ℚ),(193715281487/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(637886321107/10000000000000 : ℚ),(159471580277/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(392800887609/2000000000000 : ℚ),(982002219023/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(216916259137/1250000000000 : ℚ),(1735330073097/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(12478481487/10000000000000 : ℚ),(779905093/625000000000 : ℚ)⟩, ⟨(124838715197/10000000000000 : ℚ),(62419357599/5000000000000 : ℚ)⟩, ⟨(248989389671/5000000000000 : ℚ),(497978779343/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(940307529151/10000000000000 : ℚ),(14692305143/156250000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(215284790727/625000000000 : ℚ),(3444556651633/10000000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (3/8 : ℚ)
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-17601088250793/200000000000000 : ℚ), (-17/10 : ℚ), (-16052342589643/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (83700531124263/200000000000000 : ℚ), (27/10 : ℚ), (78984584102439/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-347237298408083/36870000000000000 : ℚ), (-1064935153848761/18950000000000000 : ℚ), (-28923736078139/121200000000000 : ℚ)]
            pairSlope := ![(4977910955963/28804687500000 : ℚ), (114603088209883/296093750000000 : ℚ), (1252914244939/1479492187500 : ℚ)]
            pairLower := ![(73/1280 : ℚ), (37/224 : ℚ), (361/1024 : ℚ)]
            pairUpper := ![(449/1408 : ℚ), (53/116 : ℚ), (83/128 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(258839533099/5000000000000 : ℚ),(517679066199/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(472127723223/10000000000000 : ℚ),(59015965403/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(775004917817/5000000000000 : ℚ),(310001967127/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(731338741689/5000000000000 : ℚ),(1462677483379/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4380309567/10000000000000 : ℚ),(68442337/156250000000 : ℚ)⟩, ⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩, ⟨(29952257903/500000000000 : ℚ),(599045158061/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1142294173/25000000000 : ℚ),(456917669201/10000000000000 : ℚ)⟩, ⟨(75402942567/625000000000 : ℚ),(1206447081073/10000000000000 : ℚ)⟩, ⟨(1552436823969/5000000000000 : ℚ),(3104873647939/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-1372160591569/16000000000000 : ℚ), (-7/4 : ℚ), (-6246447366163/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (32280737058009/80000000000000 : ℚ), (11/4 : ℚ), (30410026810757/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-329482464069991/36870000000000000 : ℚ), (-517491502891829/9475000000000000 : ℚ), (-119880236462267/505000000000000 : ℚ)]
            pairSlope := ![(588146932109/3600585937500 : ℚ), (55287943581437/148046875000000 : ℚ), (164648643289/197265625000 : ℚ)]
            pairLower := ![(73/1280 : ℚ), (37/224 : ℚ), (361/1024 : ℚ)]
            pairUpper := ![(449/1408 : ℚ), (53/116 : ℚ), (83/128 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(49005735413/1000000000000 : ℚ),(490057354131/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(446174811867/10000000000000 : ℚ),(111543702967/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(1467306229909/10000000000000 : ℚ),(146730622991/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1382273945943/10000000000000 : ℚ),(172784243243/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1897931147/5000000000000 : ℚ),(759172459/2000000000000 : ℚ)⟩, ⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(56861711101/1000000000000 : ℚ),(568617111011/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(215769542823/5000000000000 : ℚ),(431539085647/10000000000000 : ℚ)⟩, ⟨(1160110001753/10000000000000 : ℚ),(580055000877/5000000000000 : ℚ)⟩, ⟨(607669352069/2000000000000 : ℚ),(1519173380173/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29347693599/200000000000000 : ℚ), (-1623196137169/8000000000000 : ℚ), (-17/10 : ℚ), (-24143357758903/200000000000000 : ℚ)]
            slope := ![(1491553366587/200000000000000 : ℚ), (141624989902827/200000000000000 : ℚ), (27/10 : ℚ), (102129219187497/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-107286128095851/3755500000000000 : ℚ), (-1064935153848761/18950000000000000 : ℚ), (-89246482253457/230000000000000 : ℚ)]
            pairSlope := ![(7938568129701/29339843750000 : ℚ), (114603088209883/296093750000000 : ℚ), (286783358043/258300781250 : ℚ)]
            pairLower := ![(299/2560 : ℚ), (37/224 : ℚ), (943/2048 : ℚ)]
            pairUpper := ![(135/352 : ℚ), (53/116 : ℚ), (23/32 : ℚ)]
            anchorPowers := ![⟨(863167457/10000000000000 : ℚ),(431583729/5000000000000 : ℚ)⟩, ⟨(596763285723/5000000000000 : ℚ),(1193526571447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(710098757613/10000000000000 : ℚ),(355049378807/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(345266983/125000000000 : ℚ),(27621358641/10000000000000 : ℚ)⟩, ⟨(13113424991/50000000000 : ℚ),(2622684998201/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(378256367361/2000000000000 : ℚ),(945640918403/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(7585851047/2500000000000 : ℚ),(30343404189/10000000000000 : ℚ)⟩, ⟨(1547052319/200000000000 : ℚ),(77352615951/10000000000000 : ℚ)⟩, ⟨(24638864821/200000000000 : ℚ),(1231943241051/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(752031415979/10000000000000 : ℚ),(37601570799/500000000000 : ℚ)⟩, ⟨(75402942567/625000000000 : ℚ),(1206447081073/10000000000000 : ℚ)⟩, ⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩] }
          { offset := ![(-2032336381/16000000000000 : ℚ), (-16064396906961/80000000000000 : ℚ), (-7/4 : ℚ), (-9466183382709/80000000000000 : ℚ)]
            slope := ![(510987432219/80000000000000 : ℚ), (55471908877913/80000000000000 : ℚ), (11/4 : ℚ), (39619323678451/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-412671542623199/15022000000000000 : ℚ), (-517491502891829/9475000000000000 : ℚ), (-2796644340747/7187500000000 : ℚ)]
            pairSlope := ![(474093886332/1833740234375 : ℚ), (55287943581437/148046875000000 : ℚ), (56951020387/51660156250 : ℚ)]
            pairLower := ![(299/2560 : ℚ), (37/224 : ℚ), (943/2048 : ℚ)]
            pairUpper := ![(135/352 : ℚ), (53/116 : ℚ), (23/32 : ℚ)]
            anchorPowers := ![⟨(36291721/500000000000 : ℚ),(725834421/10000000000000 : ℚ)⟩, ⟨(286864230481/2500000000000 : ℚ),(45898276877/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(338077977953/5000000000000 : ℚ),(676155955907/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2903337683/1250000000000 : ℚ),(4645340293/2000000000000 : ℚ)⟩, ⟨(2521450403541/10000000000000 : ℚ),(1260725201771/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(90043917451/500000000000 : ℚ),(1800878349021/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(13627176081/5000000000000 : ℚ),(27254352163/10000000000000 : ℚ)⟩, ⟨(70692394237/10000000000000 : ℚ),(35346197119/5000000000000 : ℚ)⟩, ⟨(1185085777801/10000000000000 : ℚ),(592542888901/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(358422729777/5000000000000 : ℚ),(143369091911/2000000000000 : ℚ)⟩, ⟨(1160110001753/10000000000000 : ℚ),(580055000877/5000000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1/4,0] : Fin 4 → ℝ) i) ((![1/2,1,1/8,1/2] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,1/2,-1/4,0] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/2,1,1/8,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,1/2,-1/4,0] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/2,1,1/8,1/2] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart023
end

section
namespace HlawkaHalfFarEta12CoverPart029
open HlawkaDualHalfFar HlawkaDualHalfFarRational

set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def floor : ℚ := (3/25 : ℚ)
private def reserve : ℚ := (13/500 : ℚ)
private def boxLower : Fin 4 → ℚ := (Function.update (Function.update (Function.update (Function.update (Function.update ![(0 : ℚ), (0 : ℚ), (-1 : ℚ), (0 : ℚ)] 2 (-1/4 : ℚ)) 1 (1/2 : ℚ)) 3 (1/2 : ℚ)) 1 (3/4 : ℚ)) 2 (1/8 : ℚ))
private def boxUpper : Fin 4 → ℚ := (Function.update (Function.update ![(1 : ℚ), (1 : ℚ), (1/2 : ℚ), (1 : ℚ)] 0 (1/2 : ℚ)) 0 (1/4 : ℚ))

private theorem reserveBounds : (reserve:ℝ) ∈ Set.Icc 0 1 := by norm_num [Set.mem_Icc,reserve]

private def cellLeftUpper : Fin 4 → ℚ := Function.update boxUpper 0 (1/8 : ℚ)
private def cellRightLower : Fin 4 → ℚ := Function.update boxLower 0 (1/8 : ℚ)

private def cell0LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 3 (3/4 : ℚ)
private def cell0RightLower : Fin 4 → ℚ := Function.update boxLower 3 (3/4 : ℚ)

private def cell00LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 1 (7/8 : ℚ)
private def cell00RightLower : Fin 4 → ℚ := Function.update boxLower 1 (7/8 : ℚ)

private def cell000Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-114090259710757/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (271521535672323/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-15082313942147357/44230000000000000 : ℚ), (-8516097245538557/15130000000000000 : ℚ), (-69783389893410379/92390000000000000 : ℚ)]
          pairSlope := ![(17611195636539/17277343750000 : ℚ), (65454441468897/47281250000000 : ℚ), (1181553234697/721796875000 : ℚ)]
          pairLower := ![(263/592 : ℚ), (43/78 : ℚ), (233/352 : ℚ)]
          pairUpper := ![(347/512 : ℚ), (127/160 : ℚ), (4229/5120 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(838898968461/2500000000000 : ℚ),(671119174769/2000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1257044146631/2500000000000 : ℚ),(201127063461/400000000000 : ℚ)⟩]
          lowerPowers := ![⟨(55921899813/500000000000 : ℚ),(1118437996261/10000000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(1641216217369/5000000000000 : ℚ),(3282432434739/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(699665859699/2000000000000 : ℚ),(54661395289/156250000000 : ℚ)⟩, ⟨(669971157267/1250000000000 : ℚ),(5359769258137/10000000000000 : ℚ)⟩, ⟨(5967780695413/10000000000000 : ℚ),(2983890347707/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-368303317581/640000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (108405460535427/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-7543039795528123/22115000000000000 : ℚ), (-2148860642364641/3782500000000000 : ℚ), (-70784530862093851/92390000000000000 : ℚ)]
          pairSlope := ![(5450494609477/5399169921875 : ℚ), (26160086347317/18912500000000 : ℚ), (29651524080959/18044921875000 : ℚ)]
          pairLower := ![(263/592 : ℚ), (43/78 : ℚ), (233/352 : ℚ)]
          pairUpper := ![(347/512 : ℚ), (127/160 : ℚ), (4229/5120 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2055264049/6250000000 : ℚ),(3288422478401/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1231880233357/2500000000000 : ℚ),(4927520933429/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1073973622309/10000000000000 : ℚ),(107397362231/1000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(321541074157/1000000000000 : ℚ),(3215410741571/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(686188852849/2000000000000 : ℚ),(1715472132123/5000000000000 : ℚ)⟩, ⟨(2649111784893/5000000000000 : ℚ),(5298223569787/10000000000000 : ℚ)⟩, ⟨(5911003839839/10000000000000 : ℚ),(36943773999/62500000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-159687024257489/200000000000000 : ℚ), (-17/10 : ℚ), (-28717256534037/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (67107871206423/40000000000000 : ℚ), (27/10 : ℚ), (313820894517993/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-52342323485688233/107370000000000000 : ℚ), (-8516097245538557/15130000000000000 : ℚ), (-18823219158294121/19365000000000000 : ℚ)]
          pairSlope := ![(105994815238031/83882812500000 : ℚ), (65454441468897/47281250000000 : ℚ), (28903338606197/15128906250000 : ℚ)]
          pairLower := ![(1241/2368 : ℚ), (43/78 : ℚ), (1051/1408 : ℚ)]
          pairUpper := ![(961/1280 : ℚ), (127/160 : ℚ), (2263/2560 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2348338592021/5000000000000 : ℚ),(4696677184043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2111562980443/5000000000000 : ℚ),(4223125960887/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1553422944593/2500000000000 : ℚ),(6213691778373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5811498046629/10000000000000 : ℚ),(581149804663/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(174724266237/1000000000000 : ℚ),(1747242662371/10000000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(181618530169/400000000000 : ℚ),(2270231627113/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(4611967398533/10000000000000 : ℚ),(2305983699267/5000000000000 : ℚ)⟩, ⟨(669971157267/1250000000000 : ℚ),(5359769258137/10000000000000 : ℚ)⟩, ⟨(448002468197/625000000000 : ℚ),(7168039491153/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-64839670141299/80000000000000 : ℚ), (-7/4 : ℚ), (-11637491140679/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (134801410939723/80000000000000 : ℚ), (11/4 : ℚ), (125828226064717/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-52688464644600829/107370000000000000 : ℚ), (-2148860642364641/3782500000000000 : ℚ), (-12786951804585837/12910000000000000 : ℚ)]
          pairSlope := ![(26405441176321/20970703125000 : ℚ), (26160086347317/18912500000000 : ℚ), (1942908390929/1008593750000 : ℚ)]
          pairLower := ![(1241/2368 : ℚ), (43/78 : ℚ), (1051/1408 : ℚ)]
          pairUpper := ![(961/1280 : ℚ), (127/160 : ℚ), (2263/2560 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(4631405010091/10000000000000 : ℚ),(1157851252523/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(831249367191/2000000000000 : ℚ),(1039061708989/2500000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(191479276903/312500000000 : ℚ),(6127336860897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5719464821123/10000000000000 : ℚ),(1429866205281/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(845848792801/5000000000000 : ℚ),(1691697585603/10000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(1118639568273/2500000000000 : ℚ),(4474558273093/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2273169937467/5000000000000 : ℚ),(909267974987/2000000000000 : ℚ)⟩, ⟨(2649111784893/5000000000000 : ℚ),(5298223569787/10000000000000 : ℚ)⟩, ⟨(7123978806177/10000000000000 : ℚ),(3561989403089/5000000000000 : ℚ)⟩] }
      )
    )
    (.split 0 (1/16 : ℚ)
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-159109745487623/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (66955021115139/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-197736422560231/345200000000000 : ℚ), (-1884684637282759/2270000000000000 : ℚ), (-579510790425129/620000000000000 : ℚ)]
            pairSlope := ![(186522290432547/134843750000000 : ℚ), (196964770422461/113500000000000 : ℚ), (18061567250979/9687500000000 : ℚ)]
            pairLower := ![(1357/2336 : ℚ), (49/71 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(49/64 : ℚ), (17/20 : ℚ), (391/448 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4679698396693/10000000000000 : ℚ),(2339849198347/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3099769496071/5000000000000 : ℚ),(6199538992143/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(144201222501/625000000000 : ℚ),(2307219560017/10000000000000 : ℚ)⟩, ⟨(1836969217811/5000000000000 : ℚ),(3673938435623/10000000000000 : ℚ)⟩, ⟨(4344885005981/10000000000000 : ℚ),(2172442502991/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(972463885791/2000000000000 : ℚ),(1215579857239/2500000000000 : ℚ)⟩, ⟨(6448090131713/10000000000000 : ℚ),(3224045065857/5000000000000 : ℚ)⟩, ⟨(3462554449489/5000000000000 : ℚ),(6925108898979/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-64600937869927/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (26897071394303/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1247371901503293/2157500000000000 : ℚ), (-1915013916293539/2270000000000000 : ℚ), (-11801683774037/12400000000000 : ℚ)]
            pairSlope := ![(186326724863201/134843750000000 : ℚ), (198052028781739/113500000000000 : ℚ), (1819873591921/968750000000 : ℚ)]
            pairLower := ![(1357/2336 : ℚ), (49/71 : ℚ), (47/64 : ℚ)]
            pairUpper := ![(49/64 : ℚ), (17/20 : ℚ), (391/448 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4614352704993/10000000000000 : ℚ),(2307176352497/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(764121346429/1250000000000 : ℚ),(6112970771433/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2245402880041/10000000000000 : ℚ),(1122701440021/5000000000000 : ℚ)⟩, ⟨(1803220206901/5000000000000 : ℚ),(3606440413803/10000000000000 : ℚ)⟩, ⟨(4278329024209/10000000000000 : ℚ),(427832902421/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2398911884289/5000000000000 : ℚ),(4797823768579/10000000000000 : ℚ)⟩, ⟨(6395905607911/10000000000000 : ℚ),(799488200989/1250000000000 : ℚ)⟩, ⟨(6878148441239/10000000000000 : ℚ),(171953711031/250000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-195351779130773/200000000000000 : ℚ), (-17/10 : ℚ), (-186849457230959/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (380948369967981/200000000000000 : ℚ), (27/10 : ℚ), (370423211944293/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-57882186305742403/79770000000000000 : ℚ), (-1884684637282759/2270000000000000 : ℚ), (-11190127530821/10000000000000 : ℚ)]
            pairSlope := ![(99590615474281/62320312500000 : ℚ), (196964770422461/113500000000000 : ℚ), (4169763833627/2001953125000 : ℚ)]
            pairLower := ![(6055/9344 : ℚ), (49/71 : ℚ), (205/256 : ℚ)]
            pairUpper := ![(131/160 : ℚ), (17/20 : ℚ), (205/224 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5495572271497/10000000000000 : ℚ),(2747786135749/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(7054599443851/10000000000000 : ℚ),(1763649860963/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6859689110079/10000000000000 : ℚ),(21436528469/31250000000 : ℚ)⟩]
            lowerPowers := ![⟨(309934240161/1000000000000 : ℚ),(3099342401611/10000000000000 : ℚ)⟩, ⟨(1836969217811/5000000000000 : ℚ),(3673938435623/10000000000000 : ℚ)⟩, ⟨(2744463901843/5000000000000 : ℚ),(5488927803687/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1456963103651/2500000000000 : ℚ),(1165570482921/2000000000000 : ℚ)⟩, ⟨(6448090131713/10000000000000 : ℚ),(3224045065857/5000000000000 : ℚ)⟩, ⟨(787164999433/1000000000000 : ℚ),(7871649994331/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-15923546110771/16000000000000 : ℚ), (-7/4 : ℚ), (-15217957939777/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (153616669571497/80000000000000 : ℚ), (11/4 : ℚ), (149249381034039/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19556961887534683/26590000000000000 : ℚ), (-1915013916293539/2270000000000000 : ℚ), (-11431553833453/10000000000000 : ℚ)]
            pairSlope := ![(4162577425099/2596679687500 : ℚ), (198052028781739/113500000000000 : ℚ), (2107480747939/1000976562500 : ℚ)]
            pairLower := ![(6055/9344 : ℚ), (49/71 : ℚ), (205/256 : ℚ)]
            pairUpper := ![(131/160 : ℚ), (17/20 : ℚ), (205/224 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(543498497849/1000000000000 : ℚ),(5434984978491/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(6982575889613/10000000000000 : ℚ),(3491287944807/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3392031387137/5000000000000 : ℚ),(271362510971/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1516416942531/5000000000000 : ℚ),(3032833885063/10000000000000 : ℚ)⟩, ⟨(1803220206901/5000000000000 : ℚ),(3606440413803/10000000000000 : ℚ)⟩, ⟨(2714146075029/5000000000000 : ℚ),(5428292150059/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2884935548043/5000000000000 : ℚ),(5769871096087/10000000000000 : ℚ)⟩, ⟨(6395905607911/10000000000000 : ℚ),(799488200989/1250000000000 : ℚ)⟩, ⟨(3918420788137/5000000000000 : ℚ),(313473663051/400000000000 : ℚ)⟩] }
        )
      )
      (.split 3 (5/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-150547366376259/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (323315982493209/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-15899116860931631/29712500000000000 : ℚ), (-1606001106203173/2234000000000000 : ℚ), (-11553002430928131/12310000000000000 : ℚ)]
            pairSlope := ![(2463979966456057/1857031250000000 : ℚ), (2217150847054689/1396250000000000 : ℚ), (17974492929743/9617187500000 : ℚ)]
            pairLower := ![(667/1184 : ℚ), (101/156 : ℚ), (1319/1792 : ℚ)]
            pairUpper := ![(1933/2576 : ℚ), (35/43 : ℚ), (559/640 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4427863716947/10000000000000 : ℚ),(1106965929237/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5987333009133/10000000000000 : ℚ),(2993666504567/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2123685271769/10000000000000 : ℚ),(212368527177/1000000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(4371679686103/10000000000000 : ℚ),(546459960763/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(184218049103/400000000000 : ℚ),(575681403447/1250000000000 : ℚ)⟩, ⟨(2868064368237/5000000000000 : ℚ),(229445149459/400000000000 : ℚ)⟩, ⟨(433716524397/625000000000 : ℚ),(6939464390353/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-61061901275379/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (129749034918437/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-192331497628866973/356550000000000000 : ℚ), (-813791191995917/1117000000000000 : ℚ), (-11764642915554277/12310000000000000 : ℚ)]
            pairSlope := ![(14750614259116393/11142187500000000 : ℚ), (4447292999703723/2792500000000000 : ℚ), (9056136313903/4808593750000 : ℚ)]
            pairLower := ![(667/1184 : ℚ), (101/156 : ℚ), (1319/1792 : ℚ)]
            pairUpper := ![(1933/2576 : ℚ), (35/43 : ℚ), (559/640 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4361564376811/10000000000000 : ℚ),(1090391094203/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5897683405383/10000000000000 : ℚ),(737210425673/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2063615882357/10000000000000 : ℚ),(1031807941179/5000000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(2152601692671/5000000000000 : ℚ),(4305203385343/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2269898780453/5000000000000 : ℚ),(4539797560907/10000000000000 : ℚ)⟩, ⟨(5677391838609/10000000000000 : ℚ),(567739183861/1000000000000 : ℚ)⟩, ⟨(17231677259/25000000000 : ℚ),(6892670903601/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-195351779130773/200000000000000 : ℚ), (-17/10 : ℚ), (-175899699728051/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (380948369967981/200000000000000 : ℚ), (27/10 : ℚ), (356603054644719/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-893840391875103403/1329870000000000000 : ℚ), (-1606001106203173/2234000000000000 : ℚ), (-45680497485344309/40710000000000000 : ℚ)]
            pairSlope := ![(3168116936821361/2077921875000000 : ℚ), (2217150847054689/1396250000000000 : ℚ), (2073597705998/993896484375 : ℚ)]
            pairLower := ![(2965/4736 : ℚ), (101/156 : ℚ), (5749/7168 : ℚ)]
            pairUpper := ![(1031/1288 : ℚ), (35/43 : ℚ), (293/320 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1034704116047/2000000000000 : ℚ),(1293380145059/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(7054599443851/10000000000000 : ℚ),(1763649860963/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3301880135599/5000000000000 : ℚ),(6603760271199/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(564787539241/2000000000000 : ℚ),(1411968848103/5000000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(275609794143/500000000000 : ℚ),(5512195882861/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(548309241907/1000000000000 : ℚ),(5483092419071/10000000000000 : ℚ)⟩, ⟨(2868064368237/5000000000000 : ℚ),(229445149459/400000000000 : ℚ)⟩, ⟨(1970505458143/2500000000000 : ℚ),(7882021832573/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-15923546110771/16000000000000 : ℚ), (-7/4 : ℚ), (-71550712172097/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (153616669571497/80000000000000 : ℚ), (11/4 : ℚ), (143520429076937/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-904765349024431727/1329870000000000000 : ℚ), (-813791191995917/1117000000000000 : ℚ), (-9333670419440801/8142000000000000 : ℚ)]
            pairSlope := ![(15868454898027809/10389609375000000 : ℚ), (4447292999703723/2792500000000000 : ℚ), (4192350158927/1987792968750 : ℚ)]
            pairLower := ![(2965/4736 : ℚ), (101/156 : ℚ), (5749/7168 : ℚ)]
            pairUpper := ![(1031/1288 : ℚ), (35/43 : ℚ), (293/320 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1277691288787/2500000000000 : ℚ),(5110765155149/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(6982575889613/10000000000000 : ℚ),(3491287944807/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6523655867133/10000000000000 : ℚ),(3261827933567/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2758581129093/10000000000000 : ℚ),(1379290564547/5000000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(681466279753/1250000000000 : ℚ),(218069209521/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(542241441733/1000000000000 : ℚ),(5422414417331/10000000000000 : ℚ)⟩, ⟨(5677391838609/10000000000000 : ℚ),(567739183861/1000000000000 : ℚ)⟩, ⟨(1961839725067/2500000000000 : ℚ),(7847358900269/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell000Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell00LeftUpper) :=
  CertificateTree.sound_checked (tree := cell000Data) reserveBounds (by decide +kernel)

private def cell001LeftUpper : Fin 4 → ℚ := Function.update cell0LeftUpper 2 (5/16 : ℚ)
private def cell001RightLower : Fin 4 → ℚ := Function.update cell00RightLower 2 (5/16 : ℚ)

private def cell0010Data : CertificateTree :=
  (.split 3 (5/8 : ℚ)
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-102640464124923/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (254030238863559/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-16885699549082277/47510000000000000 : ℚ), (-36807857699731/92500000000000 : ℚ), (-8047500438331037/12010000000000000 : ℚ)]
        pairSlope := ![(1210610416977/1159912109375 : ℚ), (1645534896391/1445312500000 : ℚ), (357322794917/234570312500 : ℚ)]
        pairLower := ![(589/1296 : ℚ), (29/64 : ℚ), (219/352 : ℚ)]
        pairUpper := ![(175/256 : ℚ), (95/128 : ℚ), (8227/10240 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3018837180143/10000000000000 : ℚ),(188677323759/625000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2352131841329/5000000000000 : ℚ),(4704263682659/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(297315670813/2500000000000 : ℚ),(1189262683253/10000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1388365851081/5000000000000 : ℚ),(2776731702163/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(895147975493/2500000000000 : ℚ),(3580591901973/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩, ⟨(5537862390157/10000000000000 : ℚ),(2768931195079/5000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-41336635705453/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (20244718153693/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-16901755758253321/47510000000000000 : ℚ), (-73871844614873/185000000000000 : ℚ), (-1018203588379511/1501250000000000 : ℚ)]
        pairSlope := ![(23994754237557/23198242187500 : ℚ), (8176740779/7226562500 : ℚ), (894871154573/586425781250 : ℚ)]
        pairLower := ![(589/1296 : ℚ), (29/64 : ℚ), (219/352 : ℚ)]
        pairUpper := ![(175/256 : ℚ), (95/128 : ℚ), (8227/10240 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1476308418051/5000000000000 : ℚ),(2952616836103/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4601072307657/10000000000000 : ℚ),(2300536153829/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(142910230419/1250000000000 : ℚ),(1143281843353/10000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(2711621016391/10000000000000 : ℚ),(338952627049/1250000000000 : ℚ)⟩]
        upperPowers := ![⟨(54892720527/156250000000 : ℚ),(3513134113729/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩, ⟨(5477586403253/10000000000000 : ℚ),(2738793201627/5000000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-159687024257489/200000000000000 : ℚ), (-17/10 : ℚ), (-134025677036693/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (67107871206423/40000000000000 : ℚ), (27/10 : ℚ), (300497058820269/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-2918544035183723/5727500000000000 : ℚ), (-36807857699731/92500000000000 : ℚ), (-3355103856716149/3730000000000000 : ℚ)]
        pairSlope := ![(29007086249277/22373046875000 : ℚ), (1645534896391/1445312500000 : ℚ), (1327879786431/728515625000 : ℚ)]
        pairLower := ![(2783/5184 : ℚ), (29/64 : ℚ), (1009/1408 : ℚ)]
        pairUpper := ![(97/128 : ℚ), (95/128 : ℚ), (4449/5120 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2348338592021/5000000000000 : ℚ),(4696677184043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(985482919387/2500000000000 : ℚ),(3941931677549/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1553422944593/2500000000000 : ℚ),(6213691778373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5564760348523/10000000000000 : ℚ),(1391190087131/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1864619305323/10000000000000 : ℚ),(466154826331/2500000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(2033522514803/5000000000000 : ℚ),(4067045029607/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(4729516712659/10000000000000 : ℚ),(236475835633/500000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩, ⟨(6843520946689/10000000000000 : ℚ),(684352094669/1000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-64839670141299/80000000000000 : ℚ), (-7/4 : ℚ), (-54243819199091/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (134801410939723/80000000000000 : ℚ), (11/4 : ℚ), (24066463335057/16000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1470040884252513/2863750000000000 : ℚ), (-73871844614873/185000000000000 : ℚ), (-39261392657007643/42895000000000000 : ℚ)]
        pairSlope := ![(115703322127893/89492187500000 : ℚ), (8176740779/7226562500 : ℚ), (30753523875811/16755859375000 : ℚ)]
        pairLower := ![(2783/5184 : ℚ), (29/64 : ℚ), (1009/1408 : ℚ)]
        pairUpper := ![(97/128 : ℚ), (95/128 : ℚ), (4449/5120 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(4631405010091/10000000000000 : ℚ),(1157851252523/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3874558514219/10000000000000 : ℚ),(193727925711/500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(191479276903/312500000000 : ℚ),(6127336860897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5469650757967/10000000000000 : ℚ),(341853172373/625000000000 : ℚ)⟩]
        lowerPowers := ![⟨(1807517817611/10000000000000 : ℚ),(451879454403/2500000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(799969450081/2000000000000 : ℚ),(1999923625203/5000000000000 : ℚ)⟩]
        upperPowers := ![⟨(4664389968917/10000000000000 : ℚ),(2332194984459/5000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩, ⟨(3397811074103/5000000000000 : ℚ),(6795622148207/10000000000000 : ℚ)⟩] }
    )
  )
private theorem cell0010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell001LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0010Data) reserveBounds (by decide +kernel)

private def cell0011Data : CertificateTree :=
  (.split 0 (1/16 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.split 1 (15/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-150662125296023/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (323471136977037/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5415971674798907/9270000000000000 : ℚ), (-586262218822299/807500000000000 : ℚ), (-362672513309027/410000000000000 : ℚ)]
            pairSlope := ![(810608996407/579375000000 : ℚ), (16111150055131/10093750000000 : ℚ), (5769166989019/3203125000000 : ℚ)]
            pairLower := ![(3029/5152 : ℚ), (83/127 : ℚ), (23/32 : ℚ)]
            pairUpper := ![(43/56 : ℚ), (13/16 : ℚ), (767/896 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4431238979293/10000000000000 : ℚ),(2215619489647/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1198041248063/2000000000000 : ℚ),(1497551560079/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1191634958879/5000000000000 : ℚ),(2383269917759/10000000000000 : ℚ)⟩, ⟨(3171325377307/10000000000000 : ℚ),(792831344327/2500000000000 : ℚ)⟩, ⟨(102494420537/250000000000 : ℚ),(4099776821481/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2450344580629/5000000000000 : ℚ),(4900689161259/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(6572276959631/10000000000000 : ℚ),(410767309977/625000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-61109309708941/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (129813131295881/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1093660054645913/1854000000000000 : ℚ), (-31275371563367/42500000000000 : ℚ), (-1106743230781/1230000000000 : ℚ)]
            pairSlope := ![(202504147670363/144843750000000 : ℚ), (17011071300497/10625000000000 : ℚ), (8710638895819/4804687500000 : ℚ)]
            pairLower := ![(3029/5152 : ℚ), (83/127 : ℚ), (23/32 : ℚ)]
            pairUpper := ![(43/56 : ℚ), (13/16 : ℚ), (767/896 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2182475346747/5000000000000 : ℚ),(872990138699/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1180119375417/2000000000000 : ℚ),(2950298438543/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1160404505943/5000000000000 : ℚ),(2320809011887/10000000000000 : ℚ)⟩, ⟨(3104591909619/10000000000000 : ℚ),(155229595481/500000000000 : ℚ)⟩, ⟨(4032636797151/10000000000000 : ℚ),(126019899911/312500000000 : ℚ)⟩]
            upperPowers := ![⟨(1209097121513/2500000000000 : ℚ),(4836388486053/10000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1304278153477/2000000000000 : ℚ),(3260695383693/5000000000000 : ℚ)⟩] }
        )
        (.split 2 (13/32 : ℚ)
          (.cell
            { offset := ![(-21451523651371/200000000000000 : ℚ), (-139904360713447/200000000000000 : ℚ), (-17/10 : ℚ), (-134008529000047/200000000000000 : ℚ)]
              slope := ![(94803664627917/200000000000000 : ℚ), (308729808045621/200000000000000 : ℚ), (27/10 : ℚ), (300472850644299/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-87773921916827653/161058125000000000 : ℚ), (-181353441570471/310000000000000 : ℚ), (-48011128556139/59375000000000 : ℚ)]
              pairSlope := ![(6699645330529503/5033066406250000 : ℚ), (6741028866719/4843750000000 : ℚ), (985430922592/579833984375 : ℚ)]
              pairLower := ![(6373/10784 : ℚ), (17/28 : ℚ), (45/64 : ℚ)]
              pairUpper := ![(4093/5632 : ℚ), (167/224 : ℚ), (3355/4096 : ℚ)]
              anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(4114834138629/10000000000000 : ℚ),(411483413863/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3941427323529/10000000000000 : ℚ),(394142732353/1000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(5717218667511/10000000000000 : ℚ),(714652333439/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(695539006121/1250000000000 : ℚ),(5564312048969/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2416700912607/10000000000000 : ℚ),(75521903519/312500000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(3863561746607/10000000000000 : ℚ),(241472609163/625000000000 : ℚ)⟩]
              upperPowers := ![⟨(1055999164659/2500000000000 : ℚ),(4223996658637/10000000000000 : ℚ)⟩, ⟨(565685224937/1250000000000 : ℚ),(4525481799497/10000000000000 : ℚ)⟩, ⟨(5834423591791/10000000000000 : ℚ),(364651474487/625000000000 : ℚ)⟩] }
            { offset := ![(-8392370649961/80000000000000 : ℚ), (-56668112384923/80000000000000 : ℚ), (-7/4 : ℚ), (-10847350081853/16000000000000 : ℚ)]
              slope := ![(7339414829263/16000000000000 : ℚ), (123727392499227/80000000000000 : ℚ), (11/4 : ℚ), (120322337544079/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-1415896190380127977/2576930000000000000 : ℚ), (-183079725624829/310000000000000 : ℚ), (-8211248797977/10000000000000 : ℚ)]
              pairSlope := ![(3342135960122993/2516533203125000 : ℚ), (13468707828639/9687500000000 : ℚ), (4169223917/2441406250 : ℚ)]
              pairLower := ![(6373/10784 : ℚ), (17/28 : ℚ), (45/64 : ℚ)]
              pairUpper := ![(4093/5632 : ℚ), (167/224 : ℚ), (3355/4096 : ℚ)]
              anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(4047722313207/10000000000000 : ℚ),(505965289151/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(193702680033/500000000000 : ℚ),(3874053600661/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(702996548291/1250000000000 : ℚ),(5623972386329/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2734598580547/5000000000000 : ℚ),(1093839432219/2000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(1176985499569/5000000000000 : ℚ),(2353970999139/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(1898058041491/5000000000000 : ℚ),(3796116082983/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(519639951917/1250000000000 : ℚ),(4157119615337/10000000000000 : ℚ)⟩, ⟨(4459521327229/10000000000000 : ℚ),(445952132723/1000000000000 : ℚ)⟩, ⟨(5776497443557/10000000000000 : ℚ),(2888248721779/5000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-40111377951451/200000000000000 : ℚ), (-162487579717819/200000000000000 : ℚ), (-17/10 : ℚ), (-156942882867739/200000000000000 : ℚ)]
              slope := ![(140593227383439/200000000000000 : ℚ), (67846509160119/40000000000000 : ℚ), (27/10 : ℚ), (331897219072101/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-194204137331962477/292150000000000000 : ℚ), (-49226452755903/70000000000000 : ℚ), (-1337469585406403/1465000000000000 : ℚ)]
              pairSlope := ![(1716982567661559/1141210937500000 : ℚ), (974183078609/625000000000 : ℚ), (2621081241317/1430664062500 : ℚ)]
              pairLower := ![(13949/21568 : ℚ), (37/56 : ℚ), (1047/1408 : ℚ)]
              pairUpper := ![(271/352 : ℚ), (11/14 : ℚ), (217/256 : ℚ)]
              anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(4779046462287/10000000000000 : ℚ),(298690403893/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4615967143167/10000000000000 : ℚ),(18031121653/39062500000 : ℚ)⟩]
              anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(1570521045373/2500000000000 : ℚ),(6282084181493/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6146244797631/10000000000000 : ℚ),(96035074963/156250000000 : ℚ)⟩]
              lowerPowers := ![⟨(96345106271/312500000000 : ℚ),(3083043400673/10000000000000 : ℚ)⟩, ⟨(816539109327/2500000000000 : ℚ),(3266156437309/10000000000000 : ℚ)⟩, ⟨(898791317133/2000000000000 : ℚ),(2246978292833/5000000000000 : ℚ)⟩]
              upperPowers := ![⟨(246786783881/500000000000 : ℚ),(4935735677621/10000000000000 : ℚ)⟩, ⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(6400197488441/10000000000000 : ℚ),(3200098744221/5000000000000 : ℚ)⟩] }
            { offset := ![(-15875506913599/80000000000000 : ℚ), (-65998059056269/80000000000000 : ℚ), (-7/4 : ℚ), (-63704980520479/80000000000000 : ℚ)]
              slope := ![(55055945158423/80000000000000 : ℚ), (136329018376969/80000000000000 : ℚ), (11/4 : ℚ), (133295404612271/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-49125987019745127/73037500000000000 : ℚ), (-49861254983167/70000000000000 : ℚ), (-2722360428589591/2930000000000000 : ℚ)]
              pairSlope := ![(6876588456427679/4564843750000000 : ℚ), (1952850349869/1250000000000 : ℚ), (2639507495031/1430664062500 : ℚ)]
              pairLower := ![(13949/21568 : ℚ), (37/56 : ℚ), (1047/1408 : ℚ)]
              pairUpper := ![(271/352 : ℚ), (11/14 : ℚ), (217/256 : ℚ)]
              anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(2357073537723/5000000000000 : ℚ),(4714147075447/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4550355751461/10000000000000 : ℚ),(2275177875731/5000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6196773562589/10000000000000 : ℚ),(619677356259/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(605888202783/1000000000000 : ℚ),(6058882027831/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(377073759873/1250000000000 : ℚ),(603318015797/2000000000000 : ℚ)⟩, ⟨(3199172565997/10000000000000 : ℚ),(1599586282999/5000000000000 : ℚ)⟩, ⟨(1106970589689/2500000000000 : ℚ),(4427882358757/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(4871617987381/10000000000000 : ℚ),(2435808993691/5000000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(1586881043331/2500000000000 : ℚ),(253900966933/400000000000 : ℚ)⟩] }
          )
        )
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-195351779130773/200000000000000 : ℚ), (-17/10 : ℚ), (-35586348261423/40000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (380948369967981/200000000000000 : ℚ), (27/10 : ℚ), (359191342069713/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-18810019525240559/25250000000000000 : ℚ), (-151626883421491/230000000000000 : ℚ), (-240115573880429/227000000000000 : ℚ)]
          pairSlope := ![(1601392090054757/986328125000000 : ℚ), (4352657134707/2875000000000 : ℚ), (17844783054217/8867187500000 : ℚ)]
          pairLower := ![(13535/20608 : ℚ), (17/28 : ℚ), (199/256 : ℚ)]
          pairUpper := ![(145/176 : ℚ), (13/16 : ℚ), (405/448 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5233286509031/10000000000000 : ℚ),(654160813629/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(7054599443851/10000000000000 : ℚ),(1763649860963/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6651691519809/10000000000000 : ℚ),(665169151981/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(3213960381807/10000000000000 : ℚ),(200872523863/625000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1481662917327/2500000000000 : ℚ),(5926651669309/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(7615140576589/10000000000000 : ℚ),(761514057659/1000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-15923546110771/16000000000000 : ℚ), (-7/4 : ℚ), (-72392682254379/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (153616669571497/80000000000000 : ℚ), (11/4 : ℚ), (144592877807499/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-188863871695083/250000000000000 : ℚ), (-153446523606349/230000000000000 : ℚ), (-2450474969853627/2270000000000000 : ℚ)]
          pairSlope := ![(7956075513617/4882812500000 : ℚ), (5449736466433/3593750000000 : ℚ), (9010150115197/4433593750000 : ℚ)]
          pairLower := ![(13535/20608 : ℚ), (17/28 : ℚ), (199/256 : ℚ)]
          pairUpper := ![(145/176 : ℚ), (13/16 : ℚ), (405/448 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5170905875311/10000000000000 : ℚ),(323181617207/625000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(6982575889613/10000000000000 : ℚ),(3491287944807/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(102693805261/156250000000 : ℚ),(1314480707341/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1573553973641/5000000000000 : ℚ),(3147107947283/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1467378590611/2500000000000 : ℚ),(1173902872489/2000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(3788408302159/5000000000000 : ℚ),(7576816604319/10000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.split 1 (15/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-28581869894071/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (12515541719427/8000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-108744118508257843/198481250000000000 : ℚ), (-4487018718771/7187500000000 : ℚ), (-775812036624703/872500000000000 : ℚ)]
            pairSlope := ![(66741380484073929/49620312500000000 : ℚ), (167180582357411/115000000000000 : ℚ), (2463193712739/1363281250000 : ℚ)]
            pairLower := ![(1481/2592 : ℚ), (87/142 : ℚ), (369/512 : ℚ)]
            pairUpper := ![(4061/5392 : ℚ), (55/71 : ℚ), (1097/1280 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4203216160891/10000000000000 : ℚ),(1050804040223/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(724279034689/1250000000000 : ℚ),(5794232277513/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2206399577/10000000000 : ℚ),(2206399577001/10000000000000 : ℚ)⟩, ⟨(665983486841/2500000000000 : ℚ),(532786789473/2000000000000 : ℚ)⟩, ⟨(2064963113903/5000000000000 : ℚ),(4129926227807/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4651407471057/10000000000000 : ℚ),(2325703735529/5000000000000 : ℚ)⟩, ⟨(1003718007381/2000000000000 : ℚ),(2509295018453/5000000000000 : ℚ)⟩, ⟨(1318623988109/2000000000000 : ℚ),(3296559970273/5000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-57908064857941/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (125443416338141/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-438669307648037121/793925000000000000 : ℚ), (-290273008563/460000000000 : ℚ), (-49327378502459/54531250000000 : ℚ)]
            pairSlope := ![(66616518083007087/49620312500000000 : ℚ), (83618552592989/57500000000000 : ℚ), (495922457751/272656250000 : ℚ)]
            pairLower := ![(1481/2592 : ℚ), (87/142 : ℚ), (369/512 : ℚ)]
            pairUpper := ![(4061/5392 : ℚ), (55/71 : ℚ), (1097/1280 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2068145173497/5000000000000 : ℚ),(827258069399/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1140394693983/2000000000000 : ℚ),(1425493367479/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(536377037549/2500000000000 : ℚ),(2145508150197/10000000000000 : ℚ)⟩, ⟨(2599471125041/10000000000000 : ℚ),(1299735562521/5000000000000 : ℚ)⟩, ⟨(16251374769/40000000000 : ℚ),(4062843692251/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4585941827267/10000000000000 : ℚ),(1146485456817/2500000000000 : ℚ)⟩, ⟨(4954923310759/10000000000000 : ℚ),(123873082769/250000000000 : ℚ)⟩, ⟨(1308491196201/2000000000000 : ℚ),(3271227990503/5000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-150930110262713/200000000000000 : ℚ), (-17/10 : ℚ), (-5518228380443/8000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (323833283295237/200000000000000 : ℚ), (27/10 : ℚ), (61203058292979/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-59676927638119483/107550000000000000 : ℚ), (-7820261925337579/14445000000000000 : ℚ), (-365451556258791/428500000000000 : ℚ)]
            pairSlope := ![(284711995774063/210058593750000 : ℚ), (150567843310879/112851562500000 : ℚ), (368571625863/209228515625 : ℚ)]
            pairLower := ![(3109/5408 : ℚ), (73/128 : ℚ), (79/112 : ℚ)]
            pairUpper := ![(133/176 : ℚ), (95/127 : ℚ), (2173/2560 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(2219560445039/5000000000000 : ℚ),(4439120890079/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4057520867971/10000000000000 : ℚ),(1014380216993/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1199382530723/2000000000000 : ℚ),(374807040851/625000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2833474920971/5000000000000 : ℚ),(5666949841943/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(224324601847/1000000000000 : ℚ),(2243246018471/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(3896767417619/10000000000000 : ℚ),(194838370881/500000000000 : ℚ)⟩]
            upperPowers := ![⟨(2346849456891/5000000000000 : ℚ),(4693698913783/10000000000000 : ℚ)⟩, ⟨(4566502373337/10000000000000 : ℚ),(2283251186669/5000000000000 : ℚ)⟩, ⟨(6424115709251/10000000000000 : ℚ),(1606028927313/2500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-12244004092073/16000000000000 : ℚ), (-7/4 : ℚ), (-55864300794201/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (129962742266357/80000000000000 : ℚ), (11/4 : ℚ), (122607664328897/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3344288153334709/5975000000000000 : ℚ), (-7884789409593707/14445000000000000 : ℚ), (-3714980097039363/4285000000000000 : ℚ)]
            pairSlope := ![(31582433803063/23339843750000 : ℚ), (300497975646103/225703125000000 : ℚ), (1186423820673/669531250000 : ℚ)]
            pairLower := ![(3109/5408 : ℚ), (73/128 : ℚ), (79/112 : ℚ)]
            pairUpper := ![(133/176 : ℚ), (95/127 : ℚ), (2173/2560 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(437285860431/1000000000000 : ℚ),(4372858604311/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(124697099987/312500000000 : ℚ),(798061439917/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(5907397375743/10000000000000 : ℚ),(23075770999/39062500000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5573075651313/10000000000000 : ℚ),(2786537825657/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(436401367901/2000000000000 : ℚ),(1091003419753/5000000000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(3829348909481/10000000000000 : ℚ),(1914674454741/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4628413761313/10000000000000 : ℚ),(2314206880657/5000000000000 : ℚ)⟩, ⟨(4500696025433/10000000000000 : ℚ),(2250348012717/5000000000000 : ℚ)⟩, ⟨(3185842834033/5000000000000 : ℚ),(6371685668067/10000000000000 : ℚ)⟩] }
        )
      )
      (.cell
        { offset := ![(-29869023654371/200000000000000 : ℚ), (-195351779130773/200000000000000 : ℚ), (-17/10 : ℚ), (-33572643360569/40000000000000 : ℚ)]
          slope := ![(116773015553649/200000000000000 : ℚ), (380948369967981/200000000000000 : ℚ), (27/10 : ℚ), (346256201411757/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-135103263081256283/194710000000000000 : ℚ), (-5278025654906219/9285000000000000 : ℚ), (-1494596074619647/1407500000000000 : ℚ)]
          pairSlope := ![(2364298506428859/1521171875000000 : ℚ), (100224835482431/72539062500000 : ℚ), (17744885131561/8796875000000 : ℚ)]
          pairLower := ![(6595/10368 : ℚ), (73/128 : ℚ), (349/448 : ℚ)]
          pairUpper := ![(71/88 : ℚ), (55/71 : ℚ), (579/640 : ℚ)]
          anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(1436410140667/2500000000000 : ℚ),(5745640562669/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(308572089711/625000000000 : ℚ),(4937153435377/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(7054599443851/10000000000000 : ℚ),(1763649860963/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1282430375599/2000000000000 : ℚ),(1603037969499/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2947837169881/10000000000000 : ℚ),(1473918584941/5000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(5095396858613/10000000000000 : ℚ),(2547698429307/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(560137084713/1000000000000 : ℚ),(5601370847131/10000000000000 : ℚ)⟩, ⟨(1003718007381/2000000000000 : ℚ),(2509295018453/5000000000000 : ℚ)⟩, ⟨(1907595112209/2500000000000 : ℚ),(7630380448837/10000000000000 : ℚ)⟩] }
        { offset := ![(-2351471989319/16000000000000 : ℚ), (-15923546110771/16000000000000 : ℚ), (-7/4 : ℚ), (-68222605433553/80000000000000 : ℚ)]
          slope := ![(45479018694461/80000000000000 : ℚ), (153616669571497/80000000000000 : ℚ), (11/4 : ℚ), (139235546094117/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-136832200334621647/194710000000000000 : ℚ), (-88783275664469/154750000000000 : ℚ), (-6101601591976579/5630000000000000 : ℚ)]
          pairSlope := ![(592441459574877/380292968750000 : ℚ), (13349671234991/9671875000000 : ℚ), (3584125892739/1759375000000 : ℚ)]
          pairLower := ![(6595/10368 : ℚ), (73/128 : ℚ), (349/448 : ℚ)]
          pairUpper := ![(71/88 : ℚ), (55/71 : ℚ), (579/640 : ℚ)]
          anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(1137396150769/2000000000000 : ℚ),(2843490376923/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1218260811313/2500000000000 : ℚ),(4873043245253/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(6982575889613/10000000000000 : ℚ),(3491287944807/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6328888458823/10000000000000 : ℚ),(791111057353/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1440951905201/5000000000000 : ℚ),(2881903810403/10000000000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(1258042735629/2500000000000 : ℚ),(5032170942517/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(554157366259/1000000000000 : ℚ),(5541573662591/10000000000000 : ℚ)⟩, ⟨(4954923310759/10000000000000 : ℚ),(123873082769/250000000000 : ℚ)⟩, ⟨(7592260865901/10000000000000 : ℚ),(3796130432951/5000000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell0011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell001RightLower) (realVector cell0LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0011Data) reserveBounds (by decide +kernel)

private theorem cell001Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell00RightLower) (realVector cell0LeftUpper) :=
  covered_rational_split 2 cell0010Proof cell0011Proof

private theorem cell00Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cell0LeftUpper) :=
  covered_rational_split 1 cell000Proof cell001Proof

private def cell01LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 1 (7/8 : ℚ)
private def cell01RightLower : Fin 4 → ℚ := Function.update cell0RightLower 1 (7/8 : ℚ)

private def cell010Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 1 (13/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-197334434909783/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (383378155724493/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-12058850802193327/16172500000000000 : ℚ), (-427857902740467/698750000000000 : ℚ), (-11800325883989/8750000000000 : ℚ)]
          pairSlope := ![(41921833972859/25269531250000 : ℚ), (50543104230097/34937500000000 : ℚ), (20550325883989/8750000000000 : ℚ)]
          pairLower := ![(715/1184 : ℚ), (10/17 : ℚ), (37/44 : ℚ)]
          pairUpper := ![(271/304 : ℚ), (127/160 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5803953967933/10000000000000 : ℚ),(2901976983967/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7099595476379/10000000000000 : ℚ),(354979773819/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2561985788867/10000000000000 : ℚ),(640496447217/2500000000000 : ℚ)⟩, ⟨(477329095979/2000000000000 : ℚ),(298330684987/1250000000000 : ℚ)⟩, ⟨(6263577112001/10000000000000 : ℚ),(3131788556001/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(7332607009107/10000000000000 : ℚ),(1833151752277/2500000000000 : ℚ)⟩, ⟨(669971157267/1250000000000 : ℚ),(5359769258137/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-16088164877741/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (154625388069581/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-978884008349763/1293800000000000 : ℚ), (-3459302698844593/5590000000000000 : ℚ), (-12097494469021/8750000000000 : ℚ)]
          pairSlope := ![(421133437999341/252695312500000 : ℚ), (25279565647069/17468750000000 : ℚ), (20847494469021/8750000000000 : ℚ)]
          pairLower := ![(715/1184 : ℚ), (10/17 : ℚ), (37/44 : ℚ)]
          pairUpper := ![(271/304 : ℚ), (127/160 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(287288658531/500000000000 : ℚ),(5745773170621/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1405685346087/2000000000000 : ℚ),(1757106682609/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2498184062489/10000000000000 : ℚ),(249818406249/1000000000000 : ℚ)⟩, ⟨(72629906971/312500000000 : ℚ),(2324157023073/10000000000000 : ℚ)⟩, ⟨(6209546460177/10000000000000 : ℚ),(3104773230089/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1458119743933/2000000000000 : ℚ),(3645299359833/5000000000000 : ℚ)⟩, ⟨(2649111784893/5000000000000 : ℚ),(5298223569787/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-221691939165477/200000000000000 : ℚ), (-17/10 : ℚ), (-175804993099161/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (412527845877363/200000000000000 : ℚ), (27/10 : ℚ), (71296430789439/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-570990425747219/840950000000000 : ℚ), (-148006321172121/274000000000000 : ℚ), (-1088509583973229/895000000000000 : ℚ)]
            pairSlope := ![(50703375834443/32849609375000 : ℚ), (3594109993851/2675781250000 : ℚ), (2875833475009/1311035156250 : ℚ)]
            pairLower := ![(607/992 : ℚ), (43/78 : ℚ), (585/704 : ℚ)]
            pairUpper := ![(2109/2560 : ℚ), (37/48 : ℚ), (3843/4096 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1630087787981/2500000000000 : ℚ),(260814046077/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(103414701823/200000000000 : ℚ),(5170735091151/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1909851138321/2500000000000 : ℚ),(1527880910657/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(412595085587/625000000000 : ℚ),(6601521369393/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2654776417239/10000000000000 : ℚ),(66369410431/250000000000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(6065612453377/10000000000000 : ℚ),(3032806226689/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1185192390989/2000000000000 : ℚ),(2962980977473/5000000000000 : ℚ)⟩, ⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩, ⟨(2104641778687/2500000000000 : ℚ),(8418567114749/10000000000000 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-90564833842249/80000000000000 : ℚ), (-7/4 : ℚ), (-71511475153073/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (166741138999501/80000000000000 : ℚ), (11/4 : ℚ), (143470339837957/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-57817016617477957/84095000000000000 : ℚ), (-186567763006583/342500000000000 : ℚ), (-1336429178928551/1074000000000000 : ℚ)]
            pairSlope := ![(50815954027911/32849609375000 : ℚ), (114806163995601/85625000000000 : ℚ), (13101320507726/5899658203125 : ℚ)]
            pairLower := ![(607/992 : ℚ), (43/78 : ℚ), (585/704 : ℚ)]
            pairUpper := ![(2109/2560 : ℚ), (37/48 : ℚ), (3843/4096 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(808614587877/1250000000000 : ℚ),(6468916703017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1276990627733/2500000000000 : ℚ),(5107962510933/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1515828536359/2000000000000 : ℚ),(1894785670449/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6521379083543/10000000000000 : ℚ),(815172385443/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2590370001873/10000000000000 : ℚ),(1295185000937/5000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(1502428550161/2500000000000 : ℚ),(1201942840129/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1173763729767/2000000000000 : ℚ),(1467204662209/2500000000000 : ℚ)⟩, ⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩, ⟨(1048971559347/1250000000000 : ℚ),(8391772474777/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-5614856787419/200000000000000 : ℚ), (-297014887059723/200000000000000 : ℚ), (-17/10 : ℚ), (-215371792356373/200000000000000 : ℚ)]
            slope := ![(40766691296583/200000000000000 : ℚ), (495945621296397/200000000000000 : ℚ), (27/10 : ℚ), (405083394804717/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-3637006438905041/4044000000000000 : ℚ), (-148006321172121/274000000000000 : ℚ), (-501328447709/332031250000 : ℚ)]
            pairSlope := ![(4635060878009/2527500000000 : ℚ), (3594109993851/2675781250000 : ℚ), (833359697709/332031250000 : ℚ)]
            pairLower := ![(1375/1984 : ℚ), (43/78 : ℚ), (1289/1408 : ℚ)]
            pairUpper := ![(287/320 : ℚ), (37/48 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8735731972343/10000000000000 : ℚ),(1091966496543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1583616120267/2500000000000 : ℚ),(6334464481069/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1836835634431/2000000000000 : ℚ),(2296044543039/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1500308869647/2000000000000 : ℚ),(1875386087059/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3715820975359/10000000000000 : ℚ),(2902985137/7812500000 : ℚ)⟩, ⟨(200313123409/1000000000000 : ℚ),(2003131234091/10000000000000 : ℚ)⟩, ⟨(7878720769467/10000000000000 : ℚ),(1969680192367/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(3726886648167/5000000000000 : ℚ),(1490754659267/2000000000000 : ℚ)⟩, ⟨(2476072281189/5000000000000 : ℚ),(4952144562379/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2142817602741/80000000000000 : ℚ), (-121994509817891/80000000000000 : ℚ), (-7/4 : ℚ), (-87935837098673/80000000000000 : ℚ)]
            slope := ![(15393301962379/80000000000000 : ℚ), (201546811174599/80000000000000 : ℚ), (11/4 : ℚ), (163644465953529/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-18507482077589453/20220000000000000 : ℚ), (-186567763006583/342500000000000 : ℚ), (-14418998441271/9296875000000 : ℚ)]
            pairSlope := ![(23343007737383/12637500000000 : ℚ), (114806163995601/85625000000000 : ℚ), (23715873441271/9296875000000 : ℚ)]
            pairLower := ![(1375/1984 : ℚ), (43/78 : ℚ), (1289/1408 : ℚ)]
            pairUpper := ![(287/320 : ℚ), (37/48 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(8713893558419/10000000000000 : ℚ),(435694677921/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1570282805333/2500000000000 : ℚ),(6281131221333/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(4580609344877/5000000000000 : ℚ),(1832243737951/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7438384816069/10000000000000 : ℚ),(743838481607/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(72966384789/200000000000 : ℚ),(3648319239451/10000000000000 : ℚ)⟩, ⟨(1944366345771/10000000000000 : ℚ),(486091586443/2500000000000 : ℚ)⟩, ⟨(3922005752669/5000000000000 : ℚ),(7844011505339/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1482664097483/2000000000000 : ℚ),(926665060927/1250000000000 : ℚ)⟩, ⟨(488811414053/1000000000000 : ℚ),(4888114140531/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (13/16 : ℚ)
      (.split 0 (1/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-46981732650819/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (427846424779791/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-177755593628980347/182810000000000000 : ℚ), (-717884511029683/818000000000000 : ℚ), (-1776966636423/1250000000000 : ℚ)]
            pairSlope := ![(1099844366498211/571281250000000 : ℚ), (366275965824673/204500000000000 : ℚ), (3026966636423/1250000000000 : ℚ)]
            pairLower := ![(3341/4672 : ℚ), (113/157 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(35/38 : ℚ), (17/20 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6909078331001/10000000000000 : ℚ),(3454539165501/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3961540970183/5000000000000 : ℚ),(7923081940367/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4043978445647/10000000000000 : ℚ),(252748652853/625000000000 : ℚ)⟩, ⟨(1028780549131/2500000000000 : ℚ),(164604887861/400000000000 : ℚ)⟩, ⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2002202584103/2500000000000 : ℚ),(8008810336413/10000000000000 : ℚ)⟩, ⟨(6448090131713/10000000000000 : ℚ),(3224045065857/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-96067049093383/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (34623671796021/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-90583303690105501/91405000000000000 : ℚ), (-912651381734627/1022500000000000 : ℚ), (-911683753763/625000000000 : ℚ)]
            pairSlope := ![(5546895371045449/2856406250000000 : ℚ), (92154866479037/51125000000000 : ℚ), (1536683753763/625000000000 : ℚ)]
            pairLower := ![(3341/4672 : ℚ), (113/157 : ℚ), (7/8 : ℚ)]
            pairUpper := ![(35/38 : ℚ), (17/20 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6861932078097/10000000000000 : ℚ),(3430966039049/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7869016317277/10000000000000 : ℚ),(3934508158639/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(79534857973/200000000000 : ℚ),(3976742898651/10000000000000 : ℚ)⟩, ⟨(4048010920547/10000000000000 : ℚ),(1012002730137/2500000000000 : ℚ)⟩, ⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7975946482677/10000000000000 : ℚ),(3987973241339/5000000000000 : ℚ)⟩, ⟨(6395905607911/10000000000000 : ℚ),(799488200989/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-219645048985271/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (410125540893381/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1340147417450955313/1504830000000000000 : ℚ), (-306189195802787/402000000000000 : ℚ), (-61912304651/43505859375 : ℚ)]
            pairSlope := ![(42876578590149281/23512968750000000 : ℚ), (1648686253813609/1005000000000000 : ℚ), (105418164026/43505859375 : ℚ)]
            pairLower := ![(1631/2368 : ℚ), (23/34 : ℚ), (6277/7168 : ℚ)]
            pairUpper := ![(275/307 : ℚ), (35/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1292029699913/2000000000000 : ℚ),(3230074249783/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7594917423951/10000000000000 : ℚ),(474682338997/625000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3654223532629/10000000000000 : ℚ),(365422353263/1000000000000 : ℚ)⟩, ⟨(696148796867/2000000000000 : ℚ),(217546499021/625000000000 : ℚ)⟩, ⟨(6988052456399/10000000000000 : ℚ),(17470131141/25000000000 : ℚ)⟩]
            upperPowers := ![⟨(1857225629397/2500000000000 : ℚ),(7428902517589/10000000000000 : ℚ)⟩, ⟨(2868064368237/5000000000000 : ℚ),(229445149459/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-89713233314233/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (165741669603433/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-340920551260332113/376207500000000000 : ℚ), (-51767312629307/67000000000000 : ℚ), (-12706030538177/8701171875000 : ℚ)]
            pairSlope := ![(21590034727639283/11756484375000000 : ℚ), (275832216554553/167500000000000 : ℚ), (21407202413177/8701171875000 : ℚ)]
            pairLower := ![(1631/2368 : ℚ), (23/34 : ℚ), (6277/7168 : ℚ)]
            pairUpper := ![(275/307 : ℚ), (35/43 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(400505505867/625000000000 : ℚ),(6408088093873/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7533712254701/10000000000000 : ℚ),(3766856127351/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3586730313081/10000000000000 : ℚ),(1793365156541/5000000000000 : ℚ)⟩, ⟨(3413379117231/10000000000000 : ℚ),(213336194827/625000000000 : ℚ)⟩, ⟨(54233033021/78125000000 : ℚ),(6941828226689/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1477625479031/2000000000000 : ℚ),(1847031848789/2500000000000 : ℚ)⟩, ⟨(5677391838609/10000000000000 : ℚ),(567739183861/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 0 (1/16 : ℚ)
        (.split 3 (7/8 : ℚ)
          (.cell
            { offset := ![(-29869023654371/200000000000000 : ℚ), (-247218401162123/200000000000000 : ℚ), (-17/10 : ℚ), (-215961579702507/200000000000000 : ℚ)]
              slope := ![(116773015553649/200000000000000 : ℚ), (441828982244961/200000000000000 : ℚ), (27/10 : ℚ), (405781492501521/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-135262245587097413/148580000000000000 : ℚ), (-492792773879233/610000000000000 : ℚ), (-8086472067257/6132812500000 : ℚ)]
              pairSlope := ![(170517243165579/92862500000000 : ℚ), (259694460765861/152500000000000 : ℚ), (3534584772173/1533203125000 : ℚ)]
              pairLower := ![(14159/19648 : ℚ), (49/71 : ℚ), (111/128 : ℚ)]
              pairUpper := ![(279/320 : ℚ), (5/6 : ℚ), (1711/1792 : ℚ)]
              anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6351811167719/10000000000000 : ℚ),(158795279193/250000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(8182018189721/10000000000000 : ℚ),(4091009094861/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7514472083361/10000000000000 : ℚ),(3757236041681/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(258052722043/625000000000 : ℚ),(4128843552689/10000000000000 : ℚ)⟩, ⟨(1836969217811/5000000000000 : ℚ),(3673938435623/10000000000000 : ℚ)⟩, ⟨(272248262031/400000000000 : ℚ),(850775818847/1250000000000 : ℚ)⟩]
              upperPowers := ![⟨(6905997350173/10000000000000 : ℚ),(3452998675087/5000000000000 : ℚ)⟩, ⟨(764048009577/1250000000000 : ℚ),(6112384076617/10000000000000 : ℚ)⟩, ⟨(8825969277731/10000000000000 : ℚ),(2206492319433/2500000000000 : ℚ)⟩] }
            { offset := ![(-2351471989319/16000000000000 : ℚ), (-101196847569171/80000000000000 : ℚ), (-7/4 : ℚ), (-88181111634277/80000000000000 : ℚ)]
              slope := ![(45479018694461/80000000000000 : ℚ), (35789051523357/16000000000000 : ℚ), (11/4 : ℚ), (163934783453177/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-34417001893537559/37145000000000000 : ℚ), (-500447049982473/610000000000000 : ℚ), (-1060566035727023/785000000000000 : ℚ)]
              pairSlope := ![(429348186025601/232156250000000 : ℚ), (130487841788103/76250000000000 : ℚ), (14333873706859/6132812500000 : ℚ)]
              pairLower := ![(14159/19648 : ℚ), (49/71 : ℚ), (111/128 : ℚ)]
              pairUpper := ![(279/320 : ℚ), (5/6 : ℚ), (1711/1792 : ℚ)]
              anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3149325415509/5000000000000 : ℚ),(6298650831019/10000000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8133875346217/10000000000000 : ℚ),(4066937673109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7451581066053/10000000000000 : ℚ),(3725790533027/5000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(2030879440911/5000000000000 : ℚ),(4061758881823/10000000000000 : ℚ)⟩, ⟨(1803220206901/5000000000000 : ℚ),(3606440413803/10000000000000 : ℚ)⟩, ⟨(1351576931807/2000000000000 : ℚ),(1689471164759/2500000000000 : ℚ)⟩]
              upperPowers := ![⟨(1714703867077/2500000000000 : ℚ),(6858815468309/10000000000000 : ℚ)⟩, ⟨(3028458157963/5000000000000 : ℚ),(6056916315927/10000000000000 : ℚ)⟩, ⟨(1100697612859/1250000000000 : ℚ),(8805580902873/10000000000000 : ℚ)⟩] }
          )
          (.cell
            { offset := ![(-29869023654371/200000000000000 : ℚ), (-306998818768121/200000000000000 : ℚ), (-17/10 : ℚ), (-250489610502131/200000000000000 : ℚ)]
              slope := ![(116773015553649/200000000000000 : ℚ), (506377719920043/200000000000000 : ℚ), (27/10 : ℚ), (445501025652753/200000000000000 : ℚ)]
              radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
              pairOffset := ![(-298101054759016521/267890000000000000 : ℚ), (-492792773879233/610000000000000 : ℚ), (-1029277662547/664062500000 : ℚ)]
              pairSlope := ![(870170193999529/418578125000000 : ℚ), (259694460765861/152500000000000 : ℚ), (1693340162547/664062500000 : ℚ)]
              pairLower := ![(30991/39296 : ℚ), (49/71 : ℚ), (239/256 : ℚ)]
              pairUpper := ![(37/40 : ℚ), (5/6 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(902937702259/1000000000000 : ℚ),(9029377022591/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1473468297071/2000000000000 : ℚ),(1841835371339/2500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1172170647963/1250000000000 : ℚ),(1875473036741/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8250018993569/10000000000000 : ℚ),(825001899357/1000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(210695641887/400000000000 : ℚ),(658423880897/1250000000000 : ℚ)⟩, ⟨(1836969217811/5000000000000 : ℚ),(3673938435623/10000000000000 : ℚ)⟩, ⟨(2076664959363/2500000000000 : ℚ),(8306659837453/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(4050910823261/5000000000000 : ℚ),(8101821646523/10000000000000 : ℚ)⟩, ⟨(764048009577/1250000000000 : ℚ),(6112384076617/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
            { offset := ![(-2351471989319/16000000000000 : ℚ), (-126172489160379/80000000000000 : ℚ), (-7/4 : ℚ), (-102560854053571/80000000000000 : ℚ)]
              slope := ![(45479018694461/80000000000000 : ℚ), (205912332353277/80000000000000 : ℚ), (11/4 : ℚ), (180476400996507/80000000000000 : ℚ)]
              radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
              pairOffset := ![(-304514263954734643/267890000000000000 : ℚ), (-500447049982473/610000000000000 : ℚ), (-1057767839323/664062500000 : ℚ)]
              pairSlope := ![(109947122758371/52322265625000 : ℚ), (130487841788103/76250000000000 : ℚ), (1721830339323/664062500000 : ℚ)]
              pairLower := ![(30991/39296 : ℚ), (49/71 : ℚ), (239/256 : ℚ)]
              pairUpper := ![(37/40 : ℚ), (5/6 : ℚ), (1 : ℚ)]
              anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(9012320654311/10000000000000 : ℚ),(1126540081789/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7325775289539/10000000000000 : ℚ),(366288764477/500000000000 : ℚ)⟩]
              anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(9359651470603/10000000000000 : ℚ),(2339912867651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1025434096571/1250000000000 : ℚ),(8203472772569/10000000000000 : ℚ)⟩]
              lowerPowers := ![⟨(20332929657/39062500000 : ℚ),(5205229992193/10000000000000 : ℚ)⟩, ⟨(1803220206901/5000000000000 : ℚ),(3606440413803/10000000000000 : ℚ)⟩, ⟨(2069542415169/2500000000000 : ℚ),(8278169660677/10000000000000 : ℚ)⟩]
              upperPowers := ![⟨(1008787699377/1250000000000 : ℚ),(8070301595017/10000000000000 : ℚ)⟩, ⟨(3028458157963/5000000000000 : ℚ),(6056916315927/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          )
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-217774284806847/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (407922681733173/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-596224131937081649/656610000000000000 : ℚ), (-198444202873343/284609375000000 : ℚ), (-6497001857627/4619140625000 : ℚ)]
            pairSlope := ![(9465563181780377/5129765625000000 : ℚ), (14157695631476553/9107500000000000 : ℚ), (11116142482627/4619140625000 : ℚ)]
            pairLower := ![(1379/1984 : ℚ), (101/156 : ℚ), (3111/3584 : ℚ)]
            pairUpper := ![(145/161 : ℚ), (125/157 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6405126023729/10000000000000 : ℚ),(640512602373/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7554123735799/10000000000000 : ℚ),(37770618679/50000000000 : ℚ)⟩]
            lowerPowers := ![⟨(936269819579/2500000000000 : ℚ),(3745079278317/10000000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(6823959290677/10000000000000 : ℚ),(3411979645339/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(753813204601/1000000000000 : ℚ),(7538132046011/10000000000000 : ℚ)⟩, ⟨(5404157200171/10000000000000 : ℚ),(1351039300043/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-711480302459/640000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (164825330147731/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-50575523462431281/54717500000000000 : ℚ), (-12863107899711799/18215000000000000 : ℚ), (-2666170250729/1847656250000 : ℚ)]
            pairSlope := ![(6357209573521541/3419843750000000 : ℚ), (14189806103763069/9107500000000000 : ℚ), (4513826500729/1847656250000 : ℚ)]
            pairLower := ![(1379/1984 : ℚ), (101/156 : ℚ), (3111/3584 : ℚ)]
            pairUpper := ![(145/161 : ℚ), (125/157 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(254100108021/400000000000 : ℚ),(3176251350263/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(374603023063/500000000000 : ℚ),(7492060461261/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1838790070217/5000000000000 : ℚ),(735516028087/2000000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(1693959553441/2500000000000 : ℚ),(1355167642753/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7498784051587/10000000000000 : ℚ),(1874696012897/2500000000000 : ℚ)⟩, ⟨(5342917787313/10000000000000 : ℚ),(2671458893657/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell010Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cell01LeftUpper) :=
  CertificateTree.sound_checked (tree := cell010Data) reserveBounds (by decide +kernel)

private def cell011LeftUpper : Fin 4 → ℚ := Function.update cellLeftUpper 2 (5/16 : ℚ)
private def cell011RightLower : Fin 4 → ℚ := Function.update cell01RightLower 2 (5/16 : ℚ)

private def cell0110Data : CertificateTree :=
  (.split 3 (7/8 : ℚ)
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-221691939165477/200000000000000 : ℚ), (-17/10 : ℚ), (-34171217128211/40000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (412527845877363/200000000000000 : ℚ), (27/10 : ℚ), (350130473964621/200000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-5142574199635469/7355000000000000 : ℚ), (-36807857699731/92500000000000 : ℚ), (-162786540812431007/138990000000000000 : ℚ)]
        pairSlope := ![(90321988815513/57460937500000 : ℚ), (1645534896391/1445312500000 : ℚ), (7277001441226/3393310546875 : ℚ)]
        pairLower := ![(535/864 : ℚ), (29/64 : ℚ), (571/704 : ℚ)]
        pairUpper := ![(213/256 : ℚ), (95/128 : ℚ), (9569/10240 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1630087787981/2500000000000 : ℚ),(260814046077/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5025178989441/10000000000000 : ℚ),(2512589494721/5000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1909851138321/2500000000000 : ℚ),(1527880910657/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6483897666011/10000000000000 : ℚ),(1620974416503/2500000000000 : ℚ)⟩]
        lowerPowers := ![⟨(2741372846641/10000000000000 : ℚ),(1370686423321/5000000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(2840804301633/5000000000000 : ℚ),(5681608603267/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(304331584583/500000000000 : ℚ),(6086631691661/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩, ⟨(832779094553/1000000000000 : ℚ),(8327790945531/10000000000000 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-90564833842249/80000000000000 : ℚ), (-7/4 : ℚ), (-69461689148429/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (166741138999501/80000000000000 : ℚ), (11/4 : ℚ), (140839541267271/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-1302508138750423/1838750000000000 : ℚ), (-73871844614873/185000000000000 : ℚ), (-166441228587019421/138990000000000000 : ℚ)]
        pairSlope := ![(90570691839267/57460937500000 : ℚ), (8176740779/7226562500 : ℚ), (29449015561669/13573242187500 : ℚ)]
        pairLower := ![(535/864 : ℚ), (29/64 : ℚ), (571/704 : ℚ)]
        pairUpper := ![(213/256 : ℚ), (95/128 : ℚ), (9569/10240 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(808614587877/1250000000000 : ℚ),(6468916703017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2480774612443/5000000000000 : ℚ),(4961549224887/10000000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1515828536359/2000000000000 : ℚ),(1894785670449/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(640179733033/1000000000000 : ℚ),(6401797330331/10000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(107058240151/400000000000 : ℚ),(41819625059/156250000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(140560888497/250000000000 : ℚ),(5622435539881/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(753865758987/1250000000000 : ℚ),(6030926071897/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩, ⟨(8299618772759/10000000000000 : ℚ),(207490469319/250000000000 : ℚ)⟩] }
    )
    (.cell
      { offset := ![(-5614856787419/200000000000000 : ℚ), (-297014887059723/200000000000000 : ℚ), (-17/10 : ℚ), (-213485606507691/200000000000000 : ℚ)]
        slope := ![(40766691296583/200000000000000 : ℚ), (495945621296397/200000000000000 : ℚ), (27/10 : ℚ), (80569211090373/40000000000000 : ℚ)]
        radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
        pairOffset := ![(-9837643707934249/10610000000000000 : ℚ), (-36807857699731/92500000000000 : ℚ), (-3092305312069/2078125000000 : ℚ)]
        pairSlope := ![(61969949659629/33156250000000 : ℚ), (1645534896391/1445312500000 : ℚ), (5170430312069/2078125000000 : ℚ)]
        pairLower := ![(3637/5184 : ℚ), (29/64 : ℚ), (1275/1408 : ℚ)]
        pairUpper := ![(29/32 : ℚ), (95/128 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8735731972343/10000000000000 : ℚ),(1091966496543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1255797685339/2000000000000 : ℚ),(784873553337/1250000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1836835634431/2000000000000 : ℚ),(2296044543039/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7460112137997/10000000000000 : ℚ),(3730056068999/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(768141851311/2000000000000 : ℚ),(960177314139/2500000000000 : ℚ)⟩, ⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(1912451100901/2500000000000 : ℚ),(1529960880721/2000000000000 : ℚ)⟩]
        upperPowers := ![⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩, ⟨(4470816203117/10000000000000 : ℚ),(2235408101559/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      { offset := ![(-2142817602741/80000000000000 : ℚ), (-121994509817891/80000000000000 : ℚ), (-7/4 : ℚ), (-87151513699779/80000000000000 : ℚ)]
        slope := ![(15393301962379/80000000000000 : ℚ), (201546811174599/80000000000000 : ℚ), (11/4 : ℚ), (162714124158553/80000000000000 : ℚ)]
        radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
        pairOffset := ![(-2003536429670191/2122000000000000 : ℚ), (-73871844614873/185000000000000 : ℚ), (-15877967320993/10390625000000 : ℚ)]
        pairSlope := ![(312265317060801/165781250000000 : ℚ), (8176740779/7226562500 : ℚ), (26268592320993/10390625000000 : ℚ)]
        pairLower := ![(3637/5184 : ℚ), (29/64 : ℚ), (1275/1408 : ℚ)]
        pairUpper := ![(29/32 : ℚ), (95/128 : ℚ), (1 : ℚ)]
        anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(8713893558419/10000000000000 : ℚ),(435694677921/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6225108121411/10000000000000 : ℚ),(1556277030353/2500000000000 : ℚ)⟩]
        anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(4580609344877/5000000000000 : ℚ),(1832243737951/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7396096552661/10000000000000 : ℚ),(3698048276331/5000000000000 : ℚ)⟩]
        lowerPowers := ![⟨(3773247974001/10000000000000 : ℚ),(1886623987001/5000000000000 : ℚ)⟩, ⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1902986538159/2500000000000 : ℚ),(7611946152637/10000000000000 : ℚ)⟩]
        upperPowers := ![⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩, ⟨(4404661091141/10000000000000 : ℚ),(2202330545571/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
    )
  )
private theorem cell0110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cell011LeftUpper) :=
  CertificateTree.sound_checked (tree := cell0110Data) reserveBounds (by decide +kernel)

private def cell0111Data : CertificateTree :=
  (.split 0 (1/16 : ℚ)
    (.split 1 (15/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-247218401162123/200000000000000 : ℚ), (-17/10 : ℚ), (-212998577906849/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (441828982244961/200000000000000 : ℚ), (27/10 : ℚ), (402267168492183/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14209187634595157/15390000000000000 : ℚ), (-586262218822299/807500000000000 : ℚ), (-1076954463095173/830000000000000 : ℚ)]
            pairSlope := ![(11134234813009/6011718750000 : ℚ), (16111150055131/10093750000000 : ℚ), (1480212210491/648437500000 : ℚ)]
            pairLower := ![(7477/10304 : ℚ), (83/127 : ℚ), (55/64 : ℚ)]
            pairUpper := ![(7/8 : ℚ), (13/16 : ℚ), (853/896 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3132332028041/5000000000000 : ℚ),(6264664056083/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(8182018189721/10000000000000 : ℚ),(4091009094861/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3724696004557/5000000000000 : ℚ),(1489878401823/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(262922740301/625000000000 : ℚ),(4206763844817/10000000000000 : ℚ)⟩, ⟨(3171325377307/10000000000000 : ℚ),(792831344327/2500000000000 : ℚ)⟩, ⟨(1660478820617/2500000000000 : ℚ),(6641915282469/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(871629170447/1250000000000 : ℚ),(6973033363577/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(4378252077299/5000000000000 : ℚ),(8756504154599/10000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-101196847569171/80000000000000 : ℚ), (-7/4 : ℚ), (-86949015787547/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (35789051523357/16000000000000 : ℚ), (11/4 : ℚ), (162473433159719/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-803643200285657/855000000000000 : ℚ), (-31275371563367/42500000000000 : ℚ), (-1103163173610171/830000000000000 : ℚ)]
            pairSlope := ![(24926254971289/13359375000000 : ℚ), (17011071300497/10625000000000 : ℚ), (15002551048779/6484375000000 : ℚ)]
            pairLower := ![(7477/10304 : ℚ), (83/127 : ℚ), (55/64 : ℚ)]
            pairUpper := ![(7/8 : ℚ), (13/16 : ℚ), (853/896 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6210643984823/10000000000000 : ℚ),(776330498103/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8133875346217/10000000000000 : ℚ),(4066937673109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3692578026357/5000000000000 : ℚ),(1477031210543/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4139846222391/10000000000000 : ℚ),(517480777799/1250000000000 : ℚ)⟩, ⟨(3104591909619/10000000000000 : ℚ),(155229595481/500000000000 : ℚ)⟩, ⟨(1647944101673/2500000000000 : ℚ),(6591776406693/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6926632492473/10000000000000 : ℚ),(3463316246237/5000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(8734997985089/10000000000000 : ℚ),(873499798509/1000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-306998818768121/200000000000000 : ℚ), (-17/10 : ℚ), (-249402037645151/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (506377719920043/200000000000000 : ℚ), (27/10 : ℚ), (444282170073759/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-31213051905680747/27630000000000000 : ℚ), (-586262218822299/807500000000000 : ℚ), (-1083722671631/703125000000 : ℚ)]
            pairSlope := ![(226458885778783/107929687500000 : ℚ), (16111150055131/10093750000000 : ℚ), (1786847671631/703125000000 : ℚ)]
            pairLower := ![(2339/2944 : ℚ), (83/127 : ℚ), (119/128 : ℚ)]
            pairUpper := ![(13/14 : ℚ), (13/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(902937702259/1000000000000 : ℚ),(9029377022591/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1467070809677/2000000000000 : ℚ),(3667677024193/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1172170647963/1250000000000 : ℚ),(1875473036741/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4113723796979/5000000000000 : ℚ),(8227447593959/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(167918886333/312500000000 : ℚ),(5373404362657/10000000000000 : ℚ)⟩, ⟨(3171325377307/10000000000000 : ℚ),(792831344327/2500000000000 : ℚ)⟩, ⟨(513322020523/625000000000 : ℚ),(8213152328369/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4093279111631/5000000000000 : ℚ),(8186558223263/10000000000000 : ℚ)⟩, ⟨(5708514362367/10000000000000 : ℚ),(5574721057/9765625000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-126172489160379/80000000000000 : ℚ), (-7/4 : ℚ), (-102107328547641/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (205912332353277/80000000000000 : ℚ), (11/4 : ℚ), (179968129680603/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-3189325665593417/2763000000000000 : ℚ), (-31275371563367/42500000000000 : ℚ), (-46400328683/29296875000 : ℚ)]
            pairSlope := ![(457936786062623/215859375000000 : ℚ), (17011071300497/10625000000000 : ℚ), (75697203683/29296875000 : ℚ)]
            pairLower := ![(2339/2944 : ℚ), (83/127 : ℚ), (119/128 : ℚ)]
            pairUpper := ![(13/14 : ℚ), (13/16 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(9012320654311/10000000000000 : ℚ),(1126540081789/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(455836288159/625000000000 : ℚ),(1458676122109/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(9359651470603/10000000000000 : ℚ),(2339912867651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1022546191367/1250000000000 : ℚ),(8180369530937/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2655976014681/5000000000000 : ℚ),(5311952029363/10000000000000 : ℚ)⟩, ⟨(3104591909619/10000000000000 : ℚ),(155229595481/500000000000 : ℚ)⟩, ⟨(8183267111607/10000000000000 : ℚ),(1022908388951/1250000000000 : ℚ)⟩]
            upperPowers := ![⟨(1631255978621/2000000000000 : ℚ),(4078139946553/5000000000000 : ℚ)⟩, ⟨(353097208283/625000000000 : ℚ),(5649555332529/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-247218401162123/200000000000000 : ℚ), (-17/10 : ℚ), (-210061303071493/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (441828982244961/200000000000000 : ℚ), (27/10 : ℚ), (398765441311029/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-327544151954862119/350270000000000000 : ℚ), (-31458465965973/50000000000000 : ℚ), (-12766995599877/10000000000000 : ℚ)]
            pairSlope := ![(10215682357292071/5472968750000000 : ℚ), (2288167912331/1562500000000 : ℚ), (44144814557/19531250000 : ℚ)]
            pairLower := ![(15749/21568 : ℚ), (17/28 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(309/352 : ℚ), (11/14 : ℚ), (243/256 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1544568404937/2500000000000 : ℚ),(6178273619749/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(8182018189721/10000000000000 : ℚ),(4091009094861/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7384545209463/10000000000000 : ℚ),(923068151183/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4278547836323/10000000000000 : ℚ),(1069636959081/2500000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(3240071773487/5000000000000 : ℚ),(259205741879/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(879291178397/1250000000000 : ℚ),(7034329427177/10000000000000 : ℚ)⟩, ⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(1085923034353/1250000000000 : ℚ),(347495370993/400000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-101196847569171/80000000000000 : ℚ), (-7/4 : ℚ), (-17145586227509/16000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (35789051523357/16000000000000 : ℚ), (11/4 : ℚ), (161017694395789/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-6670618674880059/7005400000000000 : ℚ), (-31805144974973/50000000000000 : ℚ), (-81711690349443/62500000000000 : ℚ)]
            pairSlope := ![(10293766032019349/5472968750000000 : ℚ), (9158109474549/6250000000000 : ℚ), (2236486277079/976562500000 : ℚ)]
            pairLower := ![(15749/21568 : ℚ), (17/28 : ℚ), (109/128 : ℚ)]
            pairUpper := ![(309/352 : ℚ), (11/14 : ℚ), (243/256 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(153085591317/250000000000 : ℚ),(6123423652681/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8133875346217/10000000000000 : ℚ),(4066937673109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7318986108899/10000000000000 : ℚ),(73189861089/100000000000 : ℚ)⟩]
            lowerPowers := ![⟨(65809497307/156250000000 : ℚ),(4211807827649/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(6428289880217/10000000000000 : ℚ),(3214144940109/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1397730652771/2000000000000 : ℚ),(436790828991/625000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(541548509831/625000000000 : ℚ),(8664776157297/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-306998818768121/200000000000000 : ℚ), (-17/10 : ℚ), (-248317442697347/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (506377719920043/200000000000000 : ℚ), (27/10 : ℚ), (443064689817633/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-717274818004841317/626330000000000000 : ℚ), (-31458465965973/50000000000000 : ℚ), (-113750214937/74218750000 : ℚ)]
            pairSlope := ![(2588350623538097/1223300781250000 : ℚ), (2288167912331/1562500000000 : ℚ), (187968964937/74218750000 : ℚ)]
            pairLower := ![(34501/43136 : ℚ), (17/28 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(41/44 : ℚ), (11/14 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(902937702259/1000000000000 : ℚ),(9029377022591/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7303454196979/10000000000000 : ℚ),(365172709849/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1172170647963/1250000000000 : ℚ),(1875473036741/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(8204901663289/10000000000000 : ℚ),(820490166329/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2735570416139/5000000000000 : ℚ),(5471140832279/10000000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4132036897681/5000000000000 : ℚ),(8264073795363/10000000000000 : ℚ)⟩, ⟨(2607261297263/5000000000000 : ℚ),(5214522594527/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-126172489160379/80000000000000 : ℚ), (-7/4 : ℚ), (-101655081322967/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (205912332353277/80000000000000 : ℚ), (11/4 : ℚ), (1435683782599/640000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-91635878824567541/78291250000000000 : ℚ), (-31805144974973/50000000000000 : ℚ), (-292188170889/185546875000 : ℚ)]
            pairSlope := ![(10470678587378383/4893203125000000 : ℚ), (9158109474549/6250000000000 : ℚ), (477735045889/185546875000 : ℚ)]
            pairLower := ![(34501/43136 : ℚ), (17/28 : ℚ), (237/256 : ℚ)]
            pairUpper := ![(41/44 : ℚ), (11/14 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(9012320654311/10000000000000 : ℚ),(1126540081789/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7261077237353/10000000000000 : ℚ),(3630538618677/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(9359651470603/10000000000000 : ℚ),(2339912867651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(509830888707/625000000000 : ℚ),(8157294219313/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2705188229053/5000000000000 : ℚ),(5410376458107/10000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(329397832399/400000000000 : ℚ),(1029368226247/1250000000000 : ℚ)⟩, ⟨(2576011457933/5000000000000 : ℚ),(5152022915867/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
    (.split 1 (15/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-247218401162123/200000000000000 : ℚ), (-17/10 : ℚ), (-199784001321403/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (441828982244961/200000000000000 : ℚ), (27/10 : ℚ), (386367700138677/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-381635463359390077/447245000000000000 : ℚ), (-4487018718771/7187500000000 : ℚ), (-510299892706533/392500000000000 : ℚ)]
            pairSlope := ![(24654485354267187/13976406250000000 : ℚ), (167180582357411/115000000000000 : ℚ), (70083605043/30664062500 : ℚ)]
            pairLower := ![(1211/1728 : ℚ), (87/142 : ℚ), (881/1024 : ℚ)]
            pairUpper := ![(4607/5392 : ℚ), (55/71 : ℚ), (1219/1280 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5876000038863/10000000000000 : ℚ),(367250002429/625000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(8182018189721/10000000000000 : ℚ),(4091009094861/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(286198296399/400000000000 : ℚ),(894369676247/1250000000000 : ℚ)⟩]
            lowerPowers := ![⟨(239332187807/625000000000 : ℚ),(3829315004913/10000000000000 : ℚ)⟩, ⟨(665983486841/2500000000000 : ℚ),(532786789473/2000000000000 : ℚ)⟩, ⟨(6662313575273/10000000000000 : ℚ),(3331156787637/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(261555874641/400000000000 : ℚ),(3269448433013/5000000000000 : ℚ)⟩, ⟨(1003718007381/2000000000000 : ℚ),(2509295018453/5000000000000 : ℚ)⟩, ⟨(8764821726563/10000000000000 : ℚ),(2191205431641/2500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-101196847569171/80000000000000 : ℚ), (-7/4 : ℚ), (-81457966176241/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (35789051523357/16000000000000 : ℚ), (11/4 : ℚ), (155866746650593/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-31037155709550599/35779600000000000 : ℚ), (-290273008563/460000000000 : ℚ), (-2090949450029381/1570000000000000 : ℚ)]
            pairSlope := ![(24802149475365129/13976406250000000 : ℚ), (83618552592989/57500000000000 : ℚ), (142070177199/61328125000 : ℚ)]
            pairLower := ![(1211/1728 : ℚ), (87/142 : ℚ), (881/1024 : ℚ)]
            pairUpper := ![(4607/5392 : ℚ), (55/71 : ℚ), (1219/1280 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1454606538861/2500000000000 : ℚ),(1163685231089/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8133875346217/10000000000000 : ℚ),(4066937673109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7084852120481/10000000000000 : ℚ),(3542426060241/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3761846875177/10000000000000 : ℚ),(1880923437589/5000000000000 : ℚ)⟩, ⟨(2599471125041/10000000000000 : ℚ),(1299735562521/5000000000000 : ℚ)⟩, ⟨(6612396196041/10000000000000 : ℚ),(3306198098021/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1621914336537/2500000000000 : ℚ),(6487657346149/10000000000000 : ℚ)⟩, ⟨(4954923310759/10000000000000 : ℚ),(123873082769/250000000000 : ℚ)⟩, ⟨(4371724427013/5000000000000 : ℚ),(8743448854027/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-306998818768121/200000000000000 : ℚ), (-17/10 : ℚ), (-46567897695157/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (506377719920043/200000000000000 : ℚ), (27/10 : ℚ), (425469683511639/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-5060666653387605141/4874710000000000000 : ℚ), (-4487018718771/7187500000000 : ℚ), (-538476740941/349121093750 : ℚ)]
            pairSlope := ![(7582690188441441/3808367187500000 : ℚ), (167180582357411/115000000000000 : ℚ), (887597834691/349121093750 : ℚ)]
            pairLower := ![(7937/10368 : ℚ), (87/142 : ℚ), (1905/2048 : ℚ)]
            pairUpper := ![(305/337 : ℚ), (55/71 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(902937702259/1000000000000 : ℚ),(9029377022591/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3424110124643/5000000000000 : ℚ),(6848220249287/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1172170647963/1250000000000 : ℚ),(1875473036741/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3939534106589/5000000000000 : ℚ),(7879068213179/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2430332877949/5000000000000 : ℚ),(4860665755899/10000000000000 : ℚ)⟩, ⟨(665983486841/2500000000000 : ℚ),(532786789473/2000000000000 : ℚ)⟩, ⟨(8224804330617/10000000000000 : ℚ),(4112402165309/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1909628301857/2500000000000 : ℚ),(7638513207429/10000000000000 : ℚ)⟩, ⟨(1003718007381/2000000000000 : ℚ),(2509295018453/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-126172489160379/80000000000000 : ℚ), (-7/4 : ℚ), (-95205250069199/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (205912332353277/80000000000000 : ℚ), (11/4 : ℚ), (172128460381163/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-322685929690481201/304669375000000000 : ℚ), (-290273008563/460000000000 : ℚ), (-553332974443/349121093750 : ℚ)]
            pairSlope := ![(7655009934436389/3808367187500000 : ℚ), (83618552592989/57500000000000 : ℚ), (902454068193/349121093750 : ℚ)]
            pairLower := ![(7937/10368 : ℚ), (87/142 : ℚ), (1905/2048 : ℚ)]
            pairUpper := ![(305/337 : ℚ), (55/71 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(9012320654311/10000000000000 : ℚ),(1126540081789/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6800375004941/10000000000000 : ℚ),(3400187502471/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(9359651470603/10000000000000 : ℚ),(2339912867651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(489001307901/625000000000 : ℚ),(7824020926417/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4796161818333/10000000000000 : ℚ),(2398080909167/5000000000000 : ℚ)⟩, ⟨(2599471125041/10000000000000 : ℚ),(1299735562521/5000000000000 : ℚ)⟩, ⟨(8195091863613/10000000000000 : ℚ),(4097545931807/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7600502930703/10000000000000 : ℚ),(475031433169/625000000000 : ℚ)⟩, ⟨(4954923310759/10000000000000 : ℚ),(123873082769/250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-247218401162123/200000000000000 : ℚ), (-17/10 : ℚ), (-197144347876553/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (441828982244961/200000000000000 : ℚ), (27/10 : ℚ), (383145593252193/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-52202435718616559/60230000000000000 : ℚ), (-7820261925337579/14445000000000000 : ℚ), (-22227520614422707/17370000000000000 : ℚ)]
            pairSlope := ![(1676014104121357/941093750000000 : ℚ), (150567843310879/112851562500000 : ℚ), (3839395271173/1696289062500 : ℚ)]
            pairLower := ![(7637/10816 : ℚ), (73/128 : ℚ), (191/224 : ℚ)]
            pairUpper := ![(151/176 : ℚ), (95/127 : ℚ), (2431/2560 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2899181586419/5000000000000 : ℚ),(5798363172839/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(8182018189721/10000000000000 : ℚ),(4091009094861/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7095288763929/10000000000000 : ℚ),(709528876393/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3907612609973/10000000000000 : ℚ),(1953806304987/5000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(1625775036457/2500000000000 : ℚ),(6503100145829/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3306157653121/5000000000000 : ℚ),(6612315306243/10000000000000 : ℚ)⟩, ⟨(4566502373337/10000000000000 : ℚ),(2283251186669/5000000000000 : ℚ)⟩, ⟨(543565018799/625000000000 : ℚ),(1739408060157/2000000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-101196847569171/80000000000000 : ℚ), (-7/4 : ℚ), (-80361903642339/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (35789051523357/16000000000000 : ℚ), (11/4 : ℚ), (6181153291137/3200000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-79624627498745197/90345000000000000 : ℚ), (-7884789409593707/14445000000000000 : ℚ), (-22762741811186189/17370000000000000 : ℚ)]
            pairSlope := ![(5059552915450033/2823281250000000 : ℚ), (300497975646103/225703125000000 : ℚ), (15561701700419/6785156250000 : ℚ)]
            pairLower := ![(7637/10816 : ℚ), (73/128 : ℚ), (191/224 : ℚ)]
            pairUpper := ![(151/176 : ℚ), (95/127 : ℚ), (2431/2560 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5740135974451/10000000000000 : ℚ),(1435033993613/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8133875346217/10000000000000 : ℚ),(4066937673109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7024037830837/10000000000000 : ℚ),(3512018915419/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1920102054667/5000000000000 : ℚ),(768040821867/2000000000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(3225742631141/5000000000000 : ℚ),(6451485262283/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6561857103121/10000000000000 : ℚ),(3280928551561/5000000000000 : ℚ)⟩, ⟨(4500696025433/10000000000000 : ℚ),(2250348012717/5000000000000 : ℚ)⟩, ⟨(8674585505199/10000000000000 : ℚ),(21686463763/25000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-306998818768121/200000000000000 : ℚ), (-17/10 : ℚ), (-231867776206433/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (506377719920043/200000000000000 : ℚ), (27/10 : ℚ), (424350835802451/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-12784139803920649/12110000000000000 : ℚ), (-7820261925337579/14445000000000000 : ℚ), (-7909020276107/5156250000000 : ℚ)]
            pairSlope := ![(47580303824911/23652343750000 : ℚ), (150567843310879/112851562500000 : ℚ), (13065270276107/5156250000000 : ℚ)]
            pairLower := ![(16693/21632 : ℚ), (73/128 : ℚ), (415/448 : ℚ)]
            pairUpper := ![(10/11 : ℚ), (95/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(902937702259/1000000000000 : ℚ),(9029377022591/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3409820238329/5000000000000 : ℚ),(6819640476659/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1172170647963/1250000000000 : ℚ),(1875473036741/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1964587202789/2500000000000 : ℚ),(7858348811157/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(620857389691/1250000000000 : ℚ),(4966859117529/10000000000000 : ℚ)⟩, ⟨(2195355234583/10000000000000 : ℚ),(274419404323/1250000000000 : ℚ)⟩, ⟨(4066766408849/5000000000000 : ℚ),(8133532817699/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(386553628633/500000000000 : ℚ),(7731072572661/10000000000000 : ℚ)⟩, ⟨(4566502373337/10000000000000 : ℚ),(2283251186669/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-126172489160379/80000000000000 : ℚ), (-7/4 : ℚ), (-94800586532901/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (205912332353277/80000000000000 : ℚ), (11/4 : ℚ), (171662523209903/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-16774127863948733/15570000000000000 : ℚ), (-7884789409593707/14445000000000000 : ℚ), (-8126421374287/5156250000000 : ℚ)]
            pairSlope := ![(247106239191383/121640625000000 : ℚ), (300497975646103/225703125000000 : ℚ), (13282671374287/5156250000000 : ℚ)]
            pairLower := ![(16693/21632 : ℚ), (73/128 : ℚ), (415/448 : ℚ)]
            pairUpper := ![(10/11 : ℚ), (95/127 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(9012320654311/10000000000000 : ℚ),(1126540081789/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3385735233317/5000000000000 : ℚ),(1354294093327/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(9359651470603/10000000000000 : ℚ),(2339912867651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3901420982043/5000000000000 : ℚ),(7802841964087/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4902907813973/10000000000000 : ℚ),(2451453906987/5000000000000 : ℚ)⟩, ⟨(133410639559/625000000000 : ℚ),(426914046589/2000000000000 : ℚ)⟩, ⟨(4051237758979/5000000000000 : ℚ),(8102475517959/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(153886354483/200000000000 : ℚ),(7694317724151/10000000000000 : ℚ)⟩, ⟨(4500696025433/10000000000000 : ℚ),(2250348012717/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell0111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell011RightLower) (realVector cellLeftUpper) :=
  CertificateTree.sound_checked (tree := cell0111Data) reserveBounds (by decide +kernel)

private theorem cell011Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell01RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 2 cell0110Proof cell0111Proof

private theorem cell01Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell0RightLower) (realVector cellLeftUpper) :=
  covered_rational_split 1 cell010Proof cell011Proof

private theorem cell0Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector cellLeftUpper) :=
  covered_rational_split 3 cell00Proof cell01Proof

private def cell1LeftUpper : Fin 4 → ℚ := Function.update boxUpper 3 (3/4 : ℚ)
private def cell1RightLower : Fin 4 → ℚ := Function.update cellRightLower 3 (3/4 : ℚ)

private def cell10LeftUpper : Fin 4 → ℚ := Function.update cell1LeftUpper 2 (5/16 : ℚ)
private def cell10RightLower : Fin 4 → ℚ := Function.update cellRightLower 2 (5/16 : ℚ)

private def cell100Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-19287320281741/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (48850286264523/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-126536451151714607/462490000000000000 : ℚ), (-3818587585709/10000000000000 : ℚ), (-791550095335531/1035000000000000 : ℚ)]
          pairSlope := ![(645717930739911/722640625000000 : ℚ), (58665235258489/53750000000000 : ℚ), (2667099656891/1617187500000 : ℚ)]
          pairLower := ![(61/152 : ℚ), (43/92 : ℚ), (853/1280 : ℚ)]
          pairUpper := ![(6595/10368 : ℚ), (129/184 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1418185314833/5000000000000 : ℚ),(2836370629667/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2261587327061/5000000000000 : ℚ),(4523174654123/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(106248517767/1250000000000 : ℚ),(849988142137/10000000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(1671342552311/5000000000000 : ℚ),(3342685104623/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2947837169881/10000000000000 : ℚ),(1473918584941/5000000000000 : ℚ)⟩, ⟨(3833399621919/10000000000000 : ℚ),(23958747637/62500000000 : ℚ)⟩, ⟨(6009784761513/10000000000000 : ℚ),(3004892380757/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-38793324248571/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (19442943545069/16000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4502743908015361/16517500000000000 : ℚ), (-1913626794699/5000000000000 : ℚ), (-1606165914526237/2070000000000000 : ℚ)]
          pairSlope := ![(455070332478987/516171875000000 : ℚ), (7276804653023/6718750000000 : ℚ), (2677845172891/1617187500000 : ℚ)]
          pairLower := ![(61/152 : ℚ), (43/92 : ℚ), (853/1280 : ℚ)]
          pairUpper := ![(6595/10368 : ℚ), (129/184 : ℚ), (53/64 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2770951732039/10000000000000 : ℚ),(69273793301/250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4418850805697/10000000000000 : ℚ),(2209425402849/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(812058243571/10000000000000 : ℚ),(203014560893/2500000000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(3275536318597/10000000000000 : ℚ),(1637768159299/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(1440951905201/5000000000000 : ℚ),(2881903810403/10000000000000 : ℚ)⟩, ⟨(30127470997/80000000000 : ℚ),(1882966937313/5000000000000 : ℚ)⟩, ⟨(186043171609/312500000000 : ℚ),(5953381491489/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-159687024257489/200000000000000 : ℚ), (-17/10 : ℚ), (-120045420461413/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (67107871206423/40000000000000 : ℚ), (27/10 : ℚ), (280360757698281/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-22742625522941/59101562500000 : ℚ), (-3818587585709/10000000000000 : ℚ), (-10206620423481841/10415000000000000 : ℚ)]
          pairSlope := ![(51796593704421/47281250000000 : ℚ), (58665235258489/53750000000000 : ℚ), (3905478994473/2034179687500 : ℚ)]
          pairLower := ![(143/304 : ℚ), (43/92 : ℚ), (3839/5120 : ℚ)]
          pairUpper := ![(1211/1728 : ℚ), (129/184 : ℚ), (85/96 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2348338592021/5000000000000 : ℚ),(4696677184043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(882686915157/2500000000000 : ℚ),(3530747660629/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1553422944593/2500000000000 : ℚ),(6213691778373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5191865883301/10000000000000 : ℚ),(2595932941651/5000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1305114531987/10000000000000 : ℚ),(326278632997/2500000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(4595788224963/10000000000000 : ℚ),(1148947056241/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(239332187807/625000000000 : ℚ),(3829315004913/10000000000000 : ℚ)⟩, ⟨(3833399621919/10000000000000 : ℚ),(23958747637/62500000000 : ℚ)⟩, ⟨(1439888177589/2000000000000 : ℚ),(3599720443973/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-64839670141299/80000000000000 : ℚ), (-7/4 : ℚ), (-48486616196463/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (134801410939723/80000000000000 : ℚ), (11/4 : ℚ), (112040053303959/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3647485081537409/9456250000000000 : ℚ), (-1913626794699/5000000000000 : ℚ), (-2080365464312733/2083000000000000 : ℚ)]
          pairSlope := ![(642540384434997/591015625000000 : ℚ), (7276804653023/6718750000000 : ℚ), (39385054482/20341796875 : ℚ)]
          pairLower := ![(143/304 : ℚ), (43/92 : ℚ), (3839/5120 : ℚ)]
          pairUpper := ![(1211/1728 : ℚ), (129/184 : ℚ), (85/96 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(4631405010091/10000000000000 : ℚ),(1157851252523/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3463329728317/10000000000000 : ℚ),(1731664864159/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(191479276903/312500000000 : ℚ),(6127336860897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2546364847817/5000000000000 : ℚ),(1018545939127/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1256816136639/10000000000000 : ℚ),(3927550427/31250000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(4530096105689/10000000000000 : ℚ),(453009610569/1000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3761846875177/10000000000000 : ℚ),(1880923437589/5000000000000 : ℚ)⟩, ⟨(30127470997/80000000000 : ℚ),(1882966937313/5000000000000 : ℚ)⟩, ⟨(7155766404489/10000000000000 : ℚ),(715576640449/1000000000000 : ℚ)⟩] }
      )
    )
    (.split 3 (5/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-109913428462293/200000000000000 : ℚ), (-17/10 : ℚ), (-3499483413123/8000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (53043925119993/40000000000000 : ℚ), (27/10 : ℚ), (229723315500663/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-7026968389570473/24290000000000000 : ℚ), (-2176143289872849/8110000000000000 : ℚ), (-3118035428239517/4570000000000000 : ℚ)]
          pairSlope := ![(87555556884917/94882812500000 : ℚ), (90428025591189/101375000000000 : ℚ), (2748833494543/1785156250000 : ℚ)]
          pairLower := ![(271/656 : ℚ), (31/80 : ℚ), (201/320 : ℚ)]
          pairUpper := ![(165/256 : ℚ), (101/156 : ℚ), (413/512 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(808186973987/2500000000000 : ℚ),(3232747895949/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2573149568471/10000000000000 : ℚ),(321643696059/1250000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(4911474548147/10000000000000 : ℚ),(1227868637037/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2127067736117/5000000000000 : ℚ),(850827094447/2000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(91912952917/1000000000000 : ℚ),(919129529171/10000000000000 : ℚ)⟩, ⟨(773274356909/10000000000000 : ℚ),(77327435691/1000000000000 : ℚ)⟩, ⟨(284920969581/1000000000000 : ℚ),(2849209695811/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3054630916607/10000000000000 : ℚ),(5966076009/19531250000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(5598043190353/10000000000000 : ℚ),(2799021595177/5000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-44321849059261/80000000000000 : ℚ), (-7/4 : ℚ), (-35129806079953/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (105816300933321/80000000000000 : ℚ), (11/4 : ℚ), (91267610940627/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-3504059687321383/12145000000000000 : ℚ), (-2168079629333819/8110000000000000 : ℚ), (-3157061440072801/4570000000000000 : ℚ)]
          pairSlope := ![(86464519445749/94882812500000 : ℚ), (89231345309223/101375000000000 : ℚ), (1377246548801/892578125000 : ℚ)]
          pairLower := ![(271/656 : ℚ), (31/80 : ℚ), (201/320 : ℚ)]
          pairUpper := ![(165/256 : ℚ), (101/156 : ℚ), (413/512 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(1582923180687/5000000000000 : ℚ),(25326770891/80000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(627317965713/2500000000000 : ℚ),(2509271862853/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(961966372121/2000000000000 : ℚ),(2404915930303/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1037131942507/2500000000000 : ℚ),(4148527770029/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(879386899721/10000000000000 : ℚ),(439693449861/5000000000000 : ℚ)⟩, ⟨(737474815353/10000000000000 : ℚ),(368737407677/5000000000000 : ℚ)⟩, ⟨(1391863742747/5000000000000 : ℚ),(556745497099/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(298827761791/1000000000000 : ℚ),(2988277617911/10000000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(692277572887/1250000000000 : ℚ),(5538220583097/10000000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-159687024257489/200000000000000 : ℚ), (-17/10 : ℚ), (-112631178725167/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (67107871206423/40000000000000 : ℚ), (27/10 : ℚ), (269329974324993/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-1210509200623903/2962500000000000 : ℚ), (-2176143289872849/8110000000000000 : ℚ), (-436804020016243/480000000000000 : ℚ)]
          pairSlope := ![(105044040038107/92578125000000 : ℚ), (90428025591189/101375000000000 : ℚ), (688332302009/375000000000 : ℚ)]
          pairLower := ![(1273/2624 : ℚ), (31/80 : ℚ), (923/1280 : ℚ)]
          pairUpper := ![(91/128 : ℚ), (101/156 : ℚ), (223/256 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(2348338592021/5000000000000 : ℚ),(4696677184043/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3312681727209/10000000000000 : ℚ),(331268172721/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1553422944593/2500000000000 : ℚ),(6213691778373/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4987592117129/10000000000000 : ℚ),(498759211713/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1418516353497/10000000000000 : ℚ),(709258176749/5000000000000 : ℚ)⟩, ⟨(773274356909/10000000000000 : ℚ),(77327435691/1000000000000 : ℚ)⟩, ⟨(2067986403521/5000000000000 : ℚ),(4135972807043/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(995141527631/2500000000000 : ℚ),(159222644421/400000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(3444651007539/5000000000000 : ℚ),(6889302015079/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-64839670141299/80000000000000 : ℚ), (-7/4 : ℚ), (-45438311754287/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (134801410939723/80000000000000 : ℚ), (11/4 : ℚ), (107504848079409/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-161953730043193/395000000000000 : ℚ), (-2168079629333819/8110000000000000 : ℚ), (-355654607545987/384000000000000 : ℚ)]
          pairSlope := ![(3478315214327/3085937500000 : ℚ), (89231345309223/101375000000000 : ℚ), (2773025220061/1500000000000 : ℚ)]
          pairLower := ![(1273/2624 : ℚ), (31/80 : ℚ), (923/1280 : ℚ)]
          pairUpper := ![(91/128 : ℚ), (101/156 : ℚ), (223/256 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(4631405010091/10000000000000 : ℚ),(1157851252523/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3245593696733/10000000000000 : ℚ),(1622796848367/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(191479276903/312500000000 : ℚ),(6127336860897/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4886584003609/10000000000000 : ℚ),(488658400361/1000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1368130660021/10000000000000 : ℚ),(684065330011/5000000000000 : ℚ)⟩, ⟨(737474815353/10000000000000 : ℚ),(368737407677/5000000000000 : ℚ)⟩, ⟨(2034451146839/5000000000000 : ℚ),(4068902293679/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(3913239353431/10000000000000 : ℚ),(489154919179/1250000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(6841927513739/10000000000000 : ℚ),(342096375687/500000000000 : ℚ)⟩] }
      )
    )
  )
private theorem cell100Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell10LeftUpper) :=
  CertificateTree.sound_checked (tree := cell100Data) reserveBounds (by decide +kernel)

private def cell101Data : CertificateTree :=
  (.split 1 (7/8 : ℚ)
    (.split 0 (3/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-142599842337307/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (312461708837949/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-42674418734769917/84395000000000000 : ℚ), (-1836863851320271/3130000000000000 : ℚ), (-4084758071093907/4160000000000000 : ℚ)]
            pairSlope := ![(13539228917031/10549375000000 : ℚ), (354254849795077/254312500000000 : ℚ), (3131650579411/1625000000000 : ℚ)]
            pairLower := ![(437/800 : ℚ), (52/85 : ℚ), (1889/2560 : ℚ)]
            pairUpper := ![(2563/3456 : ℚ), (273/368 : ℚ), (461/512 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4194113009919/10000000000000 : ℚ),(3276650789/7812500000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5786327941443/10000000000000 : ℚ),(1446581985361/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1954145581213/10000000000000 : ℚ),(977072790607/5000000000000 : ℚ)⟩, ⟨(331656063271/1250000000000 : ℚ),(2653248506169/10000000000000 : ℚ)⟩, ⟨(2200636867083/5000000000000 : ℚ),(4401273734167/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2230705097739/5000000000000 : ℚ),(4461410195479/10000000000000 : ℚ)⟩, ⟨(2232646886831/5000000000000 : ℚ),(4465293773663/10000000000000 : ℚ)⟩, ⟨(7532924313577/10000000000000 : ℚ),(3766462156789/5000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-57780330041977/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (125267260200379/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17190810151193167/33758000000000000 : ℚ), (-1854404147098157/3130000000000000 : ℚ), (-4163316750215739/4160000000000000 : ℚ)]
            pairSlope := ![(8435051622153/6593359375000 : ℚ), (707814838195407/508625000000000 : ℚ), (3158618616923/1625000000000 : ℚ)]
            pairLower := ![(437/800 : ℚ), (52/85 : ℚ), (1889/2560 : ℚ)]
            pairUpper := ![(2563/3456 : ℚ), (273/368 : ℚ), (461/512 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(257947901973/625000000000 : ℚ),(4127166431569/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(711745796593/1250000000000 : ℚ),(1138793274549/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(947974143261/5000000000000 : ℚ),(1895948286523/10000000000000 : ℚ)⟩, ⟨(1294425779349/5000000000000 : ℚ),(2588851558699/10000000000000 : ℚ)⟩, ⟨(4334888983537/10000000000000 : ℚ),(2167444491769/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2197611420617/5000000000000 : ℚ),(879044568247/2000000000000 : ℚ)⟩, ⟨(175964787483/400000000000 : ℚ),(1099779921769/2500000000000 : ℚ)⟩, ⟨(374675380023/500000000000 : ℚ),(7493507600461/10000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-33002603952031/40000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (68508552743559/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-47193088880184327/75290000000000000 : ℚ), (-1625047709545031/2305000000000000 : ℚ), (-74190230537173523/69305000000000000 : ℚ)]
            pairSlope := ![(8588145421323/5882031250000 : ℚ), (719187285095511/461000000000000 : ℚ), (54960186585161/27072265625000 : ℚ)]
            pairLower := ![(973/1600 : ℚ), (113/170 : ℚ), (3961/5120 : ℚ)]
            pairUpper := ![(169/216 : ℚ), (18/23 : ℚ), (557/608 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4853324110591/10000000000000 : ℚ),(18958297307/39062500000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1585846128323/2500000000000 : ℚ),(6343384513293/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(326355343993/1250000000000 : ℚ),(522168550389/2000000000000 : ℚ)⟩, ⟨(829926664899/2500000000000 : ℚ),(3319706659597/10000000000000 : ℚ)⟩, ⟨(2500427025087/5000000000000 : ℚ),(200034162007/400000000000 : ℚ)⟩]
            upperPowers := ![⟨(322217402021/625000000000 : ℚ),(5155478432337/10000000000000 : ℚ)⟩, ⟨(5159060329917/10000000000000 : ℚ),(2579530164959/5000000000000 : ℚ)⟩, ⟨(7893495449393/10000000000000 : ℚ),(3946747724697/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-67042969729607/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (137698633772513/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-23854525298321247/37645000000000000 : ℚ), (-658419535199159/922000000000000 : ℚ), (-37866668034900567/34652500000000000 : ℚ)]
            pairSlope := ![(17184806877789/11764062500000 : ℚ), (72085236893707/46100000000000 : ℚ), (27758098671749/13536132812500 : ℚ)]
            pairLower := ![(973/1600 : ℚ), (113/170 : ℚ), (3961/5120 : ℚ)]
            pairUpper := ![(169/216 : ℚ), (18/23 : ℚ), (557/608 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4788783552113/10000000000000 : ℚ),(2394391776057/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6259028807841/10000000000000 : ℚ),(3129514403921/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(509343014257/2000000000000 : ℚ),(1273357535643/5000000000000 : ℚ)⟩, ⟨(1626301977667/5000000000000 : ℚ),(650520791067/2000000000000 : ℚ)⟩, ⟨(4937088632709/10000000000000 : ℚ),(493708863271/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5092612386513/10000000000000 : ℚ),(2546306193257/5000000000000 : ℚ)⟩, ⟨(637027019013/1250000000000 : ℚ),(1019243230421/2000000000000 : ℚ)⟩, ⟨(7858993756051/10000000000000 : ℚ),(1964748439013/2500000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-133332130708617/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (299517050386179/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-29400781763748913/63037500000000000 : ℚ), (-2968437987591409/5755000000000000 : ℚ), (-23191933416435983/23510000000000000 : ℚ)]
            pairSlope := ![(1201715544769523/984960937500000 : ℚ), (73944558395239/57550000000000 : ℚ), (44367522813939/22958984375000 : ℚ)]
            pairLower := ![(161/304 : ℚ), (107/184 : ℚ), (3599/4864 : ℚ)]
            pairUpper := ![(15031/20864 : ℚ), (139/196 : ℚ), (173/192 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1960766628067/5000000000000 : ℚ),(784306651227/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1386653011047/2500000000000 : ℚ),(5546612044189/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(359501896023/2000000000000 : ℚ),(449377370029/2500000000000 : ℚ)⟩, ⟨(1156906022703/5000000000000 : ℚ),(2313812045407/10000000000000 : ℚ)⟩, ⟨(2217064670321/5000000000000 : ℚ),(4434129340643/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4125663586869/10000000000000 : ℚ),(412566358687/1000000000000 : ℚ)⟩, ⟨(3954108371831/10000000000000 : ℚ),(494263546479/1250000000000 : ℚ)⟩, ⟨(150952794271/200000000000 : ℚ),(7547639713551/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-10791587571469/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (119928355021387/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-354782347476335509/756450000000000000 : ℚ), (-2989667824120819/5755000000000000 : ℚ), (-23639882996548779/23510000000000000 : ℚ)]
            pairSlope := ![(3588326512733891/2954882812500000 : ℚ), (460608100847923/359687500000000 : ℚ), (44753076796089/22958984375000 : ℚ)]
            pairLower := ![(161/304 : ℚ), (107/184 : ℚ), (3599/4864 : ℚ)]
            pairUpper := ![(15031/20864 : ℚ), (139/196 : ℚ), (173/192 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(192706920919/500000000000 : ℚ),(3854138418381/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(170352777019/312500000000 : ℚ),(5451288864609/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(870640385579/5000000000000 : ℚ),(1741280771159/10000000000000 : ℚ)⟩, ⟨(2251937719689/10000000000000 : ℚ),(225193771969/1000000000000 : ℚ)⟩, ⟨(2183925279523/5000000000000 : ℚ),(4367850559047/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1014643168691/2500000000000 : ℚ),(811714534953/2000000000000 : ℚ)⟩, ⟨(777349816057/2000000000000 : ℚ),(1943374540143/5000000000000 : ℚ)⟩, ⟨(3754208675877/5000000000000 : ℚ),(1501683470351/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-156304884104331/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (331047071326521/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-873647267966899/1485000000000000 : ℚ), (-534871431818199/840400000000000 : ℚ), (-1165934368502271/1085000000000000 : ℚ)]
            pairSlope := ![(32555445886277/23203125000000 : ℚ), (1921332416731469/1313125000000000 : ℚ), (4311995391681/2119140625000 : ℚ)]
            pairLower := ![(19/32 : ℚ), (235/368 : ℚ), (397/512 : ℚ)]
            pairUpper := ![(997/1304 : ℚ), (37/49 : ℚ), (11/12 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(919440494731/2000000000000 : ℚ),(574650309207/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6130501320861/10000000000000 : ℚ),(3065250660431/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2447539903781/10000000000000 : ℚ),(1223769951891/5000000000000 : ℚ)⟩, ⟨(2979161985729/10000000000000 : ℚ),(297916198573/1000000000000 : ℚ)⟩, ⟨(1006318529023/2000000000000 : ℚ),(1257898161279/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(4844259846329/10000000000000 : ℚ),(484425984633/1000000000000 : ℚ)⟩, ⟨(1170995557819/2500000000000 : ℚ),(4683982231277/10000000000000 : ℚ)⟩, ⟨(7906256239569/10000000000000 : ℚ),(790625623957/1000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-63441223420607/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (132943942329649/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1764329606289179/2970000000000000 : ℚ), (-13519067463642853/21010000000000000 : ℚ), (-2380531071102883/2170000000000000 : ℚ)]
            pairSlope := ![(130134037422761/92812500000000 : ℚ), (1922162529246141/1313125000000000 : ℚ), (69694445481/33906250000 : ℚ)]
            pairLower := ![(19/32 : ℚ), (235/368 : ℚ), (397/512 : ℚ)]
            pairUpper := ![(997/1304 : ℚ), (37/49 : ℚ), (11/12 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4531515958613/10000000000000 : ℚ),(2265757979307/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6042906469529/10000000000000 : ℚ),(604290646953/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2384569376239/10000000000000 : ℚ),(29807117203/125000000000 : ℚ)⟩, ⟨(2913098166691/10000000000000 : ℚ),(728274541673/2500000000000 : ℚ)⟩, ⟨(198719960533/400000000000 : ℚ),(2483999506663/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(119491858987/250000000000 : ℚ),(4779674359481/10000000000000 : ℚ)⟩, ⟨(2309327490287/5000000000000 : ℚ),(184746199223/400000000000 : ℚ)⟩, ⟨(78719342417/100000000000 : ℚ),(7871934241701/10000000000000 : ℚ)⟩] }
        )
      )
    )
    (.split 0 (3/16 : ℚ)
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-134149183686271/200000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (300671381392551/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-29407185517713369/56036875000000000 : ℚ), (-219519775317083/480000000000000 : ℚ), (-1399117180691837/1535000000000000 : ℚ)]
            pairSlope := ![(1149697778404241/875576171875000 : ℚ), (4787829585643/4000000000000 : ℚ), (221071690479/119921875000 : ℚ)]
            pairLower := ![(2895/5216 : ℚ), (13/24 : ℚ), (453/640 : ℚ)]
            pairUpper := ![(2113/2816 : ℚ), (217/312 : ℚ), (909/1024 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(789112845213/2000000000000 : ℚ),(1972782113033/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2783994272153/5000000000000 : ℚ),(5567988544307/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2040044591663/10000000000000 : ℚ),(127502786979/625000000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(3933500554057/10000000000000 : ℚ),(1966750277029/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4604902993011/10000000000000 : ℚ),(1151225748253/2500000000000 : ℚ)⟩, ⟨(3751663495673/10000000000000 : ℚ),(1875831747837/5000000000000 : ℚ)⟩, ⟨(3624787955621/5000000000000 : ℚ),(7249575911243/10000000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-54294731793061/80000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (120404176889843/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-118542634324583953/224147500000000000 : ℚ), (-44125352995163/96000000000000 : ℚ), (-113932445664367/122800000000000 : ℚ)]
            pairSlope := ![(1146794114713379/875576171875000 : ℚ), (952454789611/800000000000 : ℚ), (1670202577517/899414062500 : ℚ)]
            pairLower := ![(2895/5216 : ℚ), (13/24 : ℚ), (453/640 : ℚ)]
            pairUpper := ![(2113/2816 : ℚ), (217/312 : ℚ), (909/1024 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1939097564037/5000000000000 : ℚ),(155127805123/400000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1368229282839/2500000000000 : ℚ),(5472917131357/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1980866510611/10000000000000 : ℚ),(495216627653/2500000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(386611819437/1000000000000 : ℚ),(3866118194371/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4539247134623/10000000000000 : ℚ),(141851472957/312500000000 : ℚ)⟩, ⟨(3684165527169/10000000000000 : ℚ),(368416552717/1000000000000 : ℚ)⟩, ⟨(1801630837351/2500000000000 : ℚ),(1441304669881/2000000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-157075502805747/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (332073777326193/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-2014417622001829/3121093750000000 : ℚ), (-694967263511/1200000000000 : ℚ), (-6438607330835783/6395000000000000 : ℚ)]
            pairSlope := ![(4640216417664861/3121093750000000 : ℚ), (25069817420219/18125000000000 : ℚ), (19550536971653/9992187500000 : ℚ)]
            pairLower := ![(6423/10432 : ℚ), (29/48 : ℚ), (957/1280 : ℚ)]
            pairUpper := ![(139/176 : ℚ), (29/39 : ℚ), (1101/1216 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4619867729579/10000000000000 : ℚ),(230993386479/500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6149514394929/10000000000000 : ℚ),(614951439493/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1349801579879/5000000000000 : ℚ),(2699603159759/10000000000000 : ℚ)⟩, ⟨(2565211944147/10000000000000 : ℚ),(641302986037/2500000000000 : ℚ)⟩, ⟨(1140079988311/2500000000000 : ℚ),(912063990649/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1057513093487/2000000000000 : ℚ),(1321891366859/2500000000000 : ℚ)⟩, ⟨(449365943801/1000000000000 : ℚ),(4493659438011/10000000000000 : ℚ)⟩, ⟨(1529449368701/2000000000000 : ℚ),(3823623421753/5000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-63759809846667/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (26673679888867/16000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13040172646889571/19975000000000000 : ℚ), (-8768191675727/15000000000000 : ℚ), (-2626147849342753/2558000000000000 : ℚ)]
            pairSlope := ![(116124098114409/78027343750000 : ℚ), (6260136964783/4531250000000 : ℚ), (9863736612123/4996093750000 : ℚ)]
            pairLower := ![(6423/10432 : ℚ), (29/48 : ℚ), (957/1280 : ℚ)]
            pairUpper := ![(139/176 : ℚ), (29/39 : ℚ), (1101/1216 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4554272131903/10000000000000 : ℚ),(71160502061/156250000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3031099987371/5000000000000 : ℚ),(6062199974743/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(526985226817/2000000000000 : ℚ),(1317463067043/5000000000000 : ℚ)⟩, ⟨(100055526769/400000000000 : ℚ),(1250694084613/5000000000000 : ℚ)⟩, ⟨(2247244968291/5000000000000 : ℚ),(4494489936583/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1045107248521/2000000000000 : ℚ),(2612768121303/5000000000000 : ℚ)⟩, ⟨(4427584158389/10000000000000 : ℚ),(442758415839/1000000000000 : ℚ)⟩, ⟨(1902338532471/2500000000000 : ℚ),(1521870825977/2000000000000 : ℚ)⟩] }
        )
      )
      (.split 2 (13/32 : ℚ)
        (.cell
          { offset := ![(-21451523651371/200000000000000 : ℚ), (-161925015011197/200000000000000 : ℚ), (-17/10 : ℚ), (-25164861258683/40000000000000 : ℚ)]
            slope := ![(94803664627917/200000000000000 : ℚ), (338492576366901/200000000000000 : ℚ), (27/10 : ℚ), (57756862751733/40000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1676857643667361/3450000000000000 : ℚ), (-322189006241659/794000000000000 : ℚ), (-15899763932779363/17330000000000000 : ℚ)]
            pairSlope := ![(67465387885049/53906250000000 : ℚ), (27539140362921/24812500000000 : ℚ), (62638750027693/33847656250000 : ℚ)]
            pairLower := ![(707/1312 : ℚ), (83/160 : ℚ), (27/38 : ℚ)]
            pairUpper := ![(257/352 : ℚ), (113/170 : ℚ), (455/512 : ℚ)]
            anchorPowers := ![⟨(126185433243/2000000000000 : ℚ),(78865895777/1250000000000 : ℚ)⟩, ⟨(148828138797/312500000000 : ℚ),(952500088301/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3700714890981/10000000000000 : ℚ),(1850357445491/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(351124683807/2000000000000 : ℚ),(438905854759/2500000000000 : ℚ)⟩, ⟨(6268381043831/10000000000000 : ℚ),(783547630479/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5347857662197/10000000000000 : ℚ),(2673928831099/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(470924267923/2500000000000 : ℚ),(1883697071693/10000000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(496794141087/1250000000000 : ℚ),(3974353128697/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1069286909919/2500000000000 : ℚ),(4277147639677/10000000000000 : ℚ)⟩, ⟨(829926664899/2500000000000 : ℚ),(3319706659597/10000000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩] }
          { offset := ![(-8392370649961/80000000000000 : ℚ), (-65765336505957/80000000000000 : ℚ), (-7/4 : ℚ), (-10172997748583/16000000000000 : ℚ)]
            slope := ![(7339414829263/16000000000000 : ℚ), (136022906794511/80000000000000 : ℚ), (11/4 : ℚ), (115506868491069/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-13500002530063577/27600000000000000 : ℚ), (-1615477157931989/3970000000000000 : ℚ), (-1618615491848249/1733000000000000 : ℚ)]
            pairSlope := ![(1075205804659811/862500000000000 : ℚ), (27331269789491/24812500000000 : ℚ), (31552614261861/16923828125000 : ℚ)]
            pairLower := ![(707/1312 : ℚ), (83/160 : ℚ), (27/38 : ℚ)]
            pairUpper := ![(257/352 : ℚ), (113/170 : ℚ), (455/512 : ℚ)]
            anchorPowers := ![⟨(74931880803/1250000000000 : ℚ),(23978201857/400000000000 : ℚ)⟩, ⟨(2348762018069/5000000000000 : ℚ),(4697524036139/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(726642696327/2000000000000 : ℚ),(908303370409/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(3257907861/19531250000 : ℚ),(1668048824833/10000000000000 : ℚ)⟩, ⟨(24731437599/40000000000 : ℚ),(6182859399751/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5250312204139/10000000000000 : ℚ),(262515610207/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(456588901029/2500000000000 : ℚ),(1826355604117/10000000000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(3907018437901/10000000000000 : ℚ),(1953509218951/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(4210403951477/10000000000000 : ℚ),(2105201975739/5000000000000 : ℚ)⟩, ⟨(1626301977667/5000000000000 : ℚ),(650520791067/2000000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-40111377951451/200000000000000 : ℚ), (-182959484233619/200000000000000 : ℚ), (-17/10 : ℚ), (-149195898000883/200000000000000 : ℚ)]
            slope := ![(140593227383439/200000000000000 : ℚ), (73109753144811/40000000000000 : ℚ), (27/10 : ℚ), (321485483877561/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14993077419197119/24675000000000000 : ℚ), (-3825971873829267/7250000000000000 : ℚ), (-2530637015127/2500000000000 : ℚ)]
            pairSlope := ![(551895194621441/385546875000000 : ℚ), (29549740819791/22656250000000 : ℚ), (613398719021/312500000000 : ℚ)]
            pairLower := ![(1579/2624 : ℚ), (187/320 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(17/22 : ℚ), (61/85 : ℚ), (29/32 : ℚ)]
            anchorPowers := ![⟨(235949282067/2000000000000 : ℚ),(36867075323/312500000000 : ℚ)⟩, ⟨(5381161300987/10000000000000 : ℚ),(1345290325247/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4388114647083/10000000000000 : ℚ),(1097028661771/2500000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1301789142439/5000000000000 : ℚ),(2603578284879/10000000000000 : ℚ)⟩, ⟨(3384710793741/5000000000000 : ℚ),(6769421587483/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5953434886621/10000000000000 : ℚ),(2976717443311/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2537636475351/10000000000000 : ℚ),(317204559419/1250000000000 : ℚ)⟩, ⟨(2344592633753/10000000000000 : ℚ),(1172296316877/5000000000000 : ℚ)⟩, ⟨(919804239199/2000000000000 : ℚ),(1149755298999/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(4985065276333/10000000000000 : ℚ),(2492532638167/5000000000000 : ℚ)⟩, ⟨(510351585247/1250000000000 : ℚ),(4082812681977/10000000000000 : ℚ)⟩, ⟨(76660147911/100000000000 : ℚ),(7666014791101/10000000000000 : ℚ)⟩] }
          { offset := ![(-15875506913599/80000000000000 : ℚ), (-74476673108513/80000000000000 : ℚ), (-7/4 : ℚ), (-60503642227403/80000000000000 : ℚ)]
            slope := ![(55055945158423/80000000000000 : ℚ), (147228017882429/80000000000000 : ℚ), (11/4 : ℚ), (128992900046461/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-30296372624516071/49350000000000000 : ℚ), (-3855027023664809/7250000000000000 : ℚ), (-51614093186403/50000000000000 : ℚ)]
            pairSlope := ![(1103691444721349/771093750000000 : ℚ), (3683025374429/2832031250000 : ℚ), (1547516722621/781250000000 : ℚ)]
            pairLower := ![(1579/2624 : ℚ), (187/320 : ℚ), (3/4 : ℚ)]
            pairUpper := ![(17/22 : ℚ), (61/85 : ℚ), (29/32 : ℚ)]
            anchorPowers := ![⟨(1133964779541/10000000000000 : ℚ),(566982389771/5000000000000 : ℚ)⟩, ⟨(1329940591223/2500000000000 : ℚ),(5319762364893/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4321688730527/10000000000000 : ℚ),(135052772829/312500000000 : ℚ)⟩]
            anchorSlopes := ![⟨(1251271480873/5000000000000 : ℚ),(2502542961747/10000000000000 : ℚ)⟩, ⟨(6692182631019/10000000000000 : ℚ),(334609131551/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(234532545539/400000000000 : ℚ),(1465828409619/2500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(494800715259/2000000000000 : ℚ),(309250447037/1250000000000 : ℚ)⟩, ⟨(228245370549/1000000000000 : ℚ),(2282453705491/10000000000000 : ℚ)⟩, ⟨(113333547497/250000000000 : ℚ),(4533341899881/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(2460606494047/5000000000000 : ℚ),(984242597619/2000000000000 : ℚ)⟩, ⟨(2007821058493/5000000000000 : ℚ),(4015642116987/10000000000000 : ℚ)⟩, ⟨(3814187672561/5000000000000 : ℚ),(7628375345123/10000000000000 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell101Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell10RightLower) (realVector cell1LeftUpper) :=
  CertificateTree.sound_checked (tree := cell101Data) reserveBounds (by decide +kernel)

private theorem cell10Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector cell1LeftUpper) :=
  covered_rational_split 2 cell100Proof cell101Proof

private def cell11LeftUpper : Fin 4 → ℚ := Function.update boxUpper 1 (7/8 : ℚ)
private def cell11RightLower : Fin 4 → ℚ := Function.update cell1RightLower 1 (7/8 : ℚ)

private def cell110Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 0 (3/16 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-169985578845253/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (349006212545319/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-21074311590372571/33566000000000000 : ℚ), (-30032791623781/71000000000000 : ℚ), (-44444509859/33359375000 : ℚ)]
          pairSlope := ![(311553529760871/209787500000000 : ℚ), (438916121868833/381625000000000 : ℚ), (77803884859/33359375000 : ℚ)]
          pairLower := ![(457/800 : ℚ), (43/85 : ℚ), (2133/2560 : ℚ)]
          pairUpper := ![(269/324 : ℚ), (129/184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1249893962097/2500000000000 : ℚ),(4999575848389/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3231539005049/5000000000000 : ℚ),(6463078010099/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2205112622823/10000000000000 : ℚ),(275639077853/1250000000000 : ℚ)⟩, ⟨(1588304369393/10000000000000 : ℚ),(794152184697/5000000000000 : ℚ)⟩, ⟨(6109805757049/10000000000000 : ℚ),(122196115141/200000000000 : ℚ)⟩]
          upperPowers := ![⟨(3025726248207/5000000000000 : ℚ),(1210290499283/2000000000000 : ℚ)⟩, ⟨(3833399621919/10000000000000 : ℚ),(23958747637/62500000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-13820249418113/16000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (140374029572887/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-13321611424967349/20978750000000000 : ℚ), (-150740875831557/355000000000000 : ℚ), (-455543431899/333593750000 : ℚ)]
          pairSlope := ![(155973263661027/104893750000000 : ℚ), (109032085879299/95406250000000 : ℚ), (789137181899/333593750000 : ℚ)]
          pairLower := ![(457/800 : ℚ), (43/85 : ℚ), (2133/2560 : ℚ)]
          pairUpper := ![(269/324 : ℚ), (129/184 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(493580336361/1000000000000 : ℚ),(4935803363611/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3190318853929/5000000000000 : ℚ),(6380637707859/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2144233545041/10000000000000 : ℚ),(1072116772521/5000000000000 : ℚ)⟩, ⟨(1535098357913/10000000000000 : ℚ),(767549178957/5000000000000 : ℚ)⟩, ⟨(756789261313/1250000000000 : ℚ),(1210862818101/2000000000000 : ℚ)⟩]
          upperPowers := ![⟨(47963401923/80000000000 : ℚ),(749428155047/1250000000000 : ℚ)⟩, ⟨(30127470997/80000000000 : ℚ),(1882966937313/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-257622242580649/200000000000000 : ℚ), (-17/10 : ℚ), (-30767446131091/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (453446636291577/200000000000000 : ℚ), (27/10 : ℚ), (65549338801731/40000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-17616642904693061/31970000000000000 : ℚ), (-3118383666696811/8830000000000000 : ℚ), (-20990248200487/15722656250000 : ℚ)]
          pairSlope := ![(10962998299386209/7992500000000000 : ℚ), (1136906215376211/1103750000000000 : ℚ), (36712904450487/15722656250000 : ℚ)]
          pairLower := ![(41/76 : ℚ), (43/92 : ℚ), (4059/4864 : ℚ)]
          pairUpper := ![(130/163 : ℚ), (65/98 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(3788562390891/5000000000000 : ℚ),(7577124781783/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4524624431041/10000000000000 : ℚ),(2262312215521/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(335886397253/400000000000 : ℚ),(4198579965663/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3034691611191/5000000000000 : ℚ),(6069383222383/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(1889381740869/10000000000000 : ℚ),(188938174087/1000000000000 : ℚ)⟩, ⟨(80171076211/625000000000 : ℚ),(1282737219377/10000000000000 : ℚ)⟩, ⟨(6135483742053/10000000000000 : ℚ),(3067741871027/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2714629246183/5000000000000 : ℚ),(5429258492367/10000000000000 : ℚ)⟩, ⟨(1650158507981/5000000000000 : ℚ),(3300317015963/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-105536108415973/80000000000000 : ℚ), (-7/4 : ℚ), (-62421251353311/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (7351630953601/3200000000000 : ℚ), (11/4 : ℚ), (131579775011047/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-142206327647749/255760000000000 : ℚ), (-3120203854883267/8830000000000000 : ℚ), (-1870882490251/1367187500000 : ℚ)]
          pairSlope := ![(5475845713385559/3996250000000000 : ℚ), (2252178875654421/2207500000000000 : ℚ), (3238069990251/1367187500000 : ℚ)]
          pairLower := ![(41/76 : ℚ), (43/92 : ℚ), (4059/4864 : ℚ)]
          pairUpper := ![(130/163 : ℚ), (65/98 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(3769146729141/5000000000000 : ℚ),(7538293458283/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4458660810949/10000000000000 : ℚ),(89173216219/200000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(8354126083637/10000000000000 : ℚ),(4177063041819/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2990449432069/5000000000000 : ℚ),(5980898864139/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(91598472527/500000000000 : ℚ),(1831969450541/10000000000000 : ℚ)⟩, ⟨(1234871386617/10000000000000 : ℚ),(617435693309/5000000000000 : ℚ)⟩, ⟨(380014441527/625000000000 : ℚ),(6080231064433/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2684097645317/5000000000000 : ℚ),(1073639058127/2000000000000 : ℚ)⟩, ⟨(161662774107/500000000000 : ℚ),(3233255482141/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (3/16 : ℚ)
      (.split 1 (13/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-205021407708249/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (392714473908267/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-26254769991133/32215625000000 : ℚ), (-224345453630071/335000000000000 : ℚ), (-880025736067/617675781250 : ℚ)]
            pairSlope := ![(4449342251989/2577250000000 : ℚ), (761250118141121/502500000000000 : ℚ), (1497701517317/617675781250 : ℚ)]
            pairLower := ![(1061/1600 : ℚ), (39/61 : ℚ), (1795/2048 : ℚ)]
            pairUpper := ![(27/31 : ℚ), (18/23 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3015020701591/5000000000000 : ℚ),(6030041403183/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(181812256439/250000000000 : ℚ),(7272490257561/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(824608091531/2500000000000 : ℚ),(26387458929/80000000000 : ℚ)⟩, ⟨(2988710741489/10000000000000 : ℚ),(298871074149/1000000000000 : ℚ)⟩, ⟨(1400919393073/2000000000000 : ℚ),(3502298482683/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6886611601599/10000000000000 : ℚ),(4304132251/6250000000 : ℚ)⟩, ⟨(5159060329917/10000000000000 : ℚ),(2579530164959/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-83633483629581/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (158503072878447/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-505046930076111/610000000000000 : ℚ), (-454093967737139/670000000000000 : ℚ), (-451520104954/308837890625 : ℚ)]
            pairSlope := ![(8272393989/4765625000 : ℚ), (3049571724724667/2010000000000000 : ℚ), (760357995579/308837890625 : ℚ)]
            pairLower := ![(1061/1600 : ℚ), (39/61 : ℚ), (1795/2048 : ℚ)]
            pairUpper := ![(27/31 : ℚ), (18/23 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2986910129627/5000000000000 : ℚ),(1194764051851/2000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3602342565419/5000000000000 : ℚ),(7204685130839/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(807843736517/2500000000000 : ℚ),(3231374946069/10000000000000 : ℚ)⟩, ⟨(584521673083/2000000000000 : ℚ),(365326045677/1250000000000 : ℚ)⟩, ⟨(6958568017683/10000000000000 : ℚ),(1739642004421/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1709801532737/2500000000000 : ℚ),(6839206130949/10000000000000 : ℚ)⟩, ⟨(637027019013/1250000000000 : ℚ),(1019243230421/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-40670680506237/40000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (390699745484733/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-1396610782924924937/1675855000000000000 : ℚ), (-6120058618231/10000000000000 : ℚ), (-16781201621/11914062500 : ℚ)]
            pairSlope := ![(45825662198569239/26185234375000000 : ℚ), (28681965599/20000000000 : ℚ), (28695264121/11914062500 : ℚ)]
            pairLower := ![(13421/20032 : ℚ), (52/85 : ℚ), (4449/5120 : ℚ)]
            pairUpper := ![(71/81 : ℚ), (13/17 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2990491213693/5000000000000 : ℚ),(5980982427387/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7235180471939/10000000000000 : ℚ),(361759023597/500000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3391279034811/10000000000000 : ℚ),(847819758703/2500000000000 : ℚ)⟩, ⟨(331656063271/1250000000000 : ℚ),(2653248506169/10000000000000 : ℚ)⟩, ⟨(6843520946689/10000000000000 : ℚ),(684352094669/1000000000000 : ℚ)⟩]
            upperPowers := ![⟨(7006288082937/10000000000000 : ℚ),(3503144041469/5000000000000 : ℚ)⟩, ⟨(1211643821817/2500000000000 : ℚ),(4846575287269/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-82940513531117/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (157666057190499/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-1419416997482205679/1675855000000000000 : ℚ), (-6183747195521/10000000000000 : ℚ), (-1893830976793/1310546875000 : ℚ)]
            pairSlope := ![(92189510302645071/52370468750000000 : ℚ), (7456708941087/5200000000000 : ℚ), (3204377851793/1310546875000 : ℚ)]
            pairLower := ![(13421/20032 : ℚ), (52/85 : ℚ), (4449/5120 : ℚ)]
            pairUpper := ![(71/81 : ℚ), (13/17 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2962161197539/5000000000000 : ℚ),(5924322395079/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1791659740801/2500000000000 : ℚ),(1433327792641/2000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1662021194159/5000000000000 : ℚ),(3324042388319/10000000000000 : ℚ)⟩, ⟨(1294425779349/5000000000000 : ℚ),(2588851558699/10000000000000 : ℚ)⟩, ⟨(3397811074103/5000000000000 : ℚ),(6795622148207/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(278411165501/400000000000 : ℚ),(3480139568763/5000000000000 : ℚ)⟩, ⟨(4782001247253/10000000000000 : ℚ),(2391000623627/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 1 (13/16 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-191026408997421/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (375615605029887/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-14781654508012373/19838000000000000 : ℚ), (-172671799846239/290000000000000 : ℚ), (-33254131389889/23310546875000 : ℚ)]
            pairSlope := ![(2025458829215481/1239875000000000 : ℚ), (51070462645643/36250000000000 : ℚ), (56564678264889/23310546875000 : ℚ)]
            pairLower := ![(97/152 : ℚ), (17/28 : ℚ), (17069/19456 : ℚ)]
            pairUpper := ![(265/313 : ℚ), (37/49 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(140460594851/250000000000 : ℚ),(5618423794041/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(695584453759/1000000000000 : ℚ),(6955844537591/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(1486880272517/5000000000000 : ℚ),(594752109007/2000000000000 : ℚ)⟩, ⟨(1299736775931/5000000000000 : ℚ),(2599473551863/10000000000000 : ℚ)⟩, ⟨(1755727917567/2500000000000 : ℚ),(7022911670269/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(797451283283/1250000000000 : ℚ),(1275922053253/2000000000000 : ℚ)⟩, ⟨(1170995557819/2500000000000 : ℚ),(4683982231277/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-77822604572759/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (151403452701391/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-2141797236846977/2834000000000000 : ℚ), (-174377751778181/290000000000000 : ℚ), (-6824911564151/4662109375000 : ℚ)]
            pairSlope := ![(290469330295161/177125000000000 : ℚ), (51039251907189/36250000000000 : ℚ), (11487020939151/4662109375000 : ℚ)]
            pairLower := ![(97/152 : ℚ), (17/28 : ℚ), (17069/19456 : ℚ)]
            pairUpper := ![(265/313 : ℚ), (37/49 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5558757469481/10000000000000 : ℚ),(2779378734741/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(688197512279/1000000000000 : ℚ),(6881975122791/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(181732424149/625000000000 : ℚ),(581543757277/2000000000000 : ℚ)⟩, ⟨(633855052213/2500000000000 : ℚ),(2535420208853/10000000000000 : ℚ)⟩, ⟨(3488549876427/5000000000000 : ℚ),(1395419950571/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(3163364447897/5000000000000 : ℚ),(1265345779159/2000000000000 : ℚ)⟩, ⟨(2309327490287/5000000000000 : ℚ),(184746199223/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-276090551921447/200000000000000 : ℚ), (-17/10 : ℚ), (-189549017379423/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (473650507540503/200000000000000 : ℚ), (27/10 : ℚ), (373783903256601/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-326345976573142467/427287500000000000 : ℚ), (-9549233556521863/17530000000000000 : ℚ), (-17427248162429/12353515625000 : ℚ)]
            pairSlope := ![(11072266368301491/6676367187500000 : ℚ), (1462256820835363/1095625000000000 : ℚ), (29780763787429/12353515625000 : ℚ)]
            pairLower := ![(3263/5056 : ℚ), (107/184 : ℚ), (8463/9728 : ℚ)]
            pairUpper := ![(139/163 : ℚ), (45/61 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(8120310350629/10000000000000 : ℚ),(812031035063/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5574971099393/10000000000000 : ℚ),(2787485549697/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(4385652847597/5000000000000 : ℚ),(1754261139039/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6921924134381/10000000000000 : ℚ),(3460962067191/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(613079816371/2000000000000 : ℚ),(23948430327/78125000000 : ℚ)⟩, ⟨(1156906022703/5000000000000 : ℚ),(2313812045407/10000000000000 : ℚ)⟩, ⟨(6865182759217/10000000000000 : ℚ),(3432591379609/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6504792222587/10000000000000 : ℚ),(1626198055647/2500000000000 : ℚ)⟩, ⟨(274892727253/625000000000 : ℚ),(4398283636049/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-113246837430227/80000000000000 : ℚ), (-7/4 : ℚ), (-77209625383909/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (192226096566273/80000000000000 : ℚ), (11/4 : ℚ), (150643467999409/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-165575002777515343/213643750000000000 : ℚ), (-9628198233178863/17530000000000000 : ℚ), (-7151974714981/4941406250000 : ℚ)]
            pairSlope := ![(11119893739304963/6676367187500000 : ℚ), (2918172301713037/2191250000000000 : ℚ), (12093380964981/4941406250000 : ℚ)]
            pairLower := ![(3263/5056 : ℚ), (107/184 : ℚ), (8463/9728 : ℚ)]
            pairUpper := ![(139/163 : ℚ), (45/61 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(8089059816443/10000000000000 : ℚ),(2022264954111/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2757486620853/5000000000000 : ℚ),(5514973241707/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8737549843921/10000000000000 : ℚ),(4368774921961/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6847430363609/10000000000000 : ℚ),(684743036361/1000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(2999007303579/10000000000000 : ℚ),(149950365179/500000000000 : ℚ)⟩, ⟨(2251937719689/10000000000000 : ℚ),(225193771969/1000000000000 : ℚ)⟩, ⟨(1704382831251/2500000000000 : ℚ),(1363506265001/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1290638999851/2000000000000 : ℚ),(806649374907/1250000000000 : ℚ)⟩, ⟨(135371545849/312500000000 : ℚ),(4331889467169/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell110Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector cell11LeftUpper) :=
  CertificateTree.sound_checked (tree := cell110Data) reserveBounds (by decide +kernel)

private def cell111Data : CertificateTree :=
  (.split 2 (5/16 : ℚ)
    (.split 3 (7/8 : ℚ)
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-221691939165477/200000000000000 : ℚ), (-17/10 : ℚ), (-28379867823797/40000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (412527845877363/200000000000000 : ℚ), (27/10 : ℚ), (311494391803053/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-12806597677342589/23110000000000000 : ℚ), (-2176143289872849/8110000000000000 : ℚ), (-1833019327038381/1555000000000000 : ℚ)]
          pairSlope := ![(61592612781981/45136718750000 : ℚ), (90428025591189/101375000000000 : ℚ), (2615460579929/1214843750000 : ℚ)]
          pairLower := ![(731/1312 : ℚ), (31/80 : ℚ), (521/640 : ℚ)]
          pairUpper := ![(199/256 : ℚ), (101/156 : ℚ), (479/512 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(1630087787981/2500000000000 : ℚ),(260814046077/400000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2086754987043/5000000000000 : ℚ),(4173509974087/10000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1909851138321/2500000000000 : ℚ),(1527880910657/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5768414663019/10000000000000 : ℚ),(288420733151/500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(515342039469/2500000000000 : ℚ),(2061368157877/10000000000000 : ℚ)⟩, ⟨(773274356909/10000000000000 : ℚ),(77327435691/1000000000000 : ℚ)⟩, ⟨(5738203197733/10000000000000 : ℚ),(2869101598867/5000000000000 : ℚ)⟩]
          upperPowers := ![⟨(2532942927279/5000000000000 : ℚ),(5065885854559/10000000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(4176831888831/5000000000000 : ℚ),(8353663777663/10000000000000 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-90564833842249/80000000000000 : ℚ), (-7/4 : ℚ), (-57491248574071/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (166741138999501/80000000000000 : ℚ), (11/4 : ℚ), (124868070850237/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-12920582840061613/23110000000000000 : ℚ), (-2168079629333819/8110000000000000 : ℚ), (-187438840099321/155500000000000 : ℚ)]
          pairSlope := ![(6151088594977/4513671875000 : ℚ), (89231345309223/101375000000000 : ℚ), (330799906559/151855468750 : ℚ)]
          pairLower := ![(731/1312 : ℚ), (31/80 : ℚ), (521/640 : ℚ)]
          pairUpper := ![(199/256 : ℚ), (101/156 : ℚ), (479/512 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(808614587877/1250000000000 : ℚ),(6468916703017/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(4106517755289/10000000000000 : ℚ),(410651775529/1000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(1515828536359/2000000000000 : ℚ),(1894785670449/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5675821402283/10000000000000 : ℚ),(1418955350571/2500000000000 : ℚ)⟩]
          lowerPowers := ![⟨(500489244509/2500000000000 : ℚ),(2001956978037/10000000000000 : ℚ)⟩, ⟨(737474815353/10000000000000 : ℚ),(368737407677/5000000000000 : ℚ)⟩, ⟨(5679483087347/10000000000000 : ℚ),(1419870771837/2500000000000 : ℚ)⟩]
          upperPowers := ![⟨(625310999997/1250000000000 : ℚ),(5002487999977/10000000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(8325882339819/10000000000000 : ℚ),(416294116991/500000000000 : ℚ)⟩] }
      )
      (.cell
        { offset := ![(-5614856787419/200000000000000 : ℚ), (-297014887059723/200000000000000 : ℚ), (-17/10 : ℚ), (-175546193598311/200000000000000 : ℚ)]
          slope := ![(40766691296583/200000000000000 : ℚ), (495945621296397/200000000000000 : ℚ), (27/10 : ℚ), (356151652294869/200000000000000 : ℚ)]
          radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
          pairOffset := ![(-4098638675321621/5630000000000000 : ℚ), (-2176143289872849/8110000000000000 : ℚ), (-69322066057/46484375000 : ℚ)]
          pairSlope := ![(17725211719829/10996093750000 : ℚ), (90428025591189/101375000000000 : ℚ), (115806441057/46484375000 : ℚ)]
          pairLower := ![(1651/2624 : ℚ), (31/80 : ℚ), (1161/1280 : ℚ)]
          pairUpper := ![(27/32 : ℚ), (101/156 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(165142846687/10000000000000 : ℚ),(5160713959/312500000000 : ℚ)⟩, ⟨(8735731972343/10000000000000 : ℚ),(1091966496543/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(41304986729/80000000000 : ℚ),(2581561670563/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(377469363857/5000000000000 : ℚ),(150987745543/2000000000000 : ℚ)⟩, ⟨(1836835634431/2000000000000 : ℚ),(2296044543039/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6595400968423/10000000000000 : ℚ),(824425121053/1250000000000 : ℚ)⟩]
          lowerPowers := ![⟨(178893587021/625000000000 : ℚ),(2862297392337/10000000000000 : ℚ)⟩, ⟨(773274356909/10000000000000 : ℚ),(77327435691/1000000000000 : ℚ)⟩, ⟨(7683871178859/10000000000000 : ℚ),(384193558943/500000000000 : ℚ)⟩]
          upperPowers := ![⟨(790109411111/1250000000000 : ℚ),(6320875288889/10000000000000 : ℚ)⟩, ⟨(38649270997/125000000000 : ℚ),(3091941679761/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        { offset := ![(-2142817602741/80000000000000 : ℚ), (-121994509817891/80000000000000 : ℚ), (-7/4 : ℚ), (-71404256345503/80000000000000 : ℚ)]
          slope := ![(15393301962379/80000000000000 : ℚ), (201546811174599/80000000000000 : ℚ), (11/4 : ℚ), (143333415335011/80000000000000 : ℚ)]
          radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
          pairOffset := ![(-4155480906758651/5630000000000000 : ℚ), (-2168079629333819/8110000000000000 : ℚ), (-203405571441/132812500000 : ℚ)]
          pairSlope := ![(28459374634117/17593750000000 : ℚ), (89231345309223/101375000000000 : ℚ), (336218071441/132812500000 : ℚ)]
          pairLower := ![(1651/2624 : ℚ), (31/80 : ℚ), (1161/1280 : ℚ)]
          pairUpper := ![(27/32 : ℚ), (101/156 : ℚ), (1 : ℚ)]
          anchorPowers := ![⟨(76529200097/5000000000000 : ℚ),(30611680039/2000000000000 : ℚ)⟩, ⟨(8713893558419/10000000000000 : ℚ),(435694677921/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5100304024677/10000000000000 : ℚ),(2550152012339/5000000000000 : ℚ)⟩]
          anchorSlopes := ![⟨(10932742871/156250000000 : ℚ),(139939108749/2000000000000 : ℚ)⟩, ⟨(4580609344877/5000000000000 : ℚ),(1832243737951/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2606062097/4000000000 : ℚ),(6515155242501/10000000000000 : ℚ)⟩]
          lowerPowers := ![⟨(2796751740567/10000000000000 : ℚ),(349593967571/1250000000000 : ℚ)⟩, ⟨(737474815353/10000000000000 : ℚ),(368737407677/5000000000000 : ℚ)⟩, ⟨(955809187489/1250000000000 : ℚ),(7646473499913/10000000000000 : ℚ)⟩]
          upperPowers := ![⟨(783425897969/1250000000000 : ℚ),(6267407183753/10000000000000 : ℚ)⟩, ⟨(302545802841/1000000000000 : ℚ),(3025458028411/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
      )
    )
    (.split 0 (3/16 : ℚ)
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-247218401162123/200000000000000 : ℚ), (-17/10 : ℚ), (-7436647555839/8000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (441828982244961/200000000000000 : ℚ), (27/10 : ℚ), (369257206773177/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-29433829521359133/37130000000000000 : ℚ), (-316264230900251/630000000000000 : ℚ), (-2578899365526541/2002500000000000 : ℚ)]
            pairSlope := ![(4892106587036713/2900781250000000 : ℚ), (8396273794649/6562500000000 : ℚ), (1777773907877/782226562500 : ℚ)]
            pairLower := ![(7055/10432 : ℚ), (13/24 : ℚ), (1093/1280 : ℚ)]
            pairUpper := ![(295/352 : ℚ), (29/39 : ℚ), (2317/2432 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5468123202821/10000000000000 : ℚ),(2734061601411/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(8182018189721/10000000000000 : ℚ),(4091009094861/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(273523856869/400000000000 : ℚ),(3419048210863/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(695631889391/2000000000000 : ℚ),(869539861739/2500000000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(6528411471123/10000000000000 : ℚ),(1632102867781/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1551651767349/2500000000000 : ℚ),(6206607069397/10000000000000 : ℚ)⟩, ⟨(449365943801/1000000000000 : ℚ),(4493659438011/10000000000000 : ℚ)⟩, ⟨(1754804123583/2000000000000 : ℚ),(2193505154479/2500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-101196847569171/80000000000000 : ℚ), (-7/4 : ℚ), (-75702719366761/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (35789051523357/16000000000000 : ℚ), (11/4 : ℚ), (148765783781813/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-14941162745293167/18565000000000000 : ℚ), (-10615889604569/21000000000000 : ℚ), (-15847891526585501/12015000000000000 : ℚ)]
            pairSlope := ![(196600953008163/116031250000000 : ℚ), (2231720796409/1750000000000 : ℚ), (43238940648061/18773437500000 : ℚ)]
            pairLower := ![(7055/10432 : ℚ), (13/24 : ℚ), (1093/1280 : ℚ)]
            pairUpper := ![(295/352 : ℚ), (29/39 : ℚ), (2317/2432 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(675917137203/1250000000000 : ℚ),(43258696781/80000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8133875346217/10000000000000 : ℚ),(4066937673109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6762081080991/10000000000000 : ℚ),(211315033781/312500000000 : ℚ)⟩]
            lowerPowers := ![⟨(852699420539/2500000000000 : ℚ),(3410797682157/10000000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(1619265405239/2500000000000 : ℚ),(6477061620957/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6152026809431/10000000000000 : ℚ),(769003351179/1250000000000 : ℚ)⟩, ⟨(4427584158389/10000000000000 : ℚ),(442758415839/1000000000000 : ℚ)⟩, ⟨(350111813571/400000000000 : ℚ),(2188198834819/2500000000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-306998818768121/200000000000000 : ℚ), (-17/10 : ℚ), (-216554069994921/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (506377719920043/200000000000000 : ℚ), (27/10 : ℚ), (406482078914523/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-109663925210017927/114330000000000000 : ℚ), (-316264230900251/630000000000000 : ℚ), (-50974457743/33203125000 : ℚ)]
            pairSlope := ![(5082556323311929/2679609375000000 : ℚ), (8396273794649/6562500000000 : ℚ), (84177582743/33203125000 : ℚ)]
            pairLower := ![(15375/20864 : ℚ), (13/24 : ℚ), (2373/2560 : ℚ)]
            pairUpper := ![(39/44 : ℚ), (29/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(902937702259/1000000000000 : ℚ),(9029377022591/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(636923735279/1000000000000 : ℚ),(6369237352791/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1172170647963/1250000000000 : ℚ),(1875473036741/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(235232684557/312500000000 : ℚ),(301097836233/400000000000 : ℚ)⟩]
            lowerPowers := ![⟨(877116703691/2000000000000 : ℚ),(548197939807/1250000000000 : ℚ)⟩, ⟨(955095289059/5000000000000 : ℚ),(1910190578119/10000000000000 : ℚ)⟩, ⟨(8148093179653/10000000000000 : ℚ),(4074046589827/5000000000000 : ℚ)⟩]
            upperPowers := ![⟨(451265601363/625000000000 : ℚ),(7220249621809/10000000000000 : ℚ)⟩, ⟨(449365943801/1000000000000 : ℚ),(4493659438011/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-126172489160379/80000000000000 : ℚ), (-7/4 : ℚ), (-88427522732763/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (205912332353277/80000000000000 : ℚ), (11/4 : ℚ), (164226150702713/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-4655042644250927/4763750000000000 : ℚ), (-10615889604569/21000000000000 : ℚ), (-1152282116283/730468750000 : ℚ)]
            pairSlope := ![(853970849731351/446601562500000 : ℚ), (2231720796409/1750000000000 : ℚ), (1882750866283/730468750000 : ℚ)]
            pairLower := ![(15375/20864 : ℚ), (13/24 : ℚ), (2373/2560 : ℚ)]
            pairUpper := ![(39/44 : ℚ), (29/39 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(9012320654311/10000000000000 : ℚ),(1126540081789/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6316251623767/10000000000000 : ℚ),(789531452971/1250000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(9359651470603/10000000000000 : ℚ),(2339912867651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7464825031941/10000000000000 : ℚ),(3732412515971/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(4319149767693/10000000000000 : ℚ),(2159574883847/5000000000000 : ℚ)⟩, ⟨(926260850497/5000000000000 : ℚ),(370504340199/2000000000000 : ℚ)⟩, ⟨(2029312283429/2500000000000 : ℚ),(8117249133717/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(1435366495467/2000000000000 : ℚ),(897104059667/1250000000000 : ℚ)⟩, ⟨(4427584158389/10000000000000 : ℚ),(442758415839/1000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
      (.split 3 (7/8 : ℚ)
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-247218401162123/200000000000000 : ℚ), (-17/10 : ℚ), (-173882331867423/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (441828982244961/200000000000000 : ℚ), (27/10 : ℚ), (354022479713241/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-8761324813857633/11987500000000000 : ℚ), (-2442922588172779/5410000000000000 : ℚ), (-54881516353479/42500000000000 : ℚ)]
            pairSlope := ![(300482964704593/187304687500000 : ℚ), (40511942743381/33812500000000 : ℚ), (755857159649/332031250000 : ℚ)]
            pairLower := ![(1711/2624 : ℚ), (83/160 : ℚ), (65/76 : ℚ)]
            pairUpper := ![(9/11 : ℚ), (61/85 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(7271129445943/10000000000000 : ℚ),(908891180743/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5114186231393/10000000000000 : ℚ),(2557093115697/5000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(8182018189721/10000000000000 : ℚ),(4091009094861/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(6555971846541/10000000000000 : ℚ),(3277985923271/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3151901833543/10000000000000 : ℚ),(393987729193/1250000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(6556459211811/10000000000000 : ℚ),(1639114802953/2500000000000 : ℚ)⟩]
            upperPowers := ![⟨(1163387842903/2000000000000 : ℚ),(1454234803629/2500000000000 : ℚ)⟩, ⟨(510351585247/1250000000000 : ℚ),(4082812681977/10000000000000 : ℚ)⟩, ⟨(8784248734987/10000000000000 : ℚ),(2196062183747/2500000000000 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-101196847569171/80000000000000 : ℚ), (-7/4 : ℚ), (-70715000256317/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (35789051523357/16000000000000 : ℚ), (11/4 : ℚ), (142451403889311/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-17763464541920949/23975000000000000 : ℚ), (-2455260966789233/5410000000000000 : ℚ), (-314790133982703/238000000000000 : ℚ)]
            pairSlope := ![(9420405239696/5853271484375 : ℚ), (1612116741503/1352500000000 : ℚ), (8579573820891/3718750000000 : ℚ)]
            pairLower := ![(1711/2624 : ℚ), (83/160 : ℚ), (65/76 : ℚ)]
            pairUpper := ![(9/11 : ℚ), (61/85 : ℚ), (61/64 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(7228346254939/10000000000000 : ℚ),(361417312747/500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(2525535723439/5000000000000 : ℚ),(5051071446879/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(8133875346217/10000000000000 : ℚ),(4066937673109/5000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(129501276263/200000000000 : ℚ),(6475063813151/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3085226065249/10000000000000 : ℚ),(12340904261/40000000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(3252702596257/5000000000000 : ℚ),(1301081038503/2000000000000 : ℚ)⟩]
            upperPowers := ![⟨(5758866576737/10000000000000 : ℚ),(2879433288369/5000000000000 : ℚ)⟩, ⟨(2007821058493/5000000000000 : ℚ),(4015642116987/10000000000000 : ℚ)⟩, ⟨(8763187776959/10000000000000 : ℚ),(27384961803/31250000000 : ℚ)⟩] }
        )
        (.cell
          { offset := ![(-29869023654371/200000000000000 : ℚ), (-306998818768121/200000000000000 : ℚ), (-17/10 : ℚ), (-201448853145653/200000000000000 : ℚ)]
            slope := ![(116773015553649/200000000000000 : ℚ), (506377719920043/200000000000000 : ℚ), (27/10 : ℚ), (388391803437249/200000000000000 : ℚ)]
            radius := ![(27/200000000000000 : ℚ), (27/200000000000000 : ℚ), (0 : ℚ), (27/200000000000000 : ℚ)]
            pairOffset := ![(-9828857534671567/11183750000000000 : ℚ), (-2442922588172779/5410000000000000 : ℚ), (-84520397751/55000000000 : ℚ)]
            pairSlope := ![(628045017718547/349492187500000 : ℚ), (40511942743381/33812500000000 : ℚ), (139520397751/55000000000 : ℚ)]
            pairLower := ![(3719/5248 : ℚ), (83/160 : ℚ), (141/152 : ℚ)]
            pairUpper := ![(19/22 : ℚ), (61/85 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(175700139143/2000000000000 : ℚ),(219625173929/2500000000000 : ℚ)⟩, ⟨(902937702259/1000000000000 : ℚ),(9029377022591/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(1481241567247/2500000000000 : ℚ),(5924966268989/10000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(2162463250993/10000000000000 : ℚ),(1081231625497/5000000000000 : ℚ)⟩, ⟨(1172170647963/1250000000000 : ℚ),(1875473036741/2000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(7192440804393/10000000000000 : ℚ),(3596220402197/5000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(3946093309429/10000000000000 : ℚ),(394609330943/1000000000000 : ℚ)⟩, ⟨(1699757226483/10000000000000 : ℚ),(424939306621/2500000000000 : ℚ)⟩, ⟨(8164205292749/10000000000000 : ℚ),(32656821171/40000000000 : ℚ)⟩]
            upperPowers := ![⟨(6731215339223/10000000000000 : ℚ),(841401917403/1250000000000 : ℚ)⟩, ⟨(510351585247/1250000000000 : ℚ),(4082812681977/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
          { offset := ![(-2351471989319/16000000000000 : ℚ), (-126172489160379/80000000000000 : ℚ), (-7/4 : ℚ), (-82149400268471/80000000000000 : ℚ)]
            slope := ![(45479018694461/80000000000000 : ℚ), (205912332353277/80000000000000 : ℚ), (11/4 : ℚ), (156707382406487/80000000000000 : ℚ)]
            radius := ![(11/80000000000000 : ℚ), (11/80000000000000 : ℚ), (0 : ℚ), (11/80000000000000 : ℚ)]
            pairOffset := ![(-19994618522311901/22367500000000000 : ℚ), (-2455260966789233/5410000000000000 : ℚ), (-21711641844669/13750000000000 : ℚ)]
            pairSlope := ![(252860361552689/139796875000000 : ℚ), (1612116741503/1352500000000 : ℚ), (35461641844669/13750000000000 : ℚ)]
            pairLower := ![(3719/5248 : ℚ), (83/160 : ℚ), (141/152 : ℚ)]
            pairUpper := ![(19/22 : ℚ), (61/85 : ℚ), (1 : ℚ)]
            anchorPowers := ![⟨(167962284951/2000000000000 : ℚ),(209952856189/2500000000000 : ℚ)⟩, ⟨(9012320654311/10000000000000 : ℚ),(1126540081789/1250000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(5867814304889/10000000000000 : ℚ),(586781430489/1000000000000 : ℚ)⟩]
            anchorSlopes := ![⟨(82689124899/400000000000 : ℚ),(516807030619/2500000000000 : ℚ)⟩, ⟨(9359651470603/10000000000000 : ℚ),(2339912867651/2500000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩, ⟨(3561531418329/5000000000000 : ℚ),(7123062836659/10000000000000 : ℚ)⟩]
            lowerPowers := ![⟨(969681202183/2500000000000 : ℚ),(3878724808733/10000000000000 : ℚ)⟩, ⟨(1644882203011/10000000000000 : ℚ),(411220550753/2500000000000 : ℚ)⟩, ⟨(508349862353/625000000000 : ℚ),(8133597797649/10000000000000 : ℚ)⟩]
            upperPowers := ![⟨(6682054759427/10000000000000 : ℚ),(1670513689857/2500000000000 : ℚ)⟩, ⟨(2007821058493/5000000000000 : ℚ),(4015642116987/10000000000000 : ℚ)⟩, ⟨(1 : ℚ),(1 : ℚ)⟩] }
        )
      )
    )
  )
private theorem cell111Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell11RightLower) (realVector boxUpper) :=
  CertificateTree.sound_checked (tree := cell111Data) reserveBounds (by decide +kernel)

private theorem cell11Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cell1RightLower) (realVector boxUpper) :=
  covered_rational_split 1 cell110Proof cell111Proof

private theorem cell1Proof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector cellRightLower) (realVector boxUpper) :=
  covered_rational_split 3 cell10Proof cell11Proof

private theorem cellProof : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  covered_rational_split 0 cell0Proof cell1Proof

theorem certified : CoveredBox (floor:ℝ) (reserve:ℝ) (realVector boxLower) (realVector boxUpper) :=
  cellProof

theorem checkedPacket :
    ∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,3/4,1/8,1/2] : Fin 4 → ℝ) i) ((![1/4,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  have hLQ : boxLower = (![0,3/4,1/8,1/2] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hUQ : boxUpper = (![1/4,1,1/2,1] : Fin 4 → ℚ) := by
    funext i
    fin_cases i <;> decide +kernel
  have hL : realVector boxLower = (![0,3/4,1/8,1/2] : Fin 4 → ℝ) := by
    rw [hLQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have hU : realVector boxUpper = (![1/4,1,1/2,1] : Fin 4 → ℝ) := by
    rw [hUQ]
    funext i
    fin_cases i <;> norm_num [realVector]
  have he : (floor:ℝ)=(3/25:ℝ) := by norm_num [floor]
  have hc : (reserve:ℝ)=(13/500:ℝ) := by norm_num [reserve]
  simpa only [CoveredBox,hL,hU,he,hc,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,
    cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using certified


end HlawkaHalfFarEta12CoverPart029
end

open scoped BigOperators

theorem solution :
    (∀ p ∈ Set.Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
      (∀ i, u i ∈ Set.Icc ((![0,1/2,-1/4,0] : Fin 4 → ℝ) i) ((![1/2,1,1/8,1/2] : Fin 4 → ℝ) i)) →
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
      (∀ i, u i ∈ Set.Icc ((![0,3/4,1/8,1/2] : Fin 4 → ℝ) i) ((![1/4,1,1/2,1] : Fin 4 → ℝ) i)) →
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
  exact ⟨HlawkaHalfFarEta12CoverPart023.checkedPacket, HlawkaHalfFarEta12CoverPart029.checkedPacket⟩

#print axioms solution
