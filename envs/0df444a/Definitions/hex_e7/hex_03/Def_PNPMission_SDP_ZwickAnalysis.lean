-- Prove2me | Definitions.hex_e7.hex_03.Def_PNPMission_SDP_ZwickAnalysis
-- name    : PNPMission_SDP_ZwickAnalysis
-- status  : Definition
-- author  : @Frank Vega
-- created : 2026-12-03T13:07:56.194848+00:00
-- url     : https://prove2.me/theorems/e7030816-d37e-5aa5-aa60-2ec3123a04d1
-- title:
--   SDP solver work: Zwick Analysis
-- statement:
--   Part of the formalization toward `PNPMission.bhpz_sdp_solver` (solving the basic semidefinite relaxation of MAX NAE-3SAT): a module of definitions together with their proved supporting lemmas, uploaded unchanged from the mission's Lean code (`Theorems/Lemmas/ZwickAnalysis.lean`).
--
--   - Rational enclosures of sine and cosine at one angle.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/prove2me/mission_goal/Theorems/Lemmas/ZwickAnalysis.lean; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Definitions.hex_77.hex_a4.Def_PNPMission_SDP_ZwickCore
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
open Set Real
namespace PNPMission.Zwick

/-- Rational enclosures of sine and cosine at one angle. -/
def SC (q sl su cl cu : ℝ) : Prop :=
  sl ≤ sin q ∧ sin q ≤ su ∧ cl ≤ cos q ∧ cos q ≤ cu

theorem sc_start (q : ℝ) (hq : 0 ≤ q) :
    SC q (q-q^3/6) q (1-q^2/2) 1 := by
  exact ⟨sin_ge_sub_cube hq, sin_le hq, one_sub_sq_div_two_le_cos, cos_le_one q⟩

theorem sc_double (q sl su cl cu sl' su' cl' cu' : ℝ)
    (h : SC q sl su cl cu) (hsl : 0 ≤ sl) (hcl : 0 ≤ cl)
    (hl : sl' ≤ 2*sl*cl) (hu : 2*su*cu ≤ su')
    (hcl' : cl' ≤ 2*cl^2-1) (hcu' : 2*cu^2-1 ≤ cu') :
    SC (2*q) sl' su' cl' cu' := by
  rcases h with ⟨hs0,hs1,hc0,hc1⟩
  have hs : 0 ≤ sin q := hsl.trans hs0
  have hc : 0 ≤ cos q := hcl.trans hc0
  have hm0 := mul_le_mul hs0 hc0 hcl hs
  have hm1 := mul_le_mul hs1 hc1 hc (hs.trans hs1)
  have hsq0 := mul_self_le_mul_self hcl hc0
  have hsq1 := mul_self_le_mul_self hc hc1
  dsimp [SC]
  rw [sin_two_mul, cos_two_mul]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith [sin_sq_add_cos_sq q]

/-- The tangent to sine is an upper support on [0,Real.pi]. -/
theorem sin_tangent (q y : ℝ) (hq : q ∈ Icc 0 Real.pi) (hy : y ∈ Icc 0 Real.pi) :
    sin y ≤ sin q + cos q * (y-q) := by
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  rcases lt_trichotomy q y with h | h | h
  · have hh := hconc.slope_le_of_hasDerivAt hq hy h (hasDerivAt_sin q)
    rw [slope_def_field] at hh
    have := (div_le_iff₀ (sub_pos.mpr h)).mp hh
    linarith
  · subst y
    simp
  · have hh := hconc.le_slope_of_hasDerivAt hy hq h (hasDerivAt_sin q)
    rw [slope_def_field] at hh
    have := (le_div_iff₀ (sub_pos.mpr h)).mp hh
    linarith

theorem arcsin_convex : ConvexOn ℝ (Icc 0 1) arcsin := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : arcsin x ∈ Icc 0 Real.pi :=
    ⟨arcsin_nonneg.mpr hx.1, (arcsin_le_pi_div_two x).trans (by linarith [pi_pos])⟩
  have hy' : arcsin y ∈ Icc 0 Real.pi :=
    ⟨arcsin_nonneg.mpr hy.1, (arcsin_le_pi_div_two y).trans (by linarith [pi_pos])⟩
  have hh := strictConcaveOn_sin_Icc.concaveOn.2 hx' hy' ha hb hab
  simp only [smul_eq_mul, sin_arcsin (by linarith [hx.1] : -1 ≤ x) hx.2,
    sin_arcsin (by linarith [hy.1] : -1 ≤ y) hy.2] at hh
  have hz0 : 0 ≤ a*arcsin x+b*arcsin y :=
    add_nonneg (mul_nonneg ha (arcsin_nonneg.mpr hx.1)) (mul_nonneg hb (arcsin_nonneg.mpr hy.1))
  have hz1 : a*arcsin x+b*arcsin y ≤ Real.pi/2 := by
    nlinarith [mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two x) ha,
      mul_le_mul_of_nonneg_left (arcsin_le_pi_div_two y) hb]
  have hh' := monotone_arcsin hh
  rw [arcsin_sin (by linarith [pi_pos]) hz1] at hh'
  simpa only [smul_eq_mul] using hh'

/-- Concavity reduces a nonnegative scalar interval to its endpoints. -/
theorem scalar_pos_concave (k : ℝ) :
    ConcaveOn ℝ (Icc 0 1) (fun x => k*x-arcsin ((979/1000:ℝ)*x)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h := arcsin_convex.2
    (show (979/1000:ℝ)*x ∈ Icc 0 1 by constructor <;> nlinarith [hx.1,hx.2])
    (show (979/1000:ℝ)*y ∈ Icc 0 1 by constructor <;> nlinarith [hy.1,hy.2]) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  have heq : (979/1000:ℝ)*(a*x+b*y) = a*((979/1000:ℝ)*x)+b*((979/1000:ℝ)*y) := by ring
  rw [heq]
  nlinarith

/-- Tangent lower bound for arcsine using enclosed trigonometric values. -/
theorem arcsin_tangent_lower (t q su cl cu : ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hq : q ∈ Icc 0 Real.pi)
    (hs : sin q ≤ su) (hcl : 0 < cl) (hc0 : cl ≤ cos q)
    (hc1 : cos q ≤ cu) (hsu : 0 ≤ su) :
    q + ((979/1000:ℝ)*t)/cu-su/cl ≤ arcsin ((979/1000:ℝ)*t) := by
  have hp : 0 < cos q := hcl.trans_le hc0
  have hcu : 0 < cu := hp.trans_le hc1
  have hz0 : -1 ≤ (979/1000:ℝ)*t := by nlinarith
  have hz1 : (979/1000:ℝ)*t ≤ 1 := by nlinarith
  have hy : arcsin ((979/1000:ℝ)*t) ∈ Icc 0 Real.pi :=
    ⟨arcsin_nonneg.mpr (by positivity), (arcsin_le_pi_div_two _).trans (by linarith [pi_pos])⟩
  have htan := sin_tangent q _ hq hy
  rw [sin_arcsin hz0 hz1] at htan
  have ha : ((979/1000:ℝ)*t)/cu ≤ ((979/1000:ℝ)*t)/cos q :=
    div_le_div_of_nonneg_left (by positivity) hp hc1
  have hb : sin q/cos q ≤ su/cl := by
    calc
      sin q/cos q ≤ su/cos q := (div_le_div_iff_of_pos_right hp).mpr hs
      _ ≤ su/cl := div_le_div_of_nonneg_left hsu hcl hc0
  have hd : (((979/1000:ℝ)*t)-sin q)/cos q ≤ arcsin ((979/1000:ℝ)*t)-q :=
    (div_le_iff₀ hp).mpr (by nlinarith)
  rw [sub_div] at hd
  linarith

theorem affine_interval_lower (A B l u L t : ℝ) (ht0 : l ≤ t) (ht1 : t ≤ u)
    (hl : L ≤ A*l+B) (hu : L ≤ A*u+B) : L ≤ A*t+B := by
  by_cases h : 0 ≤ A
  · nlinarith
  · nlinarith

def dualScalar (lam x : ℝ) : ℝ :=
  ((4543/5000:ℝ)*Real.pi/2-lam)*x-arcsin ((979/1000:ℝ)*x)

theorem scalar_negative_lower (l u lam q su cl cu L x : ℝ)
    (hl : -1 ≤ l) (hu : u ≤ 0) (hx0 : l ≤ x) (hx1 : x ≤ u)
    (hq : q ∈ Icc 0 Real.pi) (hs : sin q ≤ su)
    (hcl : 0 < cl) (hc0 : cl ≤ cos q) (hc1 : cos q ≤ cu) (hsu : 0 ≤ su)
    (hL0 : L ≤ ((979/1000:ℝ)/cu-((4543/5000:ℝ)*(3141593/1000000)/2-lam))*(-u)+q-su/cl)
    (hL1 : L ≤ ((979/1000:ℝ)/cu-((4543/5000:ℝ)*(3141593/1000000)/2-lam))*(-l)+q-su/cl) :
    L ≤ dualScalar lam x := by
  have ht : 0 ≤ -x := by linarith
  have ht1 : -x ≤ 1 := by linarith
  have ha := arcsin_tangent_lower (-x) q su cl cu ht ht1 hq hs hcl hc0 hc1 hsu
  have hb := affine_interval_lower
    ((979/1000:ℝ)/cu-((4543/5000:ℝ)*(3141593/1000000)/2-lam))
    (q-su/cl) (-u) (-l) L (-x) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hkp : ((4543/5000:ℝ)*Real.pi/2-lam) ≤
      ((4543/5000:ℝ)*(3141593/1000000)/2-lam) := by
    linarith [Real.pi_lt_d6]
  have hm := mul_le_mul_of_nonneg_right hkp ht
  rw [mul_neg, arcsin_neg] at ha
  dsimp [dualScalar]
  have heq : -((979/1000:ℝ)*x)/cu = ((979/1000:ℝ)/cu)*(-x) := by ring
  rw [heq] at ha
  nlinarith

theorem scalar_positive_lower (l u lam L x : ℝ)
    (hl : 0 ≤ l) (hu : u ≤ 1) (hx0 : l ≤ x) (hx1 : x ≤ u)
    (hL0 : L ≤ dualScalar lam l) (hL1 : L ≤ dualScalar lam u) :
    L ≤ dualScalar lam x := by
  have h := (scalar_pos_concave ((4543/5000:ℝ)*Real.pi/2-lam)).min_le_of_mem_Icc
    (show l ∈ Icc 0 1 by constructor <;> linarith)
    (show u ∈ Icc 0 1 by constructor <;> linarith)
    (show x ∈ Icc l u from ⟨hx0,hx1⟩)
  exact (le_min hL0 hL1).trans h

end PNPMission.Zwick


