-- Prove2me | solution 1 for NullConeGravity.schwarzschild_static_cap_joint_primitive
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T06:35:19.801768+00:00
-- url     : https://prove2.me/submissions/074beeb1-728d-458c-a78d-ac48764cce43

import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Theorems.hex_6e.hex_77.Thm_NullConeGravity_schwarzschild_static_cap_joint_boost
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open GeneralRelativity GeneralRelativity.Schwarzschild MeasureTheory Set
open scoped BigOperators

private theorem positive_exterior_lapse (S : SchwarzschildSpacetime) {r : ℝ}
    (hr : 0 < r) (hext : 2 * S.M < r) : 0 < S.metricFn r := by
  change 0 < 1 - 2 * S.M / r
  exact sub_pos.mpr ((div_lt_one hr).mpr hext)

private theorem exterior_lapse_derivative (S : SchwarzschildSpacetime) {r : ℝ}
    (hr : 0 < r) : HasDerivAt S.metricFn (2 * S.M / r^2) r := by
  have h := (((hasDerivAt_const r (2 * S.M)).div (hasDerivAt_id r) hr.ne')).const_sub (1 : ℝ)
  apply h.congr_deriv
  simp [neg_div]

private theorem fixed_mass_primitive_derivative (S : SchwarzschildSpacetime) {r : ℝ}
    (hr : 0 < r) (hext : 2 * S.M < r) :
    HasDerivAt
      (fun x => x^2 / 2 * Real.log (S.metricFn x) - S.M * x -
        2 * S.M^2 * Real.log (x - 2 * S.M))
      (r * Real.log (S.metricFn r)) r := by
  have hf := positive_exterior_lapse S hr hext
  have hgap : 0 < r - 2 * S.M := sub_pos.mpr hext
  have hratio : S.metricFn r = (r - 2 * S.M) / r := by
    change 1 - 2 * S.M / r = _
    field_simp [hr.ne']
  have hfirst := (((hasDerivAt_id r).pow 2).div_const 2).mul
    ((exterior_lapse_derivative S hr).log hf.ne')
  have hsecond := (hasDerivAt_id r).const_mul S.M
  have hthird := (((hasDerivAt_id r).sub_const (2 * S.M)).log hgap.ne').const_mul (2 * S.M^2)
  apply ((hfirst.sub hsecond).sub hthird).congr_deriv
  simp [hratio]
  field_simp [hr.ne', hgap.ne']
  ring

private theorem log_boost_at_radius (S : SchwarzschildSpacetime) (T θ φ r : ℝ)
    (hM : 0 ≤ S.M) (hext : 2 * S.M < r) (hθ : Real.sin θ ≠ 0) :
    let loc : Fin 4 → ℝ := ![T, r, θ, φ]
    let K : Fin 4 → ℝ := ![(S.metricFn r)⁻¹, 1, 0, 0]
    let n : Fin 4 → ℝ := ![(Real.sqrt (S.metricFn r))⁻¹, 0, 0, 0]
    Real.log (-(∑ i, ∑ j, S.toCoordinateMetric.g loc i j * n i * K j)) =
      -(Real.log (S.metricFn r)) / 2 := by
  have hr : 0 < r := by linarith
  have hhalf : (1 / 2 : ℝ) * (2 * r) = r := by ring
  have hstart : 2 * r * (1 / 2 : ℝ) - r = 0 := by ring
  have cap := NullConeGravity.schwarzschild_static_cap_joint_boost
    S (2 * r) (1 / 2) T θ φ hM (by positivity) (by norm_num) (by norm_num)
    (by rwa [hhalf]) hθ
  have hmem : (1 / 2 : ℝ) ∈ Icc (1 / 2) 1 := by constructor <;> norm_num
  have h := (cap (1 / 2) hmem).2.2.2.2.2
  simpa only [hhalf, hstart, add_zero, add_sub_cancel_right] using h

/-- At fixed mass the actual round cap-joint coefficient of Eq. (A.18) is the
derivative of the scaled Schwarzschild primitive, with its oriented integral
given by the difference between the two exterior endpoint values. -/
theorem solution (S : SchwarzschildSpacetime) (T θ φ G orientation a b : ℝ)
    (hM : 0 ≤ S.M) (hθ : Real.sin θ ≠ 0) (hG : 0 < G)
    (ha : 2 * S.M < a) (hb : 2 * S.M < b) :
    let f := S.metricFn
    let loc := fun r : ℝ => ![T, r, θ, φ]
    let K := fun r : ℝ => ![(f r)⁻¹, 1, 0, 0]
    let n := fun r : ℝ => ![(Real.sqrt (f r))⁻¹, 0, 0, 0]
    let logBoost := fun r : ℝ =>
      Real.log (-(∑ i, ∑ j, S.toCoordinateMetric.g (loc r) i j * n r i * K r j))
    let charge := fun r : ℝ => r^2 / (2 * G)
    let joint := fun r : ℝ => -orientation * logBoost r * deriv charge r
    let F := fun r : ℝ => r^2 / 2 * Real.log (f r) - S.M * r -
      2 * S.M^2 * Real.log (r - 2 * S.M)
    let primitive := fun r : ℝ => orientation / (2 * G) * F r
    (∀ r > 2 * S.M, HasDerivAt charge (r / G) r ∧
      HasDerivAt F (r * Real.log (f r)) r ∧ HasDerivAt primitive (joint r) r) ∧
    (∫ r in a..b, joint r) = orientation / (2 * G) * (F b - F a) := by
  intro f loc K n logBoost charge joint F primitive
  have hpos (r : ℝ) (hext : 2 * S.M < r) : 0 < r := by linarith
  have hcharge (r : ℝ) : HasDerivAt charge (r / G) r := by
    apply (((hasDerivAt_id r).pow 2).div_const (2 * G)).congr_deriv
    simp
    field_simp [hG.ne']
  have hjoint (r : ℝ) (hext : 2 * S.M < r) :
      joint r = orientation / (2 * G) * (r * Real.log (f r)) := by
    have hboost : logBoost r = -(Real.log (f r)) / 2 :=
      log_boost_at_radius S T θ φ r hM hext hθ
    change -orientation * logBoost r * deriv charge r = _
    rw [hboost, (hcharge r).deriv]
    ring
  have hF (r : ℝ) (hext : 2 * S.M < r) : HasDerivAt F (r * Real.log (f r)) r :=
    fixed_mass_primitive_derivative S (hpos r hext) hext
  have hprimitive (r : ℝ) (hext : 2 * S.M < r) : HasDerivAt primitive (joint r) r := by
    rw [hjoint r hext]
    exact (hF r hext).const_mul (orientation / (2 * G))
  have outside (r : ℝ) (hr : r ∈ uIcc a b) : 2 * S.M < r :=
    (lt_min ha hb).trans_le hr.1
  have hcontF : ContinuousOn f (uIcc a b) := fun r hr =>
    (exterior_lapse_derivative S (hpos r (outside r hr))).continuousAt.continuousWithinAt
  have hcontLog : ContinuousOn (fun r => Real.log (f r)) (uIcc a b) :=
    hcontF.log (fun r hr => (positive_exterior_lapse S (hpos r (outside r hr)) (outside r hr)).ne')
  have hcont : ContinuousOn joint (uIcc a b) :=
    (continuousOn_const.mul (continuous_id.continuousOn.mul hcontLog)).congr
      (fun r hr => hjoint r (outside r hr))
  refine ⟨fun r hext => ⟨hcharge r, hF r hext, hprimitive r hext⟩, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hprimitive r (outside r hr)) hcont.intervalIntegrable]
  exact (mul_sub _ _ _).symm

#print axioms solution
