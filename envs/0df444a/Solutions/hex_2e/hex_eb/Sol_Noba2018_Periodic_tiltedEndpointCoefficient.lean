-- Prove2me | solution 1 for Noba2018.Periodic.tiltedEndpointCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:56.807568+00:00
-- url     : https://prove2.me/submissions/45d3801e-009e-4507-83f2-0af056cce549

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
import Theorems.hex_db.hex_b8.Thm_Noba2018_Periodic_tiltedEndpointBalance

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Identify the coefficient of the increasing exponential after integrating
the fixed-window derivative by parts. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hθ : 0 < phi L (q+r)) (hRoot : L.ψ (phi L (q+r)) = q+r)
    (hWc : ContinuousOn W (Ici 0))
    (hW : ∀ u > 0, HasDerivAt W (deriv W u) u)
    (hDpos : ∀ u > 0, 0 ≤ deriv W u) :
    let θ := phi L (q+r)
    let C := θ*g L q r W b
    IntervalIntegrable (deriv W) volume 0 b ∧
    θ-r*W 0-r*(∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*deriv W u) =
      Real.exp (-θ*b)*C/θ := by
  dsimp only
  let θ := phi L (q+r)
  let C := θ*g L q r W b
  let I := ∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*W u
  let J := ∫ u in (0 : ℝ)..b, Real.exp (-θ*u)*deriv W u
  obtain ⟨hI,hPart⟩ := tiltedEndpointBalance W (deriv W) θ b hb hWc hW hDpos
  have hExp : Real.exp (-θ*b)*Real.exp (θ*b) = 1 := by rw [← Real.exp_add]; simp
  have hh : (∫ u in (0 : ℝ)..b, Real.exp (θ*(b-u))*W u) = Real.exp (θ*b)*I := by
    unfold I
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    change Real.exp (θ*(b-u))*W u = Real.exp (θ*b)*(Real.exp (-θ*u)*W u)
    rw [← mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hZ : Ztilt L q r W b = Real.exp (θ*b)*(1-r*I) := by
    unfold Ztilt AvramDividend.Penalty2015.exponentialScale
    rw [if_neg (not_lt.mpr hb),hRoot]
    change Real.exp (θ*b)+(q-(q+r))*(∫ u in (0 : ℝ)..b,Real.exp (θ*(b-u))*W u) = _
    rw [hh]
    ring
  refine ⟨hI,?_⟩
  change θ-r*W 0-r*J = Real.exp (-θ*b)*C/θ
  change W 0+J = Real.exp (-θ*b)*W b+θ*I at hPart
  have hG : g L q r W b = θ*(Real.exp (θ*b)*(1-r*I))-r*W b := by unfold g; rw [hZ]
  have hC : Real.exp (-θ*b)*C/θ = Real.exp (-θ*b)*g L q r W b := by
    unfold C
    have hn : θ ≠ 0 := hθ.ne'
    field_simp [hn]
  rw [hC,hG]
  rw [show Real.exp (-θ*b)*(θ*(Real.exp (θ*b)*(1-r*I))-r*W b) =
      θ*(Real.exp (-θ*b)*Real.exp (θ*b))*(1-r*I)-r*(Real.exp (-θ*b)*W b) by ring,hExp]
  linear_combination -r*hPart

#print axioms solution
