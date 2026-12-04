-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P11.teleportation_explicitParameters
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:53:00.300963+00:00
-- url     : https://prove2.me/submissions/435a60bd-3242-4a36-a3c5-933612e070e1

import Definitions.hex_70.hex_13.Def_QAlgorithms_Papers_Independent_Intake100_P11
set_option maxHeartbeats 1200000
noncomputable section

open scoped Matrix BigOperators

open QAlgorithms.Papers.Independent.Intake100.P11

/-- PDF pp.7--8, Eq.(14): cotangent chart on its actual domain.
Printed p.8 asserts zero denominators can be avoided by theta0. Changed: guard
all chart denominators and sines; c=0,d=-1 makes D identically zero, so this
chart is not all-target. Full universality is separately stated. This source
qualification requires independent moderation. -/
theorem solution
    (A : Mat2) (hA : IsOneModeSymplectic A) (theta0 theta1 : ℝ)
    (hSin0 : Real.sin theta0 ≠ 0) (hSin1 : Real.sin theta1 ≠ 0)
    (hCos : 0 < Real.cos (theta0 - theta1))
    (hD : 2 * A 1 0 - (1 + A 1 1) * cotAngle theta0 ≠ 0)
    (hE : A 1 0 - A 1 1 * cotAngle theta0 ≠ 0)
    (hCot : cotAngle theta1 =
      (1 - A 1 1) / (2 * A 1 0 - (1 + A 1 1) * cotAngle theta0)) :
    let kappa3 := A 1 0 - (1 + A 1 1) * cotAngle theta0
    let kappa4 := (1 - A 0 0 + A 0 1 * cotAngle theta0) /
      (A 1 0 - A 1 1 * cotAngle theta0)
    elementary kappa4 * elementary kappa3 *
      teleportationMatrix (theta0 + theta1) (theta0 - theta1) = A := by
  let t := cotAngle theta0
  let c := A 1 0
  let d := A 1 1
  change 2*c-(1+d)*t ≠ 0 at hD
  change c-d*t ≠ 0 at hE
  have h0 : Real.cos theta0 = t * Real.sin theta0 := by
    dsimp [t, cotAngle]
    field_simp [hSin0]
  let s := cotAngle theta1
  have hs : s * (2*c-(1+d)*t) = 1-d := (eq_div_iff hD).mp hCot
  have h1 : Real.cos theta1 = s * Real.sin theta1 := by
    dsimp [s, cotAngle]
    field_simp [hSin1]
  have hT : teleportationMatrix (theta0+theta1) (theta0-theta1) =
      !![(t-c)/(c-d*t), (1-d)/(c-d*t);
          -t*(2*c-(1+d)*t)/(c-d*t), (t-c)/(c-d*t)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [teleportationMatrix] <;>
      apply (div_eq_div_iff (ne_of_gt hCos) hE).2 <;>
      rw [Real.cos_sub] <;>
      simp only [Real.cos_add, Real.sin_add, Real.sin_sub, h0, h1] <;>
      grind +ring
  have algebra (a b c d t : ℝ) (ha : a*d-b*c=1) (he : c-d*t ≠ 0) :
      elementary ((1-a+b*t)/(c-d*t)) * elementary (c-(1+d)*t) *
        (!![(t-c)/(c-d*t), (1-d)/(c-d*t); -t*(2*c-(1+d)*t)/(c-d*t), (t-c)/(c-d*t)] : Mat2) = !![a,b;c,d] := by
    simp only [div_eq_mul_inv]
    have hz := mul_inv_cancel₀ he
    generalize (c-d*t)⁻¹ = z at hz ⊢
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [elementary, Matrix.mul_apply, Fin.sum_univ_two] <;> grind +ring
  change elementary ((1-A 0 0+A 0 1*t)/(c-d*t)) * elementary (c-(1+d)*t) * _ = A
  rw [hT, algebra _ _ _ _ _ hA hE]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl
