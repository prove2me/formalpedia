-- Prove2me | solution 1 for complexExponentialSemigroupParameterUniqueV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:51:10.272151+00:00
-- url     : https://prove2.me/submissions/6a4dfc3d-93ab-49ef-a6ac-647fc962c8bd

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.TangentCone.Real
open Set
set_option autoImplicit false

theorem solution
    (a b : ℂ)
    (h : ∀ t : ℝ, 0 ≤ t → Complex.exp (-(↑t:ℂ) * a) = Complex.exp (-(↑t:ℂ) * b)) :
    a = b := by
  have hD (z : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp (-(↑t:ℂ) * z)) (-z) 0 := by
    have hd : HasDerivAt (fun t : ℝ => (↑t:ℂ) * (-z)) (-z) 0 := by
      simpa using ((hasDerivAt_id (0:ℂ)).mul_const (-z)).comp_ofReal
    simpa only [Complex.ofReal_zero,zero_mul,neg_zero,Complex.exp_zero,one_mul,mul_neg,neg_mul] using hd.cexp
  have hL := (hD a).hasDerivWithinAt (s := Ici (0:ℝ))
  have hR : HasDerivWithinAt (fun t : ℝ => Complex.exp (-(↑t:ℂ) * a)) (-b) (Ici (0:ℝ)) 0 :=
    ((hD b).hasDerivWithinAt (s := Ici (0:ℝ))).congr
      (fun t ht => h t ht) (h 0 le_rfl)
  have d := uniqueDiffWithinAt_Ici (0:ℝ)
  exact neg_inj.mp ((hL.derivWithin d).symm.trans (hR.derivWithin d))
