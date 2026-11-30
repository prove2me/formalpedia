-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.signedFrullaniProductFromUnrestrictedV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:56:59.82314+00:00
-- url     : https://prove2.me/submissions/143c0b96-f2c2-4b2f-9180-e5ba9f5d158a

import Theorems.hex_d7.hex_bb.Thm_Kyprianou_Ch01_frullani_complex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set
set_option autoImplicit false

/-- The unrestricted Frullani factor splits into the product of the strict
positive and negative transforms once the zero-height contribution vanishes. -/
theorem solution (p : Real) (hp : 0 < p) (z : Complex) (hz : z.re ≤ 0)
    (f g : Real → Complex)
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (he : ∀ᵐ t ∂(volume.restrict (Ioi (0 : Real))),
      f t + g t = ((1 : Complex) - Complex.exp (z * (t : Complex))) *
        (Complex.exp (-(p : Complex) * (t : Complex)) / (t : Complex))) :
    Complex.exp (-(∫ t in Ioi (0 : Real), f t)) *
      Complex.exp (-(∫ t in Ioi (0 : Real), g t)) =
      (p : Complex) / ((p : Complex)-z) := by
  have h := (Kyprianou.Ch01.frullani_complex p 1 z hp zero_lt_one hz).2
  have hi : (∫ t in Ioi (0 : Real), f t) + (∫ t in Ioi (0 : Real), g t) =
      ∫ t in Ioi (0 : Real),
        ((1 : Complex)-Complex.exp (z * (t : Complex))) *
          (Complex.exp (-(p : Complex)*(t : Complex))/(t : Complex)) := by
    rw [← integral_add hf hg]
    exact integral_congr_ae he
  have hpC : (p : Complex) ≠ 0 := by exact_mod_cast hp.ne'
  have hne : 1 - z / (p : Complex) ≠ 0 := by
    intro hzero
    have heq : z = (p : Complex) := by
      have hh : z / (p : Complex) = 1 := by linear_combination -hzero
      simpa using (div_eq_iff hpC).mp hh
    rw [heq,Complex.ofReal_re] at hz
    exact (not_le_of_gt hp) hz
  rw [← Complex.exp_add,← neg_add,hi]
  rw [(show Complex.exp (-(∫ t in Ioi (0 : Real),
    ((1 : Complex)-Complex.exp (z * (t : Complex))) *
      (Complex.exp (-(p : Complex)*(t : Complex))/(t : Complex)))) =
      Complex.exp (-Complex.log (1-z/(p : Complex))) by simpa using h.symm)]
  rw [Complex.exp_neg,Complex.exp_log hne]
  field_simp
