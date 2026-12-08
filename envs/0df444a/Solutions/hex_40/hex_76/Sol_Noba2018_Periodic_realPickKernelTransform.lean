-- Prove2me | solution 1 for Noba2018.Periodic.realPickKernelTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:45:05.94748+00:00
-- url     : https://prove2.me/submissions/5faa2684-de57-4558-b766-4a22526fd587

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- For a fixed positive Bernstein frequency, the compensated divided-difference
kernel has the simple rational Laplace mass used in the Pick representation. -/
theorem solution (a s t : ℝ) (ha : 0 < a) (hs : 0 < s) (ht : 0 < t) (hsa : s ≠ a) :
    (∫ j in Ioi (0 : ℝ),
      Real.exp (-t*j)*((Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a)) =
      s/(t*(s+t)*(a+t)) := by
  let E (v j : ℝ) := Real.exp (-v*j)
  have hIn (v : ℝ) (hv : 0 < v) : IntegrableOn (E v) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hv
  have hE (v : ℝ) (hv : 0 < v) : (∫ j in Ioi (0 : ℝ), E v j) = 1/v := by
    simpa only [E, mul_zero, Real.exp_zero, div_neg, neg_neg, neg_div] using
      integral_exp_mul_Ioi (neg_neg_of_pos hv) (0:ℝ)
  have hS (u v j : ℝ) : E u j * E v j = E (u+v) j := by
    unfold E
    rw [← Real.exp_add]
    congr 1
    ring
  have hEq (j : ℝ) :
      Real.exp (-t*j)*((Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a) =
      ((s-a)⁻¹*(E (s+t) j-E (a+t) j)) + a⁻¹*(E t j-E (a+t) j) := by
    change E t j*((E s j-E a j)/(s-a)+(1-E a j)/a) = _
    rw [add_comm s t, add_comm a t, ← hS, ← hS]
    ring
  have hI1 : IntegrableOn (fun j => E (s+t) j-E (a+t) j) (Ioi 0) :=
    (hIn (s+t) (add_pos hs ht)).sub (hIn (a+t) (add_pos ha ht))
  have hI2 : IntegrableOn (fun j => E t j-E (a+t) j) (Ioi 0) :=
    (hIn t ht).sub (hIn (a+t) (add_pos ha ht))
  simp_rw [hEq]
  rw [integral_add (hI1.const_mul _) (hI2.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_sub (hIn (s+t) (add_pos hs ht)) (hIn (a+t) (add_pos ha ht)),
    integral_sub (hIn t ht) (hIn (a+t) (add_pos ha ht)),
    hE (s+t) (add_pos hs ht), hE (a+t) (add_pos ha ht), hE t ht]
  field_simp [ha.ne', ht.ne', (add_pos hs ht).ne', (add_pos ha ht).ne', sub_ne_zero.mpr hsa] <;> ring

