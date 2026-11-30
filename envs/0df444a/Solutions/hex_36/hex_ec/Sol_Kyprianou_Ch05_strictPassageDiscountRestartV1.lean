-- Prove2me | solution 1 for Kyprianou.Ch05.strictPassageDiscountRestartV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:42:54.132575+00:00
-- url     : https://prove2.me/submissions/11c6e1f6-3514-4714-98ba-c276786160f7

import Theorems.hex_10.hex_ac.Thm_Kyprianou_Ch05_shiftedRightContinuousV1
import Theorems.hex_f0.hex_92.Thm_Kyprianou_Ch05_strictPassageRestartExactV1
import Theorems.hex_8a.hex_e7.Thm_Kyprianou_Ch05_strictPassageShiftHitTimeV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- A discounted exact hit above a stopped position factors into the discount up to the stopping time and the discounted exact hit of the remaining gap. -/
theorem solution
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (r : NNReal) (x eta : ℝ) (hx : 0 < x) (hr : f r < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) → ∀ t, E (f,t) = f t)
    (K : ℝ × (NNReal → ℝ) → ENNReal)
    (hK : ∀ x f, K (x,f) = if 0 < x ∧ T (x,f) ≠ ⊤ ∧ E (f,(T (x,f)).toNNReal) = x
      then ENNReal.ofReal (Real.exp (-eta*(T (x,f)).toReal)) else 0) :
    K (x,f) = ENNReal.ofReal (Real.exp (-eta*(r : ℝ))) *
      K (x-f r,fun u => f (r+u)-f r) := by
  classical
  let g : NNReal → ℝ := fun u => f (r+u)-f r
  let z := x-f r
  have hzpos : 0 < z := sub_pos.mpr hr
  have hgrc := shiftedRightContinuousV1 f hrc r
  have heq := strictPassageRestartExactV1 f hf hz r x hx hr T hT
  have hconv := strictPassageShiftHitTimeV1 f hf hz r x hx hr T hT
  change K (x,f) = ENNReal.ofReal (Real.exp (-eta*(r : ℝ))) * K (z,g)
  rw [hK x f,hK z g,hE f hrc,hE g hgrc]
  by_cases h : T (x,f) ≠ ⊤ ∧ f (T (x,f)).toNNReal = x
  · obtain ⟨hfin,hhit,ht⟩ := heq.mp h
    rw [if_pos ⟨hx,h.1,h.2⟩,if_pos ⟨hzpos,hfin,hhit⟩,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    rw [← ENNReal.coe_toNNReal_eq_toReal,ht,NNReal.coe_add,ENNReal.coe_toNNReal_eq_toReal]
    ring
  · have h' : ¬ (T (z,g) ≠ ⊤ ∧ g (T (z,g)).toNNReal = z) :=
      fun h' => h ⟨(hconv h'.1 h'.2).1,(hconv h'.1 h'.2).2.1⟩
    rw [if_neg (fun hh => h hh.2),if_neg (fun hh => h' hh.2),mul_zero]
