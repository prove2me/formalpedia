-- Prove2me | solution 1 for Kyprianou.Ch05.monotonePositiveBarrierClockPosV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:25:51.657438+00:00
-- url     : https://prove2.me/submissions/77839b29-b7ee-4bea-ba79-a01d60db33aa

import Theorems.hex_27.hex_0a.Thm_Kyprianou_Ch05_monotoneStrictPassageClockBoundsV1
import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Positive barrier clock is strictly positive on right-continuous paths. -/
theorem solution
    (f : NNReal → Real) (hf : Monotone f) (hz : f 0 = 0)
    (hr : ContinuousWithinAt f (Ici (0 : NNReal)) 0)
    (x : Real) (hx : 0 < x) (T : ENNReal)
    (hT : T = sInf ((fun t : NNReal => (t : ENNReal)) '' {t : NNReal | 0 < t ∧ x < f t})) :
    T ≠ 0 := by
  intro hzero
  obtain ⟨δ,hδ,hnear⟩ := Metric.continuousWithinAt_iff.mp hr x hx
  let t : NNReal := Real.toNNReal (δ/2)
  have htr : (t : Real) = δ/2 := Real.coe_toNNReal _ (by linarith)
  have ht : 0 < t := by exact_mod_cast (show (0 : Real) < (t : Real) by rw [htr]; linarith)
  have hd : dist t 0 < δ := by
    change dist (t : Real) (0 : Real) < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.coe_nonneg, htr]
    linarith
  have hclose := hnear (show t ∈ Ici (0 : NNReal) from ht.le) hd
  have hgt := (monotoneStrictPassageClockBoundsV1 f hf x T hT t).1
    (by simpa [hzero] using ht)
  rw [hz, Real.dist_eq, sub_zero] at hclose
  exact (not_lt_of_ge (le_trans (le_abs_self _) hclose.le)) hgt
