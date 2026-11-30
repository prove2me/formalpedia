-- Prove2me | solution 1 for JHolomorphic.volume_setOf_im_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-30T16:05:10.752211+00:00
-- url     : https://prove2.me/submissions/dd97ef33-5b00-4ab5-b069-b92611c590ea

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving



namespace JHolomorphic

open MeasureTheory Set

theorem volume_setOf_im_eq_zero_aux : volume {z : ℂ | z.im = 0} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod
  have e : {z : ℂ | z.im = 0} = Complex.measurableEquivRealProd ⁻¹' (univ ×ˢ {0}) := by
    ext z; simp [Complex.measurableEquivRealProd, Complex.equivRealProd]
  rw [e, h.measure_preimage (MeasurableSet.univ.prod (measurableSet_singleton _)).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

end JHolomorphic

open JHolomorphic

open MeasureTheory

theorem solution : volume {z : ℂ | z.im = 0} = 0 :=
  volume_setOf_im_eq_zero_aux
