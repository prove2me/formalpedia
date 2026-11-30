-- Prove2me | solution 1 for Kyprianou.Ch05.renewalBackwardIntervalLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:23:15.933478+00:00
-- url     : https://prove2.me/submissions/b338108c-e58a-499a-aea8-596e13b8b2f7

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Renewal local increment limit under fixed reflection of the window. -/
theorem solution
    (U : Measure Real) (mu : Real)
    (h : ∀ y : Real, 0 < y →
      Tendsto (fun x : Real => (U (Ioc x (x+y))).toReal) atTop (nhds (y/mu)))
    (a b : Real) (hab : a < b) :
    Tendsto (fun x : Real => (U (Ioc (x-b) (x-a))).toReal)
      atTop (nhds ((b-a)/mu)) := by
  have ht : Tendsto (fun x : Real => x-b) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using
      (tendsto_atTop_add_const_right atTop (-b) (tendsto_id : Tendsto id atTop atTop))
  have hlim := (h (b-a) (sub_pos.mpr hab)).comp ht
  change Tendsto (fun x : Real => (U (Ioc (x-b) (x-b+(b-a)))).toReal)
    atTop (nhds ((b-a)/mu)) at hlim
  have he : (fun x : Real => (U (Ioc (x-b) (x-b+(b-a)))).toReal) =
    (fun x : Real => (U (Ioc (x-b) (x-a))).toReal) := by
    funext x
    rw [show x-b+(b-a)=x-a by ring]
  rwa [he] at hlim
