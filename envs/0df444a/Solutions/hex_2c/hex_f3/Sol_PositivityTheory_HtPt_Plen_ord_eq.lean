-- Prove2me | solution 1 for PositivityTheory.HtPt.Plen.ord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:29:16.996658+00:00
-- url     : https://prove2.me/submissions/d8d81d04-54d7-4440-b9c4-a20d26947469

import Definitions.hex_b1.hex_ed.Def_GroundTheory_FunctionField_PlaceBridge
import Definitions.hex_ea.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PNoetherIntegralClosure
import Definitions.hex_28.hex_f2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsMaximalOfNeBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Plen
open GroundTheory.FunctionField IsLocalRing
variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
namespace PositivityTheory.HtPt.Plen
theorem _root_.solution (v : Place k K) (x : v.ring) (hx : x ≠ 0) :
    ∃ n : ℕ, Ring.ord v.ring x = n ∧ v.ord (x : K) = n := by
  have hx' : x ∈ nonZeroDivisors v.ring := mem_nonZeroDivisors_of_ne_zero hx
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top hx')
  refine ⟨n, hn.symm, ?_⟩
  have h1 := Ring.ordMonoidWithZeroHom_eq_intValuation hx'
  rw [Ring.ordMonoidWithZeroHom_eq_coe _ hx' hn.symm] at h1
  have h2 : v.valuation (x : K) = (IsDiscreteValuationRing.maximalIdeal v.ring).intValuation x :=
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap (K := K) v.heightOneSpectrum x
  have h3 : v.valuation (x : K) = WithZero.exp (-(n : ℤ)) := by
    rw [h2, WithZero.exp_neg, WithZero.exp_eq_coe_ofAdd, h1, inv_inv]
  rw [Place.ord, h3, WithZero.log_exp, neg_neg]
end PositivityTheory.HtPt.Plen
