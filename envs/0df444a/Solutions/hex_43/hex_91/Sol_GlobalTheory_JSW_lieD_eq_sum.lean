-- Prove2me | solution 1 for GlobalTheory.JSW.lieD_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:59.304489+00:00
-- url     : https://prove2.me/submissions/25cf6e1e-a946-4fe4-9433-d8818d2abaac

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_8c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFderivChartEqOf
import Theorems.hex_bf.hex_10.Thm_GlobalTheory_JSW_sum_lieCoord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
noncomputable section
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW
theorem _root_.solution (V : Lie E a) (F : GA E a → ℂ) (h : GA E a) :
    lieD V F h = ∑ i, (lieCoord E a i V) * lieD (lieBasis E a i) F h := by
  conv_lhs => rw [← sum_lieCoord V]
  rw [lieD, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Complex.real_smul]
  rfl
end GlobalTheory.JSW
