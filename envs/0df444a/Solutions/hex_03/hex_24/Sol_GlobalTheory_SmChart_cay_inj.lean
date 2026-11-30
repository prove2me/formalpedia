-- Prove2me | solution 1 for GlobalTheory.SmChart.cay_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:19:01.212568+00:00
-- url     : https://prove2.me/submissions/f28dad57-9913-4025-8da9-1a9300eddb27

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ISmulOneMemUnitaryLie
import Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_SmChart_isUnit_two
import Theorems.hex_c6.hex_1a.Thm_GlobalTheory_SmChart_cay_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell Filter
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.SmChart
variable {n : ℕ}
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.SmChart
theorem _root_.solution {a b : Matrix (Fin n) (Fin n) ℂ} (ha : IsUnit (a + 1)) (hb : IsUnit (b + 1))
    (h : cay a = cay b) : a = b := by
  rw [cay_eq a ha, cay_eq b hb] at h
  have h1 := sub_right_injective h
  have h3 : Ring.inverse (a + 1) = Ring.inverse (b + 1) :=
    isUnit_two.mul_left_cancel (isUnit_two.mul_right_cancel h1)
  have e : a + 1 = b + 1 := calc
    a + 1 = (a + 1) * (Ring.inverse (b + 1) * (b + 1)) := by rw [Ring.inverse_mul_cancel _ hb, mul_one]
    _ = (a + 1) * Ring.inverse (a + 1) * (b + 1) := by rw [h3, mul_assoc]
    _ = b + 1 := by rw [Ring.mul_inverse_cancel _ ha, one_mul]
  exact add_right_cancel e
end GlobalTheory.SmChart
