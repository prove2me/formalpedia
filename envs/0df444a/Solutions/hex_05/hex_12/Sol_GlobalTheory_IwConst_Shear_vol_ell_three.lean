-- Prove2me | solution 1 for GlobalTheory.IwConst.Shear.vol_ell_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:31:43.79469+00:00
-- url     : https://prove2.me/submissions/748b22c7-5b70-4ffa-a238-adf9901d22d1

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeShearedBalls
import Theorems.hex_ca.hex_9e.Thm_GlobalTheory_IwConst_Shear_vol_ball_three
import Theorems.hex_0f.hex_e0.Thm_GlobalTheory_IwConst_Shear_vol_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.Shear
namespace GlobalTheory.IwConst.Shear
theorem _root_.solution (a b : ℕ) :
    volume {p : ((Fin a → ℝ) × (Fin b → ℝ)) × (Fin a → ℝ) |
      ∑ i, p.1.1 i ^ 2 + ∑ i, p.1.2 i ^ 2 + ∑ i, p.2 i ^ 2 / 2 ≤ 1} =
      ENNReal.ofReal ((2 : ℝ) ^ ((a : ℝ) / 2)) * ballVol (2 * a + b) := by
  rw [← vol_ball_three]
  have hm : MeasurableSet {p : ((Fin a → ℝ) × (Fin b → ℝ)) × (Fin a → ℝ) |
      ∑ i, p.1.1 i ^ 2 + ∑ i, p.1.2 i ^ 2 + ∑ i, p.2 i ^ 2 ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  have hm' : MeasurableSet {p : ((Fin a → ℝ) × (Fin b → ℝ)) × (Fin a → ℝ) |
      ∑ i, p.1.1 i ^ 2 + ∑ i, p.1.2 i ^ 2 + ∑ i, p.2 i ^ 2 / 2 ≤ 1} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, Measure.prod_apply hm',
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun x => ?_
  exact vol_scale a (∑ i, x.1 i ^ 2 + ∑ i, x.2 i ^ 2)
end GlobalTheory.IwConst.Shear
