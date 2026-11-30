-- Prove2me | solution 1 for GlobalTheory.FlatAnalytic.inv_analyticAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:38.354572+00:00
-- url     : https://prove2.me/submissions/bbac0c79-ea9f-4c31-bbea-f3ae04419efa

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_34.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodFlatMapRealAnalytic
import Theorems.hex_b0.hex_22.Thm_GlobalTheory_FlatAnalytic_det_analyticAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatAnalytic
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace GlobalTheory.FlatAnalytic
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {F : X → Matrix n n ℝ} {x : X}
    (hF : ∀ i j, AnalyticAt ℝ (fun y => F y i j) x) (hd : (F x).det ≠ 0) (i j : n) :
    AnalyticAt ℝ (fun y => (F y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  have h1 : AnalyticAt ℝ (fun y => (F y).det⁻¹) x := (det_analyticAt hF).inv hd
  have h2 : AnalyticAt ℝ (fun y => ((F y).updateRow j (Pi.single i 1)).det) x := by
    refine det_analyticAt fun k l => ?_
    by_cases hk : k = j
    · subst hk; simp only [Matrix.updateRow_self]; exact analyticAt_const
    · simp only [Matrix.updateRow_ne hk]; exact hF k l
  exact h1.mul h2
end GlobalTheory.FlatAnalytic
