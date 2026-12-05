-- Prove2me | solution 1 for GlobalTheory.SgInf.list_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:13:37.142873+00:00
-- url     : https://prove2.me/submissions/ec59f5ef-5627-4474-887e-59a8e7126b0e

import Mathlib
import Definitions.hex_22.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarCompactLtTop
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevInequalityAtIdentityBesselModelUnitaryGroStatement
import Definitions.hex_ee.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoAverageL2CompactStatement
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BallMeanContinuousLinearFunctionalStatement
import Definitions.hex_48.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothFunctionalOrbitSmoothVectorStatement
import Definitions.hex_3c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIneqTranslateCompactStatement
import Definitions.hex_ff.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousLimitUniformCauchyStatement
import Definitions.hex_28.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BoundedEquivariantMapSmoothContinuousSeminormBou

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SgInf
theorem solution {ι : Type} (c : ℝ) (hc : 0 ≤ c) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (l : List ι) :
    (l.map fun w => 2 * ENNReal.ofReal (c * a w ^ 2)).sum ≤
      ENNReal.ofReal (2 * c * (l.map a).sum ^ 2) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    have hS : 0 ≤ (l.map a).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact ha i)
    simp only [List.map_cons, List.sum_cons]
    have e : 2 * ENNReal.ofReal (c * a w ^ 2) = ENNReal.ofReal (2 * (c * a w ^ 2)) := by
      rw [ENNReal.ofReal_mul (p := 2) (q := c * a w ^ 2) (by norm_num)]; simp
    rw [e]
    refine (add_le_add le_rfl ih).trans ?_
    rw [← ENNReal.ofReal_add (by have := ha w; positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := ha w
    nlinarith [mul_nonneg hc (mul_nonneg this hS)]
