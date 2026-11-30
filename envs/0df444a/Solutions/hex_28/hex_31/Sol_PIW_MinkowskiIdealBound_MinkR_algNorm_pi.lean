-- Prove2me | solution 1 for PIW.MinkowskiIdealBound.MinkR.algNorm_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:37:06.123579+00:00
-- url     : https://prove2.me/submissions/bd0d0b97-831e-4ffc-83c6-9fd24211f88d

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory Module
open scoped Pointwise
noncomputable section
open PIW PIW.MinkowskiIdealBound PIW.MinkowskiIdealBound.MinkR
open scoped Classical
namespace PIW.MinkowskiIdealBound.MinkR
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*} [CommRing A] [Algebra ℝ A]
    [Module.Free ℝ A] [Module.Finite ℝ A] (x : ι → A) :
    Algebra.norm ℝ x = ∏ i, Algebra.norm ℝ (x i) := by
  simp_rw [Algebra.norm_apply]
  rw [← LinearMap.det_pi]
  congr 1
end PIW.MinkowskiIdealBound.MinkR
