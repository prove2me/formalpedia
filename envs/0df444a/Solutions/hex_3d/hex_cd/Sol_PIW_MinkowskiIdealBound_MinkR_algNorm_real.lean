-- Prove2me | solution 1 for PIW.MinkowskiIdealBound.MinkR.algNorm_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:37:08.364354+00:00
-- url     : https://prove2.me/submissions/33f90a2c-dd9c-4a7f-a669-14b9f25e3b21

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
theorem _root_.solution (r : ℝ) : Algebra.norm ℝ r = r := by
  rw [Algebra.norm_self]
  rfl
end PIW.MinkowskiIdealBound.MinkR
