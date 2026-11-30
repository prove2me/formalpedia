-- Prove2me | solution 1 for PIW.MinkowskiIdealBound.MinkR.norm_ringEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:45:32.208337+00:00
-- url     : https://prove2.me/submissions/2a2cf9f6-e0ec-472c-af72-d7cbe56a2a4d

import Mathlib
import Definitions.hex_7e.hex_c7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_VecNormNonneg
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
import Theorems.hex_51.hex_c6.Thm_PIW_MinkowskiIdealBound_MinkR_normAtPlace_ringEquiv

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
variable {F : Type} [Field F] [NumberField F]
namespace PIW.MinkowskiIdealBound.MinkR
theorem _root_.solution (y : InfiniteAdeleRing F) :
    mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace F y) = ‖y‖ := by
  rw [mixedEmbedding.norm_apply, InfiniteAdeleRing.norm_def]
  exact Finset.prod_congr rfl fun w _ => by rw [normAtPlace_ringEquiv]
end PIW.MinkowskiIdealBound.MinkR
