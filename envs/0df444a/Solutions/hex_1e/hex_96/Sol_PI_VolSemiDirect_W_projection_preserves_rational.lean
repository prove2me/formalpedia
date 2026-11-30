-- Prove2me | solution 1 for PI.VolSemiDirect.W.projection_preserves_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:06.042606+00:00
-- url     : https://prove2.me/submissions/ce572f98-1a0d-4900-9342-f8207c5bdbca

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
import Theorems.hex_5b.hex_4f.Thm_PI_VolSemiDirect_W_piG_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix
namespace PI.VolSemiDirect.W
theorem _root_.solution : PiRat := by
  intro F E _ _ _ _ _ σ M J r P T hσσ hJ hP g hg hr
  have hinj : Function.Injective (inclR (F := F) (AF F) : E →+* AF F ⊗[F] E) :=
    Algebra.TensorProduct.includeRight_injective (NumberField.AdeleRing.algebraMap_injective _ _)
  exact piG_rat hinj hσσ hJ hP g hg hr
end PI.VolSemiDirect.W
