-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.not_singular_of_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:22:54.694738+00:00
-- url     : https://prove2.me/submissions/51f95c25-1e68-4ccb-9d65-511a805be83e

import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution {p : ℕ} (h : IsResidueClassZero D p) : ¬ IsSg D p := by
  intro h'
  unfold IsResidueClassZero at h
  unfold IsSg at h'
  rw [h] at h'
  cases h'
end Formalism.MainNotions.AuxBlock8.Pf.G5
