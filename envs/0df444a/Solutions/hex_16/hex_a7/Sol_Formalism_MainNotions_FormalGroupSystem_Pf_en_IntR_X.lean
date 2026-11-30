-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.en_IntR_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:00:48.730527+00:00
-- url     : https://prove2.me/submissions/f5e7e4a4-7018-4d42-9c83-592896d31408

import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_85.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_KernelProductForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {ι K : Type} [Field K] {R : Subring K}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (i : ι) : IntR R (MvPowerSeries.X i : MvPowerSeries ι K) := by
  classical
  intro n
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem
end Formalism.MainNotions.FormalGroupSystem.Pf
