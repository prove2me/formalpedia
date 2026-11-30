-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.IntR_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:44:07.540113+00:00
-- url     : https://prove2.me/submissions/b59840b0-a5b0-4eac-9a27-2b9d3ed9f621

import Definitions.hex_a3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AllPlacesOfRestrictions
import Definitions.hex_0d.hex_cb.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_OmegaOfTraceDuality
import Definitions.hex_0e.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_IntRPsubst
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem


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
open Formalism.InvariantFactorPaths.G7 (lgF lamF)
variable {K : Type} [Field K] {R : Subring K}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {ι : Type} (i : ι) : IntR R (MvPowerSeries.X i : MvPowerSeries ι K) := by
  classical
  intro n
  rw [MvPowerSeries.coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem
end Formalism.MainNotions.FormalGroupSystem.Pf
