-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.PartialDerivEval.intS_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:12:41.919532+00:00
-- url     : https://prove2.me/submissions/450188b4-4559-4f1a-b0de-7fec77c73a80

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] {V : VF C} {τ : Type}
namespace Formalism.L2.FormalSeriesBounds.PartialDerivEval
theorem _root_.solution {f g : MvPowerSeries τ C} (hf : IntS V f) (hg : IntS V g) : IntS V (f + g) := fun μ => by
  rw [map_add]; exact (hf μ).add (hg μ)
end Formalism.L2.FormalSeriesBounds.PartialDerivEval
