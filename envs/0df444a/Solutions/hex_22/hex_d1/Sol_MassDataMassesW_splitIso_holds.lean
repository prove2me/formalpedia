-- Prove2me | solution 1 for MassDataMassesW.splitIso_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:57:41.951805+00:00
-- url     : https://prove2.me/submissions/6e7e646a-8f59-4bfe-be3c-6d3769dbdeb0

import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_9a.hex_8e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SplitG
import Theorems.hex_16.hex_55.Thm_MassDataMassesW_SplitW_splitIso_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW
open NumberField
namespace MassDataMassesW
theorem _root_.solution : SplitIso := by
  intro F E _ _ _ _ σ n J
  exact SplitW.splitIso_gen σ J _ _
end MassDataMassesW
