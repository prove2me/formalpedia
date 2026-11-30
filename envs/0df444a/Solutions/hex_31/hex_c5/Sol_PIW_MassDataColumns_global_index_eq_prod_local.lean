-- Prove2me | solution 1 for PIW.MassDataColumns.global_index_eq_prod_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:42:23.364939+00:00
-- url     : https://prove2.me/submissions/8c88a044-082d-4856-8640-dbff0fdebd40

import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
import Definitions.hex_64.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxDone
import Theorems.hex_0f.hex_70.Thm_PIW_MassDataColumns_idxProdH_of
import Theorems.hex_85.hex_5a.Thm_PIW_MassDataColumns_level_components_surjective
import Theorems.hex_8a.hex_02.Thm_PIW_MassDataColumns_level_membership_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
namespace PIW.MassDataColumns
theorem _root_.solution : IdxProdH := idxProdH_of level_components_surjective level_membership_local
end PIW.MassDataColumns
