-- Prove2me | solution 1 for PIW.MassDataColumns.idxCountStep_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:56:47.25068+00:00
-- url     : https://prove2.me/submissions/31468ae2-8ce8-406c-94c3-260eac35c6b6

import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_PrincipalCongruenceLeLevel
import Definitions.hex_64.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxDone
import Theorems.hex_31.hex_c5.Thm_PIW_MassDataColumns_global_index_eq_prod_local
import Theorems.hex_4e.hex_6a.Thm_PIW_MassDataColumns_locRedH_of_rest
import Theorems.hex_97.hex_95.Thm_PIW_MassDataColumns_idxCountStep_of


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
theorem _root_.solution (h : LocRedRest) : IdxCountStep :=
  idxCountStep_of global_index_eq_prod_local (locRedH_of_rest h)
end PIW.MassDataColumns
