-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.hodgeTate_comparison_smooth_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:52:45.298058+00:00
-- url     : https://prove2.me/submissions/af6bc765-6319-4e95-9e6e-7c83a259a646

import Mathlib
import Definitions.hex_67.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HtOf
import Definitions.hex_15.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_KFin
import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
import Definitions.hex_60.hex_32.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_LvLink
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_90.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_HodgeTateComparisonSmoothProjective
import Theorems.hex_9b.hex_06.Thm_CrystallineSemistableComparison_HT_hodgeTate_of_etale_side
import Theorems.hex_37.hex_73.Thm_CrystallineSemistableComparison_Auxfc_E4
import Theorems.hex_1c.hex_09.Thm_CrystallineSemistableComparison_etSide
import Theorems.hex_07.hex_05.Thm_CrystallineSemistableComparison_formalIn
import Theorems.hex_7d.hex_64.Thm_CrystallineSemistableComparison_zIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (h4 : GlobalTheory.EtC.E4) (h8 : GlobalTheory.EtC.E8) : HodgeTateMapExists :=
  hodgeTate_of_etale_side fun l _ K _ => (etSide (zIn formalIn h4 h8) l K).1
end CrystallineSemistableComparison.HT
