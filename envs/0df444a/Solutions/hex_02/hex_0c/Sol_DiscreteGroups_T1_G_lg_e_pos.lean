-- Prove2me | solution 1 for DiscreteGroups.T1.G.lg_e_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:33:17.276626+00:00
-- url     : https://prove2.me/submissions/43a55320-c5d8-4534-882a-f455cd884e66

import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_c7.hex_db.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiClosU
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_IdeleCovolume_one_lt_ideleNorm_eIdele
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.IdeleCovolume GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele PositivityTheory.Rg.BcB
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G
theorem _root_.solution (hn : 1 ≤ n) : 0 < lg (splitCentre E n 1) := by
  rw [lg_eq, det_splitCentre_one, map_pow, Real.log_pow]
  exact mul_pos (by exact_mod_cast hn) (Real.log_pos (one_lt_ideleNorm_eIdele E))
end DiscreteGroups.T1.G
