-- Prove2me | solution 1 for GlobalTheory.fullExists_of_locTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:50:38.014178+00:00
-- url     : https://prove2.me/submissions/fb571ee9-d9f6-40b5-bff1-11d58f59ecd9

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FullExistsOfLocTied
import Theorems.hex_de.hex_17.Thm_Formalism_L2_SG_Closed_LocCTied_holds
import Theorems.hex_07.hex_8d.Thm_Formalism_L2_SG_Closed_level_subgroup_is_group
import Theorems.hex_bb.hex_bc.Thm_Formalism_L2_SG_Pf_fullExists_tied
import Theorems.hex_00.hex_ea.Thm_Formalism_L2_SG_Pf_lattice_steps_hold
import Theorems.hex_80.hex_0c.Thm_Formalism_L2_SG_Pf_trExistsC_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (D : D7) (X : HidaSetting D), Formalism.L2.SG.Pf.LocCP.LocTied D → Nonempty (Formalism.L2.SG.Full.Full X) := by

  intro D X hT
  exact Formalism.L2.SG.Pf.fullExists_tied Formalism.L2.SG.Pf.trExistsC_holds Formalism.L2.SG.Pf.lattice_steps_hold
    Formalism.L2.SG.Closed.LocCTied_holds D X (Formalism.L2.SG.Closed.level_subgroup_is_group X) hT
end GlobalTheory
