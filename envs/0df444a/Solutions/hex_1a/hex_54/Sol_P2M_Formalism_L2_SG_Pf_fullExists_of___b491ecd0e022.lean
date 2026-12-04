-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_fullExists_of___b491ecd0e022
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:59:22.330394+00:00
-- url     : https://prove2.me/submissions/58007c06-e248-4544-93f4-8ce24e1ce93e

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Theorems.hex_ba.hex_c3.Thm_P2M_Formalism_L2_SG_Pf_fullExists_of__bac6e6044a4d
import Theorems.hex_98.hex_fe.Thm_Formalism_L2_SG_Pf_gamIsom_of
import Theorems.hex_bc.hex_ad.Thm_Formalism_L2_SG_Pf_latSub
import Theorems.hex_38.hex_98.Thm_Formalism_L2_SG_Pf_latRow_of
import Theorems.hex_9d.hex_93.Thm_Formalism_L2_SG_Pf_inclInj_holds
import Theorems.hex_d5.hex_6e.Thm_Formalism_L2_SG_Pf_fundNC_holds
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution (h1 : TRExistsC) (hR : RowStepsC'') (h4 : LocC) : FullExists :=
  fullExists_of' h1 (fun D X hK u =>
    let ⟨a2, a3, a4, a5⟩ := hR D X hK u
    ⟨latSub X u, latRow_of X u a2, a3, a4, a5, gamIsom_of X (inclInj_holds X) u⟩) fundNC_holds h4
end Formalism.L2.SG.Pf
