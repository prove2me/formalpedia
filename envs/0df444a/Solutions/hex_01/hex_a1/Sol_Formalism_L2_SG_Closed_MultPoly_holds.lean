-- Prove2me | solution 1 for Formalism.L2.SG.Closed.MultPoly_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:18:05.930185+00:00
-- url     : https://prove2.me/submissions/fa8f7e30-afb8-4f59-8b4a-8696528d4d12

import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_e8.hex_cc.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InHHClassFin
import Definitions.hex_c3.hex_8f.Def_Formalism_PeriodIntegrals_InHHClassFin
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Theorems.hex_f0.hex_f8.Thm_Formalism_L2_SG_Closed_OmCover_holds
import Theorems.hex_43.hex_a7.Thm_P2M_Formalism_L2_SG_Pf_multPoly_holds_of___f0e3d4e18017


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.HidaSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Closed
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Closed
theorem _root_.solution : Formalism.L2.SG.PoincareInHH.Cut.MultPoly X :=
  Formalism.L2.SG.Pf.multPoly_holds_of'' X (OmCover_holds _)
end Formalism.L2.SG.Closed
