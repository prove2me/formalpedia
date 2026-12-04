-- Prove2me | solution 1 for Formalism.L2.SG.Pf.iUnfold_of_NO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:21:18.338037+00:00
-- url     : https://prove2.me/submissions/89da72a1-fdc1-4f7c-9158-5957aaa3cdd5

import Mathlib
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipStmt
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_a0.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsMulRightInvariantOfLattice
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
import Definitions.hex_ad.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NinfConjIff
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_b6.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfSteps
import Definitions.hex_da.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RightInvOfLattice
import Theorems.hex_30.hex_75.Thm_Formalism_L2_SG_Pf_sinfSection_of
import Theorems.hex_f5.hex_2b.Thm_Formalism_L2_SG_Pf_sCompact_of
import Theorems.hex_a9.hex_ea.Thm_Formalism_L2_SG_Pf_psiUnit_holds
import Theorems.hex_f9.hex_fe.Thm_Formalism_L2_SG_Closed_ColBound_holds
import Theorems.hex_1e.hex_69.Thm_P2M_Formalism_L2_SG_Pf_iUnfold_holds_of__792b6dc74db2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure NumberField Topology Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped ENNReal Pointwise
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Sinf
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hFL : FinLevi X u) (hNO : NOCocompact X u) (hND : NDenseAt X u) :
    Cut.IUnfold X u hK :=
  iUnfold_holds_of' X u hK (sCompact_of X u hFL hNO hND) (psiUnit_holds X u)
    (Formalism.L2.SG.Closed.ColBound_holds X u hK) (sinfSection_of X u hNO)
end Formalism.L2.SG.Pf
