-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_multPoly_holds_of___f0e3d4e18017
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:24:38.585433+00:00
-- url     : https://prove2.me/submissions/c669a7c0-325e-47a7-92f9-6f8867ebd422

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Theorems.hex_b3.hex_04.Thm_P2M_Formalism_L2_SG_Pf_multPoly_holds_of__41314726a578
import Theorems.hex_47.hex_4a.Thm_Formalism_L2_SG_Pf_tauTrans_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (hO : OmCover X.B.I) : Cut.MultPoly X :=
  multPoly_holds_of' X (tauTrans_holds X.B.I) hO
end Formalism.L2.SG.Pf
