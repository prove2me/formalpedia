-- Prove2me | solution 1 for GlobalTheory.HTThetaLeaf.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:50:24.767169+00:00
-- url     : https://prove2.me/submissions/b208d38d-2c94-428e-a51b-337596bb335e

import Mathlib
import Definitions.hex_a6.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGHTie
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VENatEqZero
import Definitions.hex_fc.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProductModulesTypeUniformisersEqPower
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_61.hex_e4.Thm_GlobalTheory_TypeUnifProd_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTThetaLeaf
namespace GlobalTheory.HTThetaLeaf
theorem _root_.solution : Formalism.L2.SG.NGHTie.HTTheta := by
  unfold Formalism.L2.SG.NGHTie.HTTheta
  exact GlobalTheory.TypeUnifProd.main
end GlobalTheory.HTThetaLeaf
