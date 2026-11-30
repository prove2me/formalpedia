-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcS.LT.splitStr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:47:22.949455+00:00
-- url     : https://prove2.me/submissions/34c1b709-1e02-471d-84be-0c660b96270d

import Mathlib
import Definitions.hex_7c.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplS
import Definitions.hex_91.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSSplSPf
import Theorems.hex_80.hex_82.Thm_Formalism_L2_SG_Pf_NcS_LT_LtSplSPf_sigma_sq_of_cm
import Theorems.hex_6a.hex_9b.Thm_Formalism_L2_SG_Pf_NcS_LT_LtSplSPf_exists_moved_of_cm
import Theorems.hex_a8.hex_63.Thm_Formalism_L2_SG_Pf_NcS_LT_LtSplSPf_main_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Polynomial
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.LT
namespace Formalism.L2.SG.Pf.NcS.LT
theorem _root_.solution : SplitStr := by
  intro F E _ _ _ _ _ σ v hCM hnf
  exact LtSplSPf.main_gen (Fv F v) σ (LtSplSPf.sigma_sq_of_cm σ hCM)
    (LtSplSPf.exists_moved_of_cm σ hCM) hCM.2.2.1 hnf
end Formalism.L2.SG.Pf.NcS.LT
