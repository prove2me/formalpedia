-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LatDictZ.lattice_genus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:33:10.749826+00:00
-- url     : https://prove2.me/submissions/faea05d1-4af2-4024-b1c1-c9973fbd6a7a

import Mathlib
import Definitions.hex_30.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZSt
import Definitions.hex_3b.hex_bd.Def_Formalism_SelfDualUnimodular_LocalLatticeDictionary_SemiGenusLocal
import Definitions.hex_bf.hex_7c.Def_Formalism_SelfDualUnimodular_LocalLatticeDictionary_AlgebraMapNeZero
import Definitions.hex_48.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZPfG
import Theorems.hex_78.hex_7a.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_BR_semiGenus_of
import Theorems.hex_5a.hex_0c.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_SGC_semi_genus_local
import Theorems.hex_c1.hex_48.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_lamGenus_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LatDictZ
namespace Formalism.L2.SG.Pf.LatDictZ
theorem _root_.solution : LatDictZ.LamGenus :=
  Z0.lamGenus_of (Z0.BR.semiGenus_of Z0.SGC.semi_genus_local)
end Formalism.L2.SG.Pf.LatDictZ
