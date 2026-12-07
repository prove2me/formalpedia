-- Prove2me | solution 1 for PositivityTheory.PfSWUS.HMass.siegelDensitiesLowA_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:05:36.509481+00:00
-- url     : https://prove2.me/submissions/8b4ea8c7-882b-4f86-bf01-24d813982d4d

import Definitions.hex_04.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SharpCount
import Definitions.hex_f0.hex_89.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_MassTop
import Theorems.hex_d4.hex_f7.Thm_PositivityTheory_PfSWUS_HMass_oneVecBinaryMass
import Theorems.hex_20.hex_e8.Thm_PositivityTheory_PfSWUS_HMass_siegelDensitiesLowA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.PfSWUS PositivityTheory.PfSWUS.HMass
namespace PositivityTheory.PfSWUS.HMass
theorem _root_.solution (hE1 : OneVecBinary) (hB : SchwartzDensInf) : SiegelDensitiesLowA :=
  siegelDensitiesLowA_of hE1 oneVecBinaryMass hB
end PositivityTheory.PfSWUS.HMass
