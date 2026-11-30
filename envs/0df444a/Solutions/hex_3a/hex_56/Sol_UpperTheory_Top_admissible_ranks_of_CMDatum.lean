-- Prove2me | solution 1 for UpperTheory.Top.admissible_ranks_of_CMDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:23:27.177685+00:00
-- url     : https://prove2.me/submissions/90f9f2f3-119b-4e29-98cb-f1a0c54b1162

import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imports
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_63.hex_88.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_SizeDefs
import Definitions.hex_d9.hex_ad.Def_Development_AutomorphicArithmetic_CoprimeRanks_AdmChi
import Theorems.hex_e0.hex_06.Thm_HostParam_Seam_exists_host


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC HostParam.Seam GlobalTheory.EX
namespace UpperTheory.Top
theorem _root_.solution (R : Ranks) (H0 : HostAx R.toFrame) : admitted R H0 := fun _ c h hq => exists_host R H0 h hq c
end UpperTheory.Top
