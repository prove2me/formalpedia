-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.KP.Top.levelLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T04:55:21.346409+00:00
-- url     : https://prove2.me/submissions/6b6462bc-eefd-4ebb-bf54-f874191a5067

import Definitions.hex_ab.hex_97.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_PstScalMem
import Definitions.hex_a6.hex_30.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_PlusOp
import Definitions.hex_43.hex_33.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_LatticeLinearHolds
import Definitions.hex_c5.hex_f3.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_StepTie
import Definitions.hex_fc.hex_71.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_StepPlus
import Definitions.hex_70.hex_a1.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_LetterChainEmbeddings_LevelLatticeOf
import Definitions.hex_40.hex_9b.Def_Formalism_ThetaLogCoordinates_BihomogeneousPairs_FinalLL
import Theorems.hex_eb.hex_e4.Thm_Formalism_InvariantFactorPaths_KP_Top_midTop
import Theorems.hex_a3.hex_10.Thm_Formalism_InvariantFactorPaths_KP_Top_midPEq
import Theorems.hex_af.hex_d1.Thm_Formalism_InvariantFactorPaths_KP_Top_stepTie
import Theorems.hex_62.hex_61.Thm_Formalism_InvariantFactorPaths_KP_Top_stepPlus
import Theorems.hex_ca.hex_f5.Thm_Formalism_InvariantFactorPaths_KP_LL_LevelLattice_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.KP Formalism.InvariantFactorPaths.KP.Top
open Formalism.InvariantFactorPaths.KP.LL
namespace Formalism.InvariantFactorPaths.KP.Top
theorem _root_.solution : Formalism.GM.M.LevelLattice := LevelLattice_of midTop midPEq stepTie stepPlus
end Formalism.InvariantFactorPaths.KP.Top
