-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.G7.Top.betaNonVacuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:12.222893+00:00
-- url     : https://prove2.me/submissions/f2c291d0-fc51-47e8-85c9-a351b9c11f45

import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_95.hex_cd.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WModel
import Definitions.hex_2d.hex_76.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_WChain
import Definitions.hex_02.hex_68.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_EGaussK
import Mathlib
import Definitions.hex_36.hex_22.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_EdgeExponent
import Definitions.hex_c7.hex_0a.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOneK
import Theorems.hex_79.hex_46.Thm_Formalism_InvariantFactorPaths_G7_Top_modelExists
import Theorems.hex_be.hex_ad.Thm_Formalism_InvariantFactorPaths_G7_BetaNonVacuous_of
import Theorems.hex_e5.hex_eb.Thm_Formalism_InvariantFactorPaths_G7_Top_gcIsBeta
import Theorems.hex_ce.hex_2d.Thm_Formalism_InvariantFactorPaths_G7_Top_gcUnique
import Theorems.hex_56.hex_74.Thm_Formalism_InvariantFactorPaths_G7_Top_lawExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.G7 Formalism.InvariantFactorPaths.G7.Top
open Formalism.InvariantFactorPaths.G7
namespace Formalism.InvariantFactorPaths.G7.Top
theorem _root_.solution : BetaNonVacuous := BetaNonVacuous_of modelExists lawExists gcIsBeta gcUnique
end Formalism.InvariantFactorPaths.G7.Top
