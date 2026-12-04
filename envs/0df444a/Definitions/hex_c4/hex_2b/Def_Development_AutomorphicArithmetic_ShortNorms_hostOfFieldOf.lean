-- Prove2me | Definitions.hex_c4.hex_2b.Def_Development_AutomorphicArithmetic_ShortNorms_hostOfFieldOf
-- name    : Development_AutomorphicArithmetic_ShortNorms_hostOfFieldOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:01:03.449696+00:00
-- url     : https://prove2.me/theorems/c42bf45f-7f10-5c49-b5f6-8958a37e6a1d
-- title:
--   host Of Field Of
-- statement:
--   Definitions and structural lemmas for host Of Field Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ShortNorms/hostOfFieldOf.lean

import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_d1.hex_2a.Def_Development_AutomorphicArithmetic_CharacterBoxes_Imports
import Definitions.hex_28.hex_94.Def_Development_AutomorphicArithmetic_CharacterBoxes_PairRows
import Definitions.hex_01.hex_eb.Def_Development_AutomorphicArithmetic_CharacterBoxes_RealBox
import Definitions.hex_37.hex_a9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_GaussSumFunctionEq
import Definitions.hex_14.hex_5a.Def_Development_AutomorphicArithmetic_ThickFrames_topsChoiceH
import Definitions.hex_c4.hex_a3.Def_Development_AutomorphicArithmetic_ThickFrames_ThickFrame2Large
import Definitions.hex_93.hex_02.Def_Development_AutomorphicArithmetic_ShortNorms_MulLogLeRpowEventually
import Definitions.hex_cd.hex_26.Def_Development_AutomorphicArithmetic_ShortNorms_levelData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
import Definitions.hex_f3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneModEqOneAndOfDvd
import Definitions.hex_b4.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneIffOfSqrt
import Theorems.hex_ac.hex_81.Thm_UpperTheory_BernoulliSumsFrobeniusOrbits_topsChoiceH
import Theorems.hex_b5.hex_56.Thm_UpperTheory_T3_levelData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX UpperTheory.Top HostParam.Seam


