-- Prove2me | Definitions.hex_2a.hex_42.Def_Development_AutomorphicArithmetic_MeanSquareBounds_StagePow
-- name    : Development_AutomorphicArithmetic_MeanSquareBounds_StagePow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:48:33.977243+00:00
-- url     : https://prove2.me/theorems/2a422a61-dd35-5095-a28d-f2cc34a4455f
-- title:
--   Stage Pow
-- statement:
--   Definitions and structural lemmas for Stage Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/StagePow.lean

import Definitions.hex_ed.hex_e9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PrimeSetTwoBounds
import Definitions.hex_92.hex_59.Def_Development_AutomorphicArithmetic_MeanSquareBounds_meanSqK
import Definitions.hex_9b.hex_4f.Def_Development_AutomorphicArithmetic_MeanSquareBounds_BadShare
import Definitions.hex_cd.hex_2d.Def_Development_AutomorphicArithmetic_MeanSquareBounds_BoxOfS
import Definitions.hex_a2.hex_6e.Def_Development_AutomorphicArithmetic_MeanSquareBounds_TwistPrim
import Definitions.hex_3e.hex_d9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_IndUnique
import Definitions.hex_16.hex_59.Def_Development_AutomorphicArithmetic_MeanSquareBounds_CountBad
import Definitions.hex_86.hex_b4.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_MSqCount
import Definitions.hex_87.hex_d7.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_PNTFinal
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Theorems.hex_8d.hex_2c.Thm_QH_meanSqK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Formalism.HermitianLattices.ZeroFreeRegionGL2 Formalism.HermitianLattices.Ext.LogarithmicIntegralBounds
namespace QH
end QH


