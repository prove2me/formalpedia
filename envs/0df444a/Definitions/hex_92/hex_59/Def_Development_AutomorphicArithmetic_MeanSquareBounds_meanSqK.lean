-- Prove2me | Definitions.hex_92.hex_59.Def_Development_AutomorphicArithmetic_MeanSquareBounds_meanSqK
-- name    : Development_AutomorphicArithmetic_MeanSquareBounds_meanSqK
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:17:08.182574+00:00
-- url     : https://prove2.me/theorems/92590318-e46a-5e32-8cfb-80a79200cd70
-- title:
--   mean Sq K
-- statement:
--   Definitions and structural lemmas for mean Sq K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/MeanSquareBounds/meanSqK.lean

import Definitions.hex_ed.hex_e9.Def_Development_AutomorphicArithmetic_MeanSquareBounds_PrimeSetTwoBounds
import Definitions.hex_87.hex_e2.Def_Development_AutomorphicArithmetic_MeanSquareBounds_twistK
import Definitions.hex_7d.hex_d8.Def_Development_AutomorphicArithmetic_MeanSquareBounds_SumMinLeDiv
import Definitions.hex_68.hex_35.Def_Development_AutomorphicArithmetic_MeanSquareBounds_SPsqLe
import Definitions.hex_04.hex_39.Def_Development_AutomorphicArithmetic_MeanSquareBounds_RRLe
import Definitions.hex_bf.hex_03.Def_Development_AutomorphicArithmetic_MeanSquareBounds_SumCNLe
import Definitions.hex_59.hex_24.Def_Development_AutomorphicArithmetic_MeanSquareBounds_MeanSqAbs
import Theorems.hex_63.hex_cc.Thm_QH_twistK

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


