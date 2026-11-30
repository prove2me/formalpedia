-- Prove2me | Definitions.hex_4a.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RowGenCoeffZero
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RowGenCoeffZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:21:28.289775+00:00
-- url     : https://prove2.me/theorems/4ab1a1d5-ab92-5ba3-90d8-5bedd838165e
-- title:
--   Row Gen Coeff Zero
-- statement:
--   Definitions and structural lemmas for Row Gen Coeff Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RowGenCoeffZero.lean

import Definitions.hex_6c.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
namespace Formalism.MainNotions.TestSideCounting
open Formalism.GradedWeylDivisibility
open Formalism.L2.G.Model.TS (fockR)
end Formalism.MainNotions.TestSideCounting


