-- Prove2me | Definitions.hex_6c.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:12:41.569064+00:00
-- url     : https://prove2.me/theorems/6c44ef65-07a3-52d2-a914-787836a1ae08
-- title:
--   One Pos Of
-- statement:
--   Definitions and structural lemmas for One Pos Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/OnePosOf.lean

import Definitions.hex_76.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LetterRowOperator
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
open Formalism.L2.G.Model (theta Hd nuL)
open Formalism.L2.G.Model.TS (fockR)
end Formalism.MainNotions.TestSideCounting


