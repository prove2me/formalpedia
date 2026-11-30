-- Prove2me | Definitions.hex_09.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThetaInjHd
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThetaInjHd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:19:52.763066+00:00
-- url     : https://prove2.me/theorems/093df786-fac2-58c8-bf49-2bbd5c0671e4
-- title:
--   Theta Inj Hd
-- statement:
--   Definitions and structural lemmas for Theta Inj Hd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/ThetaInjHd.lean

import Definitions.hex_6c.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosOf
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
open Formalism.L2.G.Model (theta Hd nuL psi qf)
open Formalism.L2.G.Model.TS (fockR)
end Formalism.MainNotions.TestSideCounting


