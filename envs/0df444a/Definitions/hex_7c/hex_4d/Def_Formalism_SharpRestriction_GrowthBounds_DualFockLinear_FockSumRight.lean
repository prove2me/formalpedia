-- Prove2me | Definitions.hex_7c.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockSumRight
-- name    : Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockSumRight
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T10:47:25.665552+00:00
-- url     : https://prove2.me/theorems/7c4dba7c-0959-5833-a214-a8cac5bb431e
-- title:
--   Fock Sum Right
-- statement:
--   Definitions and structural lemmas for Fock Sum Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FockSumRight.lean

import Definitions.hex_84.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4Realisable
import Theorems.hex_ca.hex_36.Thm_Formalism_L2_G_Model_kapR_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (kapR kapR_alg)
end Formalism.MainNotions.TestSideCounting


