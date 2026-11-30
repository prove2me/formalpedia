-- Prove2me | Definitions.hex_18.hex_f7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ExpRescaleCoeff
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ExpRescaleCoeff
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T19:43:11.203581+00:00
-- url     : https://prove2.me/theorems/18f7bb18-4491-49b8-bde5-56ec1286b6e8
-- title:
--   Exp Rescale Coeff
-- statement:
--   Definitions and structural lemmas for Exp Rescale Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/ExpRescaleCoeff.lean

import Definitions.hex_ba.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace LevelStatements.Lv
open PowerSeries IsLocalRing
end LevelStatements.Lv


