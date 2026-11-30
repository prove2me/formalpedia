-- Prove2me | Definitions.hex_59.hex_0f.Def_Formalism_LocalToGlobal_UnitaryNorms_CharRat
-- name    : Formalism_LocalToGlobal_UnitaryNorms_CharRat
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:20:09.516927+00:00
-- url     : https://prove2.me/theorems/590f36fd-863e-46cf-a280-8e08c825fd00
-- title:
--   Char Rat
-- statement:
--   Definitions and structural lemmas for Char Rat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/UnitaryNorms/CharRat.lean

import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
namespace Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits
end Formalism.L2.Host


