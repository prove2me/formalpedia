-- Prove2me | Definitions.hex_4a.hex_25.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSt
-- name    : Formalism_SharpRestriction_AdmissibleParameterJoins_GandSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:03:06.496333+00:00
-- url     : https://prove2.me/theorems/4a259ec5-59f1-47ce-8eac-7991b3033f4f
-- title:
--   Gand St
-- statement:
--   Definitions and structural lemmas for Gand St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSt.lean

import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_59.hex_58.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemWOfNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta NumberField
section W
variable {p : ℕ} [Fact p.Prime]
end W
end Formalism.MainNotions.J


