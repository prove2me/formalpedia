-- Prove2me | Definitions.hex_c5.hex_b3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGPadic
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGPadic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:03:09.696841+00:00
-- url     : https://prove2.me/theorems/c5b38e05-a502-49e3-8c4b-f7574c3bfacc
-- title:
--   Tw GPadic
-- statement:
--   Definitions and structural lemmas for Tw GPadic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGPadic.lean

import Mathlib
import Definitions.hex_cb.hex_26.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RealOfFixedByConjugations
import Definitions.hex_8c.hex_4b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGFree
import Definitions.hex_8a.hex_cf.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGLam
import Definitions.hex_a9.hex_11.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGTheta
import Definitions.hex_34.hex_f3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGStd
import Definitions.hex_f6.hex_1b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGSemi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
namespace PositivityTheory.UnitarySelfGeneration
section
variable {Z O L : Type} [CommRing Z] [CommRing O] [AddCommGroup L] [Module O L]
end
end PositivityTheory.UnitarySelfGeneration


