-- Prove2me | Definitions.hex_cb.hex_7d.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_NormDiffEK
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_NormDiffEK
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-24T15:47:54.971626+00:00
-- url     : https://prove2.me/theorems/cb7db7fb-8655-491a-817f-12882f7c46fd
-- title:
--   Norm Diff EK
-- statement:
--   Definitions and structural lemmas for Norm Diff EK, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/NormDiffEK.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_d5.hex_66.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiscrK
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LogRdSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal Formalism.HC Formalism.FrobeniusOrbits
open scoped Pointwise


