-- Prove2me | Definitions.hex_28.hex_84.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_halfSupp
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_halfSupp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-24T19:42:21.0231+00:00
-- url     : https://prove2.me/theorems/2884c0d0-80df-4e72-9bea-2a657e1122e5
-- title:
--   half Supp
-- statement:
--   Definitions and structural lemmas for half Supp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/halfSupp.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_af.hex_13.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffEKSupp
import Definitions.hex_d5.hex_66.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiscrK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField Ideal Formalism.HC Formalism.FrobeniusOrbits
open scoped Pointwise


