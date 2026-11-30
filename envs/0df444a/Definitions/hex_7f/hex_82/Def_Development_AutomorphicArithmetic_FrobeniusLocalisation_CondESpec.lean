-- Prove2me | Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_CondESpec
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_CondESpec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-24T15:46:32.003368+00:00
-- url     : https://prove2.me/theorems/7f821ebe-963e-4b15-aa12-6c9bb8031817
-- title:
--   Cond ESpec
-- statement:
--   Definitions and structural lemmas for Cond ESpec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/CondESpec.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_1c.hex_f1.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_ImgOneGcd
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


