-- Prove2me | Definitions.hex_2d.hex_ed.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_RadBounds
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_RadBounds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-24T16:45:46.069922+00:00
-- url     : https://prove2.me/theorems/2ded1c76-4512-4a43-9c88-e52b3b6f6b7e
-- title:
--   Rad Bounds
-- statement:
--   Definitions and structural lemmas for Rad Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/RadBounds.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LogRdSum
import Definitions.hex_95.hex_cf.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MemRam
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


