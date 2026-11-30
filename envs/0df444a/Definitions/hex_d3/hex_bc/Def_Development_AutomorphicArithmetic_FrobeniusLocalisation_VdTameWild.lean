-- Prove2me | Definitions.hex_d3.hex_bc.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_VdTameWild
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_VdTameWild
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-24T16:45:52.4958+00:00
-- url     : https://prove2.me/theorems/d3bccb7f-d7df-4352-9f22-fd10d53b3a9a
-- title:
--   Vd Tame Wild
-- statement:
--   Definitions and structural lemmas for Vd Tame Wild, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/VdTameWild.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_72.hex_43.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_VdFormula
import Definitions.hex_51.hex_bf.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LayerBot
import Definitions.hex_a8.hex_b5.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_CardImgOneDvd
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


