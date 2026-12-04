-- Prove2me | Definitions.hex_1c.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MinimalOrbitRepresentatives
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MinimalOrbitRepresentatives
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:05:51.972884+00:00
-- url     : https://prove2.me/theorems/1c4b4e56-d07a-5ff6-889b-28b78cce778d
-- title:
--   Minimal Orbit Representatives
-- statement:
--   Definitions and structural lemmas for Minimal Orbit Representatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/MinimalOrbitRepresentatives.lean

import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Definitions.hex_81.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Exbasis
import Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_DetPull
import Definitions.hex_e5.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hnf
import Definitions.hex_6e.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Nearvec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped Pointwise


