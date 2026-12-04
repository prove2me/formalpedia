-- Prove2me | Definitions.hex_9f.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MinimalVectorStabilizerProperty
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MinimalVectorStabilizerProperty
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:05:52.52429+00:00
-- url     : https://prove2.me/theorems/9f6b6b2b-558c-5ed9-9b26-0458e4e7b1c8
-- title:
--   Minimal Vector Stabilizer Property
-- statement:
--   Definitions and structural lemmas for Minimal Vector Stabilizer Property, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/MinimalVectorStabilizerProperty.lean

import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Definitions.hex_3f.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Locfin
import Definitions.hex_81.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Exbasis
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


