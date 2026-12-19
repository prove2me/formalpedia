-- Prove2me | Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerDualVanishesOfStrictStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerDualVanishesOfStrictStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T17:44:37.342703+00:00
-- url     : https://prove2.me/theorems/511c668f-3e68-595b-906e-146a10fac9a2
-- title:
--   Ordinary Selmer Dual Vanishes Of Strict Statement
-- statement:
--   Definitions and structural lemmas for Ordinary Selmer Dual Vanishes Of Strict Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OrdinarySelmerDualVanishesOfStrictStatement.lean

import Mathlib
import Definitions.hex_0e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrdinarySelmerDualVanishesOfStrict
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix


