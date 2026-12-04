-- Prove2me | Definitions.hex_c3.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ValProd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ValProd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:39:30.110928+00:00
-- url     : https://prove2.me/theorems/c37ce79e-da8e-526f-877a-6ce0305be833
-- title:
--   Val Prod
-- statement:
--   Definitions and structural lemmas for Val Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/ValProd.lean

import Definitions.hex_49.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicCases_SymplecticGSp4
import Definitions.hex_6e.hex_a1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LocUnr
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement


