-- Prove2me | Definitions.hex_d1.hex_fb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_AdmissiblePrimeNotDvdOrderOfAndNotDvdLevel
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_AdmissiblePrimeNotDvdOrderOfAndNotDvdLevel
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:54:35.808621+00:00
-- url     : https://prove2.me/theorems/d1fbc159-c865-5b29-a1d7-95c867b973a1
-- title:
--   Admissible Prime Not Dvd Order Of And Not Dvd Level
-- statement:
--   Definitions and structural lemmas for Admissible Prime Not Dvd Order Of And Not Dvd Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/AdmissiblePrimeNotDvdOrderOfAndNotDvdLevel.lean

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.Odd UpperTheory.V.Stick UpperTheory.V.ML
open scoped nonZeroDivisors Pointwise


