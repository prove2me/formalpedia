-- Prove2me | Definitions.hex_77.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IneTau
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IneTau
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:57.809573+00:00
-- url     : https://prove2.me/theorems/77e0af75-0581-5b89-9a1e-b988dee78433
-- title:
--   Ine Tau
-- statement:
--   Definitions and structural lemmas for Ine Tau, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/IneTau.lean

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_a3.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PlacesOfRationals_PlacesQ
import Definitions.hex_b5.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CyclotomicInertiaSpan_CycIne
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


