-- Prove2me | Definitions.hex_28.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GenBUnits
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_GenBUnits
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T12:03:43.018238+00:00
-- url     : https://prove2.me/theorems/283e7598-6e45-47e8-b965-e8fa2c7145ad
-- title:
--   Gen BUnits
-- statement:
--   Definitions and structural lemmas for Gen BUnits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/GenBUnits.lean

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Definitions.hex_af.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_StickelbergerBernoulliCoeffExpansionModDenominat
import Definitions.hex_5a.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_ExistsBinomialExpansionModSq
import Definitions.hex_f0.hex_2c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_Sumicc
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


