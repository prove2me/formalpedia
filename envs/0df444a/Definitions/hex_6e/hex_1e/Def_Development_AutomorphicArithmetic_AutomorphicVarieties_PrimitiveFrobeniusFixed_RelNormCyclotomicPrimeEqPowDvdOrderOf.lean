-- Prove2me | Definitions.hex_6e.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_RelNormCyclotomicPrimeEqPowDvdOrderOf
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_RelNormCyclotomicPrimeEqPowDvdOrderOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:43:41.428116+00:00
-- url     : https://prove2.me/theorems/6e1e4120-a1c5-5327-8d03-1e962c4cd157
-- title:
--   Rel Norm Cyclotomic Prime Eq Pow Dvd Order Of
-- statement:
--   Definitions and structural lemmas for Rel Norm Cyclotomic Prime Eq Pow Dvd Order Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PrimitiveFrobeniusFixed/RelNormCyclotomicPrimeEqPowDvdOrderOf.lean

import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_IsAdmissiblePrimeListNil
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Ideal.Norm.RelNorm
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


