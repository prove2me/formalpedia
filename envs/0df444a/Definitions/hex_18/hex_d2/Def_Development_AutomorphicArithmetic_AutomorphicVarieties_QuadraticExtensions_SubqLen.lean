-- Prove2me | Definitions.hex_18.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_SubqLen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_SubqLen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:24:22.653325+00:00
-- url     : https://prove2.me/theorems/18d28bf4-786f-52b9-bf4b-779bd15a657a
-- title:
--   Subq Len
-- statement:
--   Definitions and structural lemmas for Subq Len, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/SubqLen.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Two
open scoped Pointwise


