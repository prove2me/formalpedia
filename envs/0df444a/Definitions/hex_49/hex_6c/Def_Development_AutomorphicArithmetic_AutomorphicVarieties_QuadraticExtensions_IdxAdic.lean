-- Prove2me | Definitions.hex_49.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IdxAdic
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IdxAdic
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:24:53.672858+00:00
-- url     : https://prove2.me/theorems/496ca1f6-b751-5e42-a821-e058a25add95
-- title:
--   Idx Adic
-- statement:
--   Definitions and structural lemmas for Idx Adic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/IdxAdic.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_6d.hex_7f.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_Generate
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


