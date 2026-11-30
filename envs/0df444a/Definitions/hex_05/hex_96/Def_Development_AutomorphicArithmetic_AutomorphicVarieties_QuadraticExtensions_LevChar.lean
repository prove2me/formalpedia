-- Prove2me | Definitions.hex_05.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevChar
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevChar
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:25:34.340832+00:00
-- url     : https://prove2.me/theorems/05963639-f178-56bd-aa62-40902f48d3ce
-- title:
--   Lev Char
-- statement:
--   Definitions and structural lemmas for Lev Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/LevChar.lean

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


