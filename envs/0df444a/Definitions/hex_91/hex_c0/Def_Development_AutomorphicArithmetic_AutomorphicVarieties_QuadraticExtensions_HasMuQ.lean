-- Prove2me | Definitions.hex_91.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_HasMuQ
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_HasMuQ
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:29:54.61463+00:00
-- url     : https://prove2.me/theorems/91c0b237-90da-5c17-a950-f4198d41ef86
-- title:
--   Has Mu Q
-- statement:
--   Definitions and structural lemmas for Has Mu Q, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/HasMuQ.lean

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


