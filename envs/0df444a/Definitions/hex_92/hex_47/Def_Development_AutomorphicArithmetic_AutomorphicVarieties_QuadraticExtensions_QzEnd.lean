-- Prove2me | Definitions.hex_92.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_QzEnd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_QzEnd
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:25:48.854263+00:00
-- url     : https://prove2.me/theorems/924747b6-aebd-5098-bb87-ccfd4b585eb3
-- title:
--   Qz End
-- statement:
--   Definitions and structural lemmas for Qz End, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/QzEnd.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_f7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_QzBasic
import Mathlib.NumberTheory.Padics.ProperSpace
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


