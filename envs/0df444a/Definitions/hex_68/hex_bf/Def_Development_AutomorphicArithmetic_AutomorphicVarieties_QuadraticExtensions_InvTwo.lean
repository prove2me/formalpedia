-- Prove2me | Definitions.hex_68.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_InvTwo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_InvTwo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:34:56.069813+00:00
-- url     : https://prove2.me/theorems/68bff8b5-9c65-5645-b60d-062244f64e74
-- title:
--   Inv Two
-- statement:
--   Definitions and structural lemmas for Inv Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/InvTwo.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_67.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ExtTwo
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


