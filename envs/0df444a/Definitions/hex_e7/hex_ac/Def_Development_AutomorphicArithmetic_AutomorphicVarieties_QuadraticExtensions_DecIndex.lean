-- Prove2me | Definitions.hex_e7.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_DecIndex
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_DecIndex
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:34:51.314306+00:00
-- url     : https://prove2.me/theorems/e7acd04f-1fbc-5f66-820e-9918200f4403
-- title:
--   Dec Index
-- statement:
--   Definitions and structural lemmas for Dec Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/DecIndex.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_49.hex_6c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IdxAdic
import Definitions.hex_8a.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_DecFrob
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


