-- Prove2me | Definitions.hex_0c.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_KerTwo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_KerTwo
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:33:31.912453+00:00
-- url     : https://prove2.me/theorems/0c84e8d6-e261-59af-86bd-f991b0e4e672
-- title:
--   Ker Two
-- statement:
--   Definitions and structural lemmas for Ker Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/KerTwo.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_18.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_SubqLen
import Definitions.hex_2d.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_CocycleZeroMemInvariants
import Definitions.hex_a4.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_KerResSmul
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


