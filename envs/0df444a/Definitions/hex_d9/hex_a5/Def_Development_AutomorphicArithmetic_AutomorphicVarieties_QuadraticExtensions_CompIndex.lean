-- Prove2me | Definitions.hex_d9.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CompIndex
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CompIndex
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:42:42.798982+00:00
-- url     : https://prove2.me/theorems/d9a588ce-ca49-5cda-a305-516c0dce1e3b
-- title:
--   Comp Index
-- statement:
--   Definitions and structural lemmas for Comp Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/CompIndex.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbBasic
import Definitions.hex_6e.hex_8d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_GalAut
import Definitions.hex_bf.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GalCharBasic
import Definitions.hex_05.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_LevChar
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


