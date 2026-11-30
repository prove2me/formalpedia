-- Prove2me | Definitions.hex_44.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CardClDual
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CardClDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:25:43.796412+00:00
-- url     : https://prove2.me/theorems/449fbe20-43bc-5a15-aee5-d2e1ee5e0343
-- title:
--   Card Cl Dual
-- statement:
--   Definitions and structural lemmas for Card Cl Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/CardClDual.lean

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


