-- Prove2me | Definitions.hex_b7.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CharStep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_CharStep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:34:53.495067+00:00
-- url     : https://prove2.me/theorems/b736a0a9-443d-5e1e-baff-e1462141eb6a
-- title:
--   Char Step
-- statement:
--   Definitions and structural lemmas for Char Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/CharStep.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_22.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_TameGen
import Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneConj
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


