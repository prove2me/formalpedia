-- Prove2me | Definitions.hex_4d.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_QuadStep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_QuadStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:49:52.207245+00:00
-- url     : https://prove2.me/theorems/4d19bb59-374d-5dca-917c-c72e2225f8cf
-- title:
--   Quad Step
-- statement:
--   Definitions and structural lemmas for Quad Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/QuadStep.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_d9.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IdxTwo
import Definitions.hex_de.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneChar
import Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneConj
import Definitions.hex_bc.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_AbBasic
import Definitions.hex_6f.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_DegBasic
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


