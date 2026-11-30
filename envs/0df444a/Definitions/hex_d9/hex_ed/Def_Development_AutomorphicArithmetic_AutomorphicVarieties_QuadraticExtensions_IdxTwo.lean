-- Prove2me | Definitions.hex_d9.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IdxTwo
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IdxTwo
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:42:13.196138+00:00
-- url     : https://prove2.me/theorems/d9edaac7-fbf0-5f1d-9410-66c34c5dd536
-- title:
--   Idx Two
-- statement:
--   Definitions and structural lemmas for Idx Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/IdxTwo.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_4f.hex_2f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_SqZero
import Definitions.hex_68.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_InvTwo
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


