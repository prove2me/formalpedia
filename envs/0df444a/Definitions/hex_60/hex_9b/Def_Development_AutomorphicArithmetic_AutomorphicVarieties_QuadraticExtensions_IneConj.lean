-- Prove2me | Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneConj
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneConj
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:25:07.12337+00:00
-- url     : https://prove2.me/theorems/609b4541-d0f6-5b2c-b847-2a41fc5277ca
-- title:
--   Ine Conj
-- statement:
--   Definitions and structural lemmas for Ine Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/IneConj.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_46.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PartsConj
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


