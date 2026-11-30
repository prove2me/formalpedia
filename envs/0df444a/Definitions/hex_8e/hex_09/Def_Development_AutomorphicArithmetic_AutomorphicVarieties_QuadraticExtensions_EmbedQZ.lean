-- Prove2me | Definitions.hex_8e.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_EmbedQZ
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_EmbedQZ
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T13:24:40.683125+00:00
-- url     : https://prove2.me/theorems/8e09a5f7-6daa-5bc2-a8f4-ad8d0d84269f
-- title:
--   Embed QZ
-- statement:
--   Definitions and structural lemmas for Embed QZ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/EmbedQZ.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
import Definitions.hex_36.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_QzInj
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


