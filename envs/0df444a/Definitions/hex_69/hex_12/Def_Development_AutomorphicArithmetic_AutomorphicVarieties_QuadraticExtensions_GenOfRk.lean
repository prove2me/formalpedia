-- Prove2me | Definitions.hex_69.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GenOfRk
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_GenOfRk
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T13:40:56.379402+00:00
-- url     : https://prove2.me/theorems/6912094a-a88e-5bb0-aae7-587e04743735
-- title:
--   Gen Of Rk
-- statement:
--   Definitions and structural lemmas for Gen Of Rk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/GenOfRk.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_a3.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_DualGen
import Definitions.hex_f7.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_QzBasic
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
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


