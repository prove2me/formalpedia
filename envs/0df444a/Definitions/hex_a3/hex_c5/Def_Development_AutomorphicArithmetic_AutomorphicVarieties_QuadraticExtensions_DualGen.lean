-- Prove2me | Definitions.hex_a3.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_DualGen
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_DualGen
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:06.717255+00:00
-- url     : https://prove2.me/theorems/a3c55ec3-b277-5b27-8568-40aed937091c
-- title:
--   Dual Gen
-- statement:
--   Definitions and structural lemmas for Dual Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/QuadraticExtensions/DualGen.lean

import Definitions.hex_bc.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_ModulusAdjoinISqrtNegPrimes
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_8e.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_EmbedQZ
import Definitions.hex_92.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_QzEnd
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


