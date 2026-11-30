-- Prove2me | Definitions.hex_dd.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_LenDual
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_LenDual
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T13:37:44.085288+00:00
-- url     : https://prove2.me/theorems/ddf77203-f2dc-54c4-b1e7-11387484f8dd
-- title:
--   Len Dual
-- statement:
--   Definitions and structural lemmas for Len Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/LenDual.lean

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_36.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_QzInj
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
import Definitions.hex_50.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_QzSep
import Definitions.hex_6b.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_DualKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower


