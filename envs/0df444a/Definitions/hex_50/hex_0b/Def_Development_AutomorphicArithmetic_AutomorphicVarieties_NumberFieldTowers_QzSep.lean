-- Prove2me | Definitions.hex_50.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_QzSep
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_QzSep
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:10.899249+00:00
-- url     : https://prove2.me/theorems/500bb53f-c89f-4ec7-b844-09783b1e717b
-- title:
--   Qz Sep
-- statement:
--   Definitions and structural lemmas for Qz Sep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/QzSep.lean

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_36.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AdditiveValuationNorms_QzInj
import Definitions.hex_26.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_ZmodToQZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower


