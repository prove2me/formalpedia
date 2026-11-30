-- Prove2me | Definitions.hex_a8.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:06:50.918736+00:00
-- url     : https://prove2.me/theorems/a803ec13-cb71-40ff-9e8f-89dd925deb4c
-- title:
--   Gen Iff
-- statement:
--   Definitions and structural lemmas for Gen Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/GenIff.lean

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_6e.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_GenDual
import Definitions.hex_4b.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_DinfTors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower


