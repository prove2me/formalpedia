-- Prove2me | Definitions.hex_4b.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_DinfTors
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_DinfTors
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T13:25:46.973379+00:00
-- url     : https://prove2.me/theorems/4bb68528-ab22-53f6-9bf5-b6cd72bb8dc1
-- title:
--   Dinf Tors
-- statement:
--   Definitions and structural lemmas for Dinf Tors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/DinfTors.lean

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_59.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DinfNil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower


