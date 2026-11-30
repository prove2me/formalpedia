-- Prove2me | Definitions.hex_55.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankBase
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_RankBase
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:52:47.592587+00:00
-- url     : https://prove2.me/theorems/55a48a55-d518-59e8-9dd3-2f9f81d4a8e5
-- title:
--   Rank Base
-- statement:
--   Definitions and structural lemmas for Rank Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/NumberFieldTowers/RankBase.lean

import Mathlib
import Definitions.hex_bc.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_XTwApplyApply
import Definitions.hex_6a.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_GalOfCyc
import Definitions.hex_ee.hex_61.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbFam
import Definitions.hex_2c.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_GalTransport
import Definitions.hex_05.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_NumberFieldTowers_DinfTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.LDataCardLeFinrank UpperTheory.V.Base UpperTheory.V.Kum UpperTheory.V.Tower


