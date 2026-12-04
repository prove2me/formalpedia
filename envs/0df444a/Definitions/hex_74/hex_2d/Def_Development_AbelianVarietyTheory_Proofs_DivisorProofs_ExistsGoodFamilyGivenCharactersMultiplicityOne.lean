-- Prove2me | Definitions.hex_74.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodFamilyGivenCharactersMultiplicityOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodFamilyGivenCharactersMultiplicityOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:01:09.897322+00:00
-- url     : https://prove2.me/theorems/742dfc72-a65b-5ac7-bede-d2cac062845a
-- title:
--   Exists Good Family Given Characters Multiplicity One
-- statement:
--   Definitions and structural lemmas for Exists Good Family Given Characters Multiplicity One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGoodFamilyGivenCharactersMultiplicityOne.lean

import Mathlib
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_fa.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.L2.DIV NumberField
namespace GlobalTheory.GoodFamilyOfChars
variable {K : Type} [Field K] {G : Type} [Group G] {W : Type} [AddCommGroup W] [Module K W]
end GlobalTheory.GoodFamilyOfChars


