-- Prove2me | Definitions.hex_f7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConsecutiveVeryAmplePowersRelAmpleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConsecutiveVeryAmplePowersRelAmpleStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:50:44.935667+00:00
-- url     : https://prove2.me/theorems/f70ec39a-f7e0-52b6-97b7-d5ee35f4f7e4
-- title:
--   Exists Consecutive Very Ample Powers Rel Ample Statement
-- statement:
--   Definitions and structural lemmas for Exists Consecutive Very Ample Powers Rel Ample Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConsecutiveVeryAmplePowersRelAmpleStatement.lean

import Mathlib
import Definitions.hex_82.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConsecutiveVeryAmplePowersRelAmple
import Definitions.hex_a7.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseIdealIdeal
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.FormalAlg GlobalTheory.Degen.FormalEmb


