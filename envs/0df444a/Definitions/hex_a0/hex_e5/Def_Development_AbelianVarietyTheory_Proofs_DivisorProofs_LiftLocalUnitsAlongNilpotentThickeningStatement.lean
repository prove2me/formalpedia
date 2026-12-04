-- Prove2me | Definitions.hex_a0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLocalUnitsAlongNilpotentThickeningStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLocalUnitsAlongNilpotentThickeningStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T22:54:33.0699+00:00
-- url     : https://prove2.me/theorems/a0e55c36-c1ca-5449-8731-3b0fc88fdbf2
-- title:
--   Lift Local Units Along Nilpotent Thickening Statement
-- statement:
--   Definitions and structural lemmas for Lift Local Units Along Nilpotent Thickening Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LiftLocalUnitsAlongNilpotentThickeningStatement.lean

import Mathlib
import Definitions.hex_0f.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLocalUnitsAlongNilpotentThickening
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


