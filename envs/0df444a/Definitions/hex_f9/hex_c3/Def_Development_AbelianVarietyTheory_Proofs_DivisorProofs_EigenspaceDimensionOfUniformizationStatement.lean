-- Prove2me | Definitions.hex_f9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspaceDimensionOfUniformizationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspaceDimensionOfUniformizationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:14:53.482852+00:00
-- url     : https://prove2.me/theorems/f9c3bfc0-49ba-5ce7-87c5-cd201151646b
-- title:
--   Eigenspace Dimension Of Uniformization Statement
-- statement:
--   Definitions and structural lemmas for Eigenspace Dimension Of Uniformization Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenspaceDimensionOfUniformizationStatement.lean

import Mathlib
import Definitions.hex_e0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspaceDimensionOfUniformization
import Definitions.hex_87.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemEigSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT GlobalTheory.UPel.HT.LieType


