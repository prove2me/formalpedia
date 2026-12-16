-- Prove2me | Definitions.hex_b5.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundBlocksOfBlockDiagonalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundBlocksOfBlockDiagonalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:30:26.854483+00:00
-- url     : https://prove2.me/theorems/b5db2c49-76d2-5f01-b382-2b7d0b04742c
-- title:
--   Mumford Good Growth Bound Blocks Of Block Diagonal Statement
-- statement:
--   Definitions and structural lemmas for Mumford Good Growth Bound Blocks Of Block Diagonal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MumfordGoodGrowthBoundBlocksOfBlockDiagonalStatement.lean

import Mathlib
import Definitions.hex_60.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MumfordGoodGrowthBoundBlocksOfBlockDiagonal
import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_c4.hex_5c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgePeriodGram
import Definitions.hex_80.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeChartBoundsOfSchurLemW
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open Matrix
open scoped ComplexOrder Topology


