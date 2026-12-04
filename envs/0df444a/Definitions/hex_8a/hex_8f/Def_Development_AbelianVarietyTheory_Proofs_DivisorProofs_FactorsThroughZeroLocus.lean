-- Prove2me | Definitions.hex_8a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorsThroughZeroLocus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorsThroughZeroLocus
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:33:26.150503+00:00
-- url     : https://prove2.me/theorems/8a8fff58-ac45-5c62-8419-3d1809daf10a
-- title:
--   Factors Through Zero Locus
-- statement:
--   Definitions and structural lemmas for Factors Through Zero Locus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorsThroughZeroLocus.lean

import Mathlib
import Definitions.hex_c1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixInductionTransvectionDiagonal
import Mathlib
import Definitions.hex_a3.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecOfSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv


