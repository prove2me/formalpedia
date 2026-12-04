-- Prove2me | Definitions.hex_b1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixTransvectionDiagonalDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixTransvectionDiagonalDecomposition
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T17:04:30.70516+00:00
-- url     : https://prove2.me/theorems/b1b45a2d-0b00-5e6f-b7ff-091e59017364
-- title:
--   Matrix Transvection Diagonal Decomposition
-- statement:
--   Definitions and structural lemmas for Matrix Transvection Diagonal Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixTransvectionDiagonalDecomposition.lean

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
namespace GlobalTheory.FormsLocus.VecGerm
end GlobalTheory.FormsLocus.VecGerm


