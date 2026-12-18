-- Prove2me | Definitions.hex_e2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairwiseDisjointTriangularCells
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairwiseDisjointTriangularCells
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:45:37.66836+00:00
-- url     : https://prove2.me/theorems/e2dbe59a-79ae-5830-8fd5-d12eb97d2fbf
-- title:
--   Pairwise Disjoint Triangular Cells
-- statement:
--   Definitions and structural lemmas for Pairwise Disjoint Triangular Cells, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PairwiseDisjointTriangularCells.lean

import Mathlib
import Definitions.hex_f3.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XMemOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential GlobalTheory GlobalTheory.PD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PD.XCover
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PD.XCover
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial
end GlobalTheory.PD.XCover


