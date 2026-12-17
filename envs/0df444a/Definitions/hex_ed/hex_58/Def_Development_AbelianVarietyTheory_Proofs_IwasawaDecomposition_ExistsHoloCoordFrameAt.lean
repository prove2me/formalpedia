-- Prove2me | Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHoloCoordFrameAt
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHoloCoordFrameAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:53:28.701387+00:00
-- url     : https://prove2.me/theorems/ed581a0e-4364-538c-b330-5bb0f2f9ec33
-- title:
--   Exists Holo Coord Frame At
-- statement:
--   Definitions and structural lemmas for Exists Holo Coord Frame At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHoloCoordFrameAt.lean

import Mathlib
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieBase
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
import Definitions.hex_72.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointStalkFrameVectorsEqStatement
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicEigenvectorCoordinatesHolomorphicUniforStatement
import Definitions.hex_e5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineLieEigenFrameNearComplexPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.LieBase
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts
open scoped Topology
open ReciprocityTheory.L2DbarEstimates (V)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieBase
end GlobalTheory.LieBase


