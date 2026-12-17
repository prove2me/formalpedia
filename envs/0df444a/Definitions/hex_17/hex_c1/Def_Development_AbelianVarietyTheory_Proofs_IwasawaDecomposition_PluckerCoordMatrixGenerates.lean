-- Prove2me | Definitions.hex_17.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordMatrixGenerates
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordMatrixGenerates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:36:36.305338+00:00
-- url     : https://prove2.me/theorems/17c16cde-fb59-55a8-8076-56cffbc6dd8e
-- title:
--   Plucker Coord Matrix Generates
-- statement:
--   Definitions and structural lemmas for Plucker Coord Matrix Generates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerCoordMatrixGenerates.lean

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_87.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordChangeStableStatement
import Definitions.hex_17.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerRegularImpliesGenerationStatement
import Definitions.hex_61.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerMatricesLowerTriangularStatement
import Definitions.hex_49.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeCoordTransitionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagAmple.PlkLoc
end GlobalTheory.FlagAmple.PlkLoc


