-- Prove2me | Definitions.hex_49.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeCoordTransitionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeCoordTransitionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:57:05.486485+00:00
-- url     : https://prove2.me/theorems/49a88eef-ac33-5431-9480-f2a8059b1425
-- title:
--   Eigenframe Coord Transition Statement
-- statement:
--   Definitions and structural lemmas for Eigenframe Coord Transition Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenframeCoordTransitionStatement.lean

import Mathlib
import Definitions.hex_76.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenframeCoordTransition
import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
import Definitions.hex_07.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerNonzeroIffIndependent
import Definitions.hex_36.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCoordNeZero
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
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


