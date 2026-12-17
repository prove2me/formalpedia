-- Prove2me | Definitions.hex_61.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerMatricesLowerTriangularStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerMatricesLowerTriangularStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:01:34.115603+00:00
-- url     : https://prove2.me/theorems/619a89a6-9322-58eb-9497-4a9c15b334c0
-- title:
--   Plucker Matrices Lower Triangular Statement
-- statement:
--   Definitions and structural lemmas for Plucker Matrices Lower Triangular Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerMatricesLowerTriangularStatement.lean

import Mathlib
import Definitions.hex_7d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerMatricesLowerTriangular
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


