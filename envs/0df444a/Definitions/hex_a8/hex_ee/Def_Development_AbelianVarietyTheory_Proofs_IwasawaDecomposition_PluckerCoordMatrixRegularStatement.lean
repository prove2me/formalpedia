-- Prove2me | Definitions.hex_a8.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordMatrixRegularStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordMatrixRegularStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:14:06.111163+00:00
-- url     : https://prove2.me/theorems/a8ee1541-b856-5e10-b2d9-0ec33f695e58
-- title:
--   Plucker Coord Matrix Regular Statement
-- statement:
--   Definitions and structural lemmas for Plucker Coord Matrix Regular Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerCoordMatrixRegularStatement.lean

import Mathlib
import Definitions.hex_fc.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordMatrixRegular
import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNonzeroLocusSecOfRat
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


