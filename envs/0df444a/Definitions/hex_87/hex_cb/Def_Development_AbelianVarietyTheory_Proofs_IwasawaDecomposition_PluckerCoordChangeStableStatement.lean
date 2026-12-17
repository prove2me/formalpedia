-- Prove2me | Definitions.hex_87.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordChangeStableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordChangeStableStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:01:01.082565+00:00
-- url     : https://prove2.me/theorems/87cb2209-d35e-5d6b-95a2-3c145ddfa4ae
-- title:
--   Plucker Coord Change Stable Statement
-- statement:
--   Definitions and structural lemmas for Plucker Coord Change Stable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerCoordChangeStableStatement.lean

import Mathlib
import Definitions.hex_36.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerCoordChangeStable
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


