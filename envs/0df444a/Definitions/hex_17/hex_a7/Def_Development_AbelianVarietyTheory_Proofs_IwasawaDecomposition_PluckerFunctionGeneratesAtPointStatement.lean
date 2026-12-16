-- Prove2me | Definitions.hex_17.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionGeneratesAtPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionGeneratesAtPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:57:28.316495+00:00
-- url     : https://prove2.me/theorems/17a78792-b8dc-591c-b420-be38020f058e
-- title:
--   Plucker Function Generates At Point Statement
-- statement:
--   Definitions and structural lemmas for Plucker Function Generates At Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PluckerFunctionGeneratesAtPointStatement.lean

import Mathlib
import Definitions.hex_fe.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerFunctionGeneratesAtPoint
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


