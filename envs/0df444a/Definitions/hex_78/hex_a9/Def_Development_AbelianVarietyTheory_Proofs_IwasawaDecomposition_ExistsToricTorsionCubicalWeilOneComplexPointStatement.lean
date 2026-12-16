-- Prove2me | Definitions.hex_78.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsToricTorsionCubicalWeilOneComplexPointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsToricTorsionCubicalWeilOneComplexPointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:59:56.910323+00:00
-- url     : https://prove2.me/theorems/78a980a1-3c8b-58fc-bc31-2e56a286e962
-- title:
--   Exists Toric Torsion Cubical Weil One Complex Point Statement
-- statement:
--   Definitions and structural lemmas for Exists Toric Torsion Cubical Weil One Complex Point Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsToricTorsionCubicalWeilOneComplexPointStatement.lean

import Mathlib
import Definitions.hex_16.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsToricTorsionCubicalWeilOneComplexPoint
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory


