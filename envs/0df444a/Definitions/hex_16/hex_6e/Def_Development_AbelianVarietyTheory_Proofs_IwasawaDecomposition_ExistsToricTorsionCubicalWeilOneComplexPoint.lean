-- Prove2me | Definitions.hex_16.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsToricTorsionCubicalWeilOneComplexPoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsToricTorsionCubicalWeilOneComplexPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:28:07.345508+00:00
-- url     : https://prove2.me/theorems/166e04a9-6212-590a-8476-2d595c8e22e3
-- title:
--   Exists Toric Torsion Cubical Weil One Complex Point
-- statement:
--   Definitions and structural lemmas for Exists Toric Torsion Cubical Weil One Complex Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsToricTorsionCubicalWeilOneComplexPoint.lean

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_ab.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsToricTorsionCubWeilOne
import Definitions.hex_fe.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_Laws3
import Definitions.hex_8a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyFamilyUnifIffUnifAt
import Definitions.hex_b2.hex_22.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_ExistsIsAddFundamentalDomain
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
namespace GlobalTheory.FibTors
open GlobalTheory.Models GlobalTheory.UU
end GlobalTheory.FibTors


