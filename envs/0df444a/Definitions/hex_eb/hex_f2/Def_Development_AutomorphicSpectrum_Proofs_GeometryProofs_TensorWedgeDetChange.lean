-- Prove2me | Definitions.hex_eb.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorWedgeDetChange
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TensorWedgeDetChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T14:49:55.709954+00:00
-- url     : https://prove2.me/theorems/ebf20497-ea9f-50dc-8e9d-69deb43a2ca5
-- title:
--   Tensor Wedge Det Change
-- statement:
--   Definitions and structural lemmas for Tensor Wedge Det Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TensorWedgeDetChange.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_ef.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.TopWedge
end GlobalTheory.CompanionTheory.Ar.TopWedge


