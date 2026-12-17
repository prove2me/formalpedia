-- Prove2me | Definitions.hex_a5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityBoundedDomainModelEqMulOriginStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityBoundedDomainModelEqMulOriginStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:37:07.841361+00:00
-- url     : https://prove2.me/theorems/a500e5b0-128b-5be4-8e21-866538873a42
-- title:
--   Chern Poly Top Density Bounded Domain Model Eq Mul Origin Statement
-- statement:
--   Definitions and structural lemmas for Chern Poly Top Density Bounded Domain Model Eq Mul Origin Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityBoundedDomainModelEqMulOriginStatement.lean

import Mathlib
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityBoundedDomainModelEqMulOrigin
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix


