-- Prove2me | Definitions.hex_a5.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityCompHolomorphicNormSqDetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityCompHolomorphicNormSqDetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:28:37.342271+00:00
-- url     : https://prove2.me/theorems/a500d6e8-c7a4-5eb3-b2a3-fcc7f2bbc55f
-- title:
--   Chern Poly Top Density Comp Holomorphic Norm Sq Det Statement
-- statement:
--   Definitions and structural lemmas for Chern Poly Top Density Comp Holomorphic Norm Sq Det Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernPolyTopDensityCompHolomorphicNormSqDetStatement.lean

import Mathlib
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyTopDensityCompHolomorphicNormSqDet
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


