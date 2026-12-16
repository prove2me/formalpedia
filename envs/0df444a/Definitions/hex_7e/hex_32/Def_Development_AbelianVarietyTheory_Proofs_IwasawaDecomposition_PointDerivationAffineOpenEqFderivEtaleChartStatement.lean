-- Prove2me | Definitions.hex_7e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDerivationAffineOpenEqFderivEtaleChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDerivationAffineOpenEqFderivEtaleChartStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:11:45.97667+00:00
-- url     : https://prove2.me/theorems/7e32cc74-a1ab-5277-9d89-e168aa71687b
-- title:
--   Point Derivation Affine Open Eq Fderiv Etale Chart Statement
-- statement:
--   Definitions and structural lemmas for Point Derivation Affine Open Eq Fderiv Etale Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PointDerivationAffineOpenEqFderivEtaleChartStatement.lean

import Mathlib
import Definitions.hex_58.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDerivationAffineOpenEqFderivEtaleChart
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


