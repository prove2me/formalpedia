-- Prove2me | Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:25:53.006641+00:00
-- url     : https://prove2.me/theorems/3cedbf6f-7ac9-5a4a-a74c-1806d4843e60
-- title:
--   Polynomial Growth Upper Half Log
-- statement:
--   Definitions and structural lemmas for Polynomial Growth Upper Half Log, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialGrowthUpperHalfLog.lean

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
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
namespace GlobalTheory.UpperGrowth
open Complex
open scoped ComplexConjugate
noncomputable def qf (w : ℂ) : ℝ := (1 + ‖w‖ ^ 2) / w.im
end GlobalTheory.UpperGrowth
namespace GlobalTheory.UpperGrowth
open Complex
open scoped ComplexConjugate
noncomputable def cay (ζ : ℂ) : ℂ := (ζ - 1) / (ζ + 1)
end GlobalTheory.UpperGrowth
namespace GlobalTheory.UpperGrowth
open Complex
end GlobalTheory.UpperGrowth
namespace GlobalTheory
end GlobalTheory


