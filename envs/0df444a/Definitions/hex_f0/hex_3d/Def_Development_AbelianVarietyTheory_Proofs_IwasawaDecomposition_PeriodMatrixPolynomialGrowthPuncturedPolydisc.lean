-- Prove2me | Definitions.hex_f0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMatrixPolynomialGrowthPuncturedPolydisc
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodMatrixPolynomialGrowthPuncturedPolydisc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T19:03:39.116634+00:00
-- url     : https://prove2.me/theorems/f03dacb8-c964-5f77-a692-c39eb3bd52b3
-- title:
--   Period Matrix Polynomial Growth Punctured Polydisc
-- statement:
--   Definitions and structural lemmas for Period Matrix Polynomial Growth Punctured Polydisc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PeriodMatrixPolynomialGrowthPuncturedPolydisc.lean

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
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
namespace GlobalTheory
end GlobalTheory


