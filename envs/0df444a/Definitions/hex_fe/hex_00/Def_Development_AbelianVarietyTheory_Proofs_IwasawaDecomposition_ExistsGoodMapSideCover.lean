-- Prove2me | Definitions.hex_fe.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapSideCover
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapSideCover
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T21:58:04.771574+00:00
-- url     : https://prove2.me/theorems/fe0019bf-b18e-5cec-a0d3-d881d1b844b4
-- title:
--   Exists Good Map Side Cover
-- statement:
--   Definitions and structural lemmas for Exists Good Map Side Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGoodMapSideCover.lean

import Mathlib
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.LvCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
end GlobalTheory.LvCover


