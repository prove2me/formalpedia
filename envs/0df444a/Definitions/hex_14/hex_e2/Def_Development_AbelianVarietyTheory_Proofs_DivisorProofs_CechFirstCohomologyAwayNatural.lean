-- Prove2me | Definitions.hex_14.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechFirstCohomologyAwayNatural
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechFirstCohomologyAwayNatural
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T10:05:20.782702+00:00
-- url     : https://prove2.me/theorems/14e28e55-25f7-5a39-8bcb-e149ca5cef6e
-- title:
--   Cech First Cohomology Away Natural
-- statement:
--   Definitions and structural lemmas for Cech First Cohomology Away Natural, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechFirstCohomologyAwayNatural.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_b0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CechAway
end GlobalTheory.CechAway


