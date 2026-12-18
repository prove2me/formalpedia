-- Prove2me | Definitions.hex_c3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationUniqueAmongDualMaps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationUniqueAmongDualMaps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:32.833973+00:00
-- url     : https://prove2.me/theorems/c34ee96a-c972-5e78-8f61-b56fdc0aa6df
-- title:
--   Polarization Unique Among Dual Maps
-- statement:
--   Definitions and structural lemmas for Polarization Unique Among Dual Maps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarizationUniqueAmongDualMaps.lean

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_28.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrismaticDieudonnePerfdIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.GroupBplus.Closed
end GlobalTheory.GroupBplus.Closed


