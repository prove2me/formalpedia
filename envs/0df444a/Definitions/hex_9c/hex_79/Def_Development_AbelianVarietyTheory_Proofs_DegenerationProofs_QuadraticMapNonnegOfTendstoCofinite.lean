-- Prove2me | Definitions.hex_9c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QuadraticMapNonnegOfTendstoCofinite
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_QuadraticMapNonnegOfTendstoCofinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:50:23.624411+00:00
-- url     : https://prove2.me/theorems/9c795b04-25f3-58c1-a212-9aae0f5793fd
-- title:
--   Quadratic Map Nonneg Of Tendsto Cofinite
-- statement:
--   Definitions and structural lemmas for Quadratic Map Nonneg Of Tendsto Cofinite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/QuadraticMapNonnegOfTendstoCofinite.lean

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
noncomputable section
namespace GlobalTheory.ZH
namespace RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω}
end RatModel
namespace ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
end ThetaSys
end GlobalTheory.ZH
end


