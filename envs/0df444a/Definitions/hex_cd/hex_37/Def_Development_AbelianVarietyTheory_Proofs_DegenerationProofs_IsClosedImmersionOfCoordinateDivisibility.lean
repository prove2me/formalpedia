-- Prove2me | Definitions.hex_cd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionOfCoordinateDivisibility
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T16:20:40.09999+00:00
-- url     : https://prove2.me/theorems/cd370d9c-e21e-58c8-9f39-61d32d8bc6cd
-- title:
--   Is Closed Immersion Of Coordinate Divisibility
-- statement:
--   Definitions and structural lemmas for Is Closed Immersion Of Coordinate Divisibility, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/IsClosedImmersionOfCoordinateDivisibility.lean

import Mathlib
import Definitions.hex_78.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsHomOpenPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH
namespace GlobalTheory.ZH.RatModel
open GlobalTheory.Points
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {H : LB M.Z} {d : H.ι → Ω}
  {J : Type} {σ : J → H.Sec} {t : J → Ω}
end GlobalTheory.ZH.RatModel


