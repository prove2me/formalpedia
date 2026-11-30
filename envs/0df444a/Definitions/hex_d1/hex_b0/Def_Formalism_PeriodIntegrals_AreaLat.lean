-- Prove2me | Definitions.hex_d1.hex_b0.Def_Formalism_PeriodIntegrals_AreaLat
-- name    : Formalism_PeriodIntegrals_AreaLat
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T02:22:23.585549+00:00
-- url     : https://prove2.me/theorems/d1b0c032-bc7d-4fd4-b955-f85461a4f642
-- title:
--   Area Lat
-- statement:
--   Definitions and structural lemmas for Area Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/AreaLat.lean

import Definitions.hex_6f.hex_e2.Def_Formalism_PeriodIntegrals_LatDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
namespace PI
def AreaLat : Prop :=
  ∀ w₁ w₂ : ℂ, ((starRingEnd ℂ) w₁ * w₂).im ≠ 0 →
    area (lat2 w₁ w₂) = |((starRingEnd ℂ) w₁ * w₂).im| ∧
    ∀ a ∈ lat2 w₁ w₂, ∀ b ∈ lat2 w₁ w₂, ∃ n : ℤ, ((starRingEnd ℂ) a * b).im = n * ((starRingEnd ℂ) w₁ * w₂).im
end PI


