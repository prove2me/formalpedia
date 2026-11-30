-- Prove2me | Definitions.hex_c3.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ShiftMap
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ShiftMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:15:35.338651+00:00
-- url     : https://prove2.me/theorems/c37b0374-2b36-435c-b9c4-421f5d3af2ff
-- title:
--   Shift Map
-- statement:
--   Definitions and structural lemmas for Shift Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ShiftMap.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
def UpperTheory.Reformulated.B.ShiftMap.shift {G H : Type} [Group G] [Group H] (p : G →* H) :
    G →* ((H → ℂ) →ₗ[ℂ] (H → ℂ)) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun z => (p g)⁻¹ * z)
  map_one' := by
    ext φ z
    simp [LinearMap.funLeft]
  map_mul' g h := by
    ext φ z
    simp [LinearMap.funLeft, mul_assoc]


