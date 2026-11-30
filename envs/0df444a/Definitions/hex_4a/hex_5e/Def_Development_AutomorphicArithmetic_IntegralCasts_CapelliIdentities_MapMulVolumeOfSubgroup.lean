-- Prove2me | Definitions.hex_4a.hex_5e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapMulVolumeOfSubgroup
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MapMulVolumeOfSubgroup
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T19:53:47.346043+00:00
-- url     : https://prove2.me/theorems/4a5e13d0-760b-409d-bf3b-9ba38d6438fe
-- title:
--   Map Mul Volume Of Subgroup
-- statement:
--   Definitions and structural lemmas for Map Mul Volume Of Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MapMulVolumeOfSubgroup.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
noncomputable def mulE {n : ℕ} (a x : Fin n → Fin n → ℂ) : Fin n → Fin n → ℂ :=
  Matrix.of.symm (Matrix.of a * Matrix.of x)


