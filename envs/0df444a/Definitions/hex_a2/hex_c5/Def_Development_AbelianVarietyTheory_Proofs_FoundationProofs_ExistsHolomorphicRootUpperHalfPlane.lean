-- Prove2me | Definitions.hex_a2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlane
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHolomorphicRootUpperHalfPlane
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:51:31.496977+00:00
-- url     : https://prove2.me/theorems/a2c54376-9c2a-5468-990b-c171756ada24
-- title:
--   Exists Holomorphic Root Upper Half Plane
-- statement:
--   Definitions and structural lemmas for Exists Holomorphic Root Upper Half Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHolomorphicRootUpperHalfPlane.lean

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_dc.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRootBallOfAnalyticOrderDvdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
namespace GlobalTheory.UHPRoot
noncomputable def cen (k : ℕ) : ℂ := ((k : ℂ) + 2) * Complex.I
noncomputable def rad (k : ℕ) : ℝ := ((k : ℝ) + 2) - 1 / ((k : ℝ) + 2)
end GlobalTheory.UHPRoot


