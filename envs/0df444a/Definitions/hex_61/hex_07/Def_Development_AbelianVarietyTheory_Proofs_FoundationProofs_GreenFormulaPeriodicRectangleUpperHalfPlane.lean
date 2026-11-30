-- Prove2me | Definitions.hex_61.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenFormulaPeriodicRectangleUpperHalfPlane
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_GreenFormulaPeriodicRectangleUpperHalfPlane
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:55:17.85414+00:00
-- url     : https://prove2.me/theorems/6107ed1f-5379-5488-acae-2fcc5830fdf3
-- title:
--   Green Formula Periodic Rectangle Upper Half Plane
-- statement:
--   Definitions and structural lemmas for Green Formula Periodic Rectangle Upper Half Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/GreenFormulaPeriodicRectangleUpperHalfPlane.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
namespace GlobalTheory
open scoped Interval
end GlobalTheory


