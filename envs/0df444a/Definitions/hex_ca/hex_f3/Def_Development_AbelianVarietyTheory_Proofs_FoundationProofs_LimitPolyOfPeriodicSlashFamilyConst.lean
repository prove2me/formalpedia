-- Prove2me | Definitions.hex_ca.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LimitPolyOfPeriodicSlashFamilyConst
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LimitPolyOfPeriodicSlashFamilyConst
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T16:16:56.844764+00:00
-- url     : https://prove2.me/theorems/caf39aae-5d90-510d-a9d8-9a77fd7e5610
-- title:
--   Limit Poly Of Periodic Slash Family Const
-- statement:
--   Definitions and structural lemmas for Limit Poly Of Periodic Slash Family Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LimitPolyOfPeriodicSlashFamilyConst.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_d8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionPropertiesStatement
import Definitions.hex_88.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalPolyDegreeSlashAction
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
namespace GlobalTheory.HeckeFamilyMatrices.QConst
open Filter Topology
end GlobalTheory.HeckeFamilyMatrices.QConst


