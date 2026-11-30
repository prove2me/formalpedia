-- Prove2me | Definitions.hex_45.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueTopFactorThroughBottomStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueTopFactorThroughBottomStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:48:48.766259+00:00
-- url     : https://prove2.me/theorems/453c3900-6cf0-4d30-8191-364454d8eb6b
-- title:
--   Residue Top Factor Through Bottom Statement
-- statement:
--   Definitions and structural lemmas for Residue Top Factor Through Bottom Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ResidueTopFactorThroughBottomStatement.lean

import Mathlib
import Definitions.hex_ab.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidueTopFactorThroughBottom
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators


