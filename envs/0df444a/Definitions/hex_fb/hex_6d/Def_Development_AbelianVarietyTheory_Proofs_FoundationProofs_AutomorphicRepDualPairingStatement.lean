-- Prove2me | Definitions.hex_fb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepDualPairingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepDualPairingStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T16:30:53.848133+00:00
-- url     : https://prove2.me/theorems/fb6dd878-f87c-5962-9f1b-494af476c19c
-- title:
--   Automorphic Rep Dual Pairing Statement
-- statement:
--   Definitions and structural lemmas for Automorphic Rep Dual Pairing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AutomorphicRepDualPairingStatement.lean

import Mathlib
import Definitions.hex_88.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AutomorphicRepDualPairing
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology


