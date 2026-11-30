-- Prove2me | Definitions.hex_a1.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSqSubMemOldformsGamma1
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlSqSubMemOldformsGamma1
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:28.434409+00:00
-- url     : https://prove2.me/theorems/a1413574-9c90-5598-91f2-cabf609f5324
-- title:
--   Hecke Ul Sq Sub Mem Oldforms Gamma1
-- statement:
--   Definitions and structural lemmas for Hecke Ul Sq Sub Mem Oldforms Gamma1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeckeUlSqSubMemOldformsGamma1.lean

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_26.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZeroStatement
import Definitions.hex_66.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformTraceToGammaOneEqHeckeUlLevelRaisingStatement
import Definitions.hex_63.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformLevelRaisingSlashSlashNebentypusStatement
import Definitions.hex_a1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusSlashOldformLevelRaisingMatrixStatement
import Definitions.hex_f0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusSlashIntDiagTwoMatrixLevelRaiseStatement
import Definitions.hex_ff.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlEqNebentypusOldformTraceSubDiagStatement
import Definitions.hex_f8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspidalAtAllCuspsSL2SlashIntMatrixStatement
import Definitions.hex_bd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormIsCuspidalAtAllCuspsSL2Statement
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGammaOneOfNebentypusCuspidalStatement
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


