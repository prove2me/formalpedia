-- Prove2me | Definitions.hex_e5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmoothWhittakerBumpAdelicGL
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmoothWhittakerBumpAdelicGL
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:52:39.117038+00:00
-- url     : https://prove2.me/theorems/e58a0484-e065-526a-92a2-cbf3c3fd0a57
-- title:
--   Exists Smooth Whittaker Bump Adelic GL
-- statement:
--   Definitions and structural lemmas for Exists Smooth Whittaker Bump Adelic GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsSmoothWhittakerBumpAdelicGL.lean

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_30.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicWhittakerEquivariantBumpMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology


