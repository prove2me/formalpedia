-- Prove2me | Definitions.hex_ba.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDiagGLMemAdelicGLSupportedAtFinitePlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDiagGLMemAdelicGLSupportedAtFinitePlacesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:21:17.267653+00:00
-- url     : https://prove2.me/theorems/ba923f64-adcb-51af-b702-cb4b91ca1c7a
-- title:
--   Block Diag GLMem Adelic GLSupported At Finite Places Statement
-- statement:
--   Definitions and structural lemmas for Block Diag GLMem Adelic GLSupported At Finite Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDiagGLMemAdelicGLSupportedAtFinitePlacesStatement.lean

import Mathlib
import Definitions.hex_67.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDiagGLMemAdelicGLSupportedAtFinitePlaces
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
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


