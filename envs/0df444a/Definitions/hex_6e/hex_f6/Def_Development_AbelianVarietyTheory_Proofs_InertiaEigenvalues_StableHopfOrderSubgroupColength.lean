-- Prove2me | Definitions.hex_6e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableHopfOrderSubgroupColength
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableHopfOrderSubgroupColength
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:46:20.858924+00:00
-- url     : https://prove2.me/theorems/6ef66727-3a46-5f33-8171-dbbb6a119940
-- title:
--   Stable Hopf Order Subgroup Colength
-- statement:
--   Definitions and structural lemmas for Stable Hopf Order Subgroup Colength, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableHopfOrderSubgroupColength.lean

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ae.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjLowUni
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
namespace GlobalTheory.SchurExt
open Matrix
end GlobalTheory.SchurExt


