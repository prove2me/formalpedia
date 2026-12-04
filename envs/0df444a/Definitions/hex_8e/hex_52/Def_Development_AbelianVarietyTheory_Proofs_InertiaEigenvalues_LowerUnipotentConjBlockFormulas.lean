-- Prove2me | Definitions.hex_8e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LowerUnipotentConjBlockFormulas
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:13.583369+00:00
-- url     : https://prove2.me/theorems/8e52a5ee-c5a8-534a-af2c-cc56b9721888
-- title:
--   Lower Unipotent Conj Block Formulas
-- statement:
--   Definitions and structural lemmas for Lower Unipotent Conj Block Formulas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LowerUnipotentConjBlockFormulas.lean

import Mathlib
import Definitions.hex_6e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableHopfOrderSubgroupColength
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


