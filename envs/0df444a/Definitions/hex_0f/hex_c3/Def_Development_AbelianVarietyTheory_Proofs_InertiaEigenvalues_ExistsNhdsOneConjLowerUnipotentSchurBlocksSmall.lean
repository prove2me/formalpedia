-- Prove2me | Definitions.hex_0f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:30:07.350483+00:00
-- url     : https://prove2.me/theorems/0fc387e3-05db-5be9-a11a-3b08c88eb69b
-- title:
--   Exists Nhds One Conj Lower Unipotent Schur Blocks Small
-- statement:
--   Definitions and structural lemmas for Exists Nhds One Conj Lower Unipotent Schur Blocks Small, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsNhdsOneConjLowerUnipotentSchurBlocksSmall.lean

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
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt Filter
open scoped ContDiff Topology
namespace GlobalTheory.SchurNear
variable {E : Type} [Field E] [NumberField E] {α : Type}
section Alg
variable {R T : Type} [CommRing R] [CommRing T] {m r : ℕ}
variable [TopologicalSpace R] [IsTopologicalRing R]
end Alg
end GlobalTheory.SchurNear


