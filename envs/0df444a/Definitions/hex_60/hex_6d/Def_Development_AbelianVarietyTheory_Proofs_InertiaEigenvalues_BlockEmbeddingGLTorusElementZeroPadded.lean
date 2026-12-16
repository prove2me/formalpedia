-- Prove2me | Definitions.hex_60.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockEmbeddingGLTorusElementZeroPadded
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockEmbeddingGLTorusElementZeroPadded
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:43:25.087662+00:00
-- url     : https://prove2.me/theorems/606d1be8-17c1-5cd9-a6bb-9b3f569c9543
-- title:
--   Block Embedding GLTorus Element Zero Padded
-- statement:
--   Definitions and structural lemmas for Block Embedding GLTorus Element Zero Padded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockEmbeddingGLTorusElementZeroPadded.lean

import Mathlib
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadNatZero
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.JSW
namespace GlobalTheory.JSW
section Block
variable {R S : Type} [CommRing R] [CommRing S] {j n : ℕ}
end Block
end GlobalTheory.JSW


