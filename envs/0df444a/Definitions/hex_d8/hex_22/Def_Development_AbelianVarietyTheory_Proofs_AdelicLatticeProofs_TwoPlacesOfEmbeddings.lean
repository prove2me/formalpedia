-- Prove2me | Definitions.hex_d8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TwoPlacesOfEmbeddings
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TwoPlacesOfEmbeddings
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:41.746795+00:00
-- url     : https://prove2.me/theorems/d822ef71-3e48-41a0-a738-94f19ff5bb0a
-- title:
--   Two Places Of Embeddings
-- statement:
--   Definitions and structural lemmas for Two Places Of Embeddings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/TwoPlacesOfEmbeddings.lean

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_02.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTwoPlacesOverOfIsSquareLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
namespace GlobalTheory.CNorm
end GlobalTheory.CNorm


