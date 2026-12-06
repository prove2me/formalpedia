-- Prove2me | Definitions.hex_a9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseElementNegativeAtTwoEmbeddings
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseElementNegativeAtTwoEmbeddings
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T17:48:42.810394+00:00
-- url     : https://prove2.me/theorems/a983771d-74f1-536c-82fa-e629f0791adf
-- title:
--   Exists Base Element Negative At Two Embeddings
-- statement:
--   Definitions and structural lemmas for Exists Base Element Negative At Two Embeddings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBaseElementNegativeAtTwoEmbeddings.lean

import Mathlib
import Definitions.hex_dd.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalIffEtaProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.QuadSigns
section Field
variable {L : Type} [Field L] [NumberField L]
end Field
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end GlobalTheory.QuadSigns
namespace GlobalTheory.QuadSigns
open scoped TensorProduct
end GlobalTheory.QuadSigns


