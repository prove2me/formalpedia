-- Prove2me | Definitions.hex_64.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_QzTorsionZmodEmbedding
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:21:48.732799+00:00
-- url     : https://prove2.me/theorems/64a3bd3d-6f8a-4874-bb54-0a966690e722
-- title:
--   Qz Torsion Zmod Embedding
-- statement:
--   Definitions and structural lemmas for Qz Torsion Zmod Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QzTorsionZmodEmbedding.lean

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
namespace GlobalTheory
section
variable (l : ℕ) [Fact l.Prime]
end
end GlobalTheory


