-- Prove2me | Definitions.hex_dc.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsDictionaryAtEmbeddingOverRealPlace
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JumpsDictionaryAtEmbeddingOverRealPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:57:43.431565+00:00
-- url     : https://prove2.me/theorems/dc4cc6fd-ac81-5d19-972d-1db57edfdeb0
-- title:
--   Jumps Dictionary At Embedding Over Real Place
-- statement:
--   Definitions and structural lemmas for Jumps Dictionary At Embedding Over Real Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JumpsDictionaryAtEmbeddingOverRealPlace.lean

import Mathlib
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
noncomputable section
namespace GlobalTheory.JumpDictRec
open GlobalTheory.JumpDictionaryFoundation
end GlobalTheory.JumpDictRec
end


