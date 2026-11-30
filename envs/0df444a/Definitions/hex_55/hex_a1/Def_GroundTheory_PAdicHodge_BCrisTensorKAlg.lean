-- Prove2me | Definitions.hex_55.hex_a1.Def_GroundTheory_PAdicHodge_BCrisTensorKAlg
-- name    : GroundTheory_PAdicHodge_BCrisTensorKAlg
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:47.802633+00:00
-- url     : https://prove2.me/theorems/55a1de63-6d82-4a53-87e4-4d531765362c
-- title:
--   BCris Tensor KAlg
-- statement:
--   Definitions and structural lemmas for BCris Tensor KAlg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisTensorKAlg.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open Polynomial TensorProduct
section Lifts
variable {R E : Type*} [Field R] [Field E]
end Lifts
section Disjoint
variable {K₀ C E : Type*} [Field K₀] [Field C] [Field E] [Algebra K₀ C] [Algebra K₀ E]
  (j : C →ₐ[K₀] E) (F : IntermediateField K₀ E) (M N : IntermediateField K₀ C)
  (L : Type*) [Field L] [Algebra K₀ L] [Algebra L C] [IsScalarTower K₀ L C]
end Disjoint
end GroundTheory.PAdicHodge


