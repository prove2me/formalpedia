-- Prove2me | solution 2 for GlobalTheory.CMType.mem_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:37.33276+00:00
-- url     : https://prove2.me/submissions/75901345-0920-4c4c-ba73-391678d154be

import Mathlib
import Definitions.hex_51.hex_29.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemIffConjugateNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped ComplexConjugate
open GlobalTheory
open GlobalTheory.CMType
variable {E : Type*} [Field E]
theorem solution (Φ : CMType E) (τ : E →+* ℂ) :
    τ ∈ Φ.conjugate ↔ ComplexEmbedding.conjugate τ ∈ Φ := by 
  exact Iff.rfl
