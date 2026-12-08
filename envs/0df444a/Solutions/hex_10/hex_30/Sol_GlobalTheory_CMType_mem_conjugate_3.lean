-- Prove2me | solution 3 for GlobalTheory.CMType.mem_conjugate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:58:17.692408+00:00
-- url     : https://prove2.me/submissions/9588f8df-5849-4309-a364-297ae095a31d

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold conjugate; try unfold ComplexEmbedding.conjugate; first | tauto | simp_all | grind | aesop)
