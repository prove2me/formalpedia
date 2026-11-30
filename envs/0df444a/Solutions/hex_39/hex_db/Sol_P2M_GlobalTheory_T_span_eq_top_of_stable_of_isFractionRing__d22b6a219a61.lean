-- Prove2me | solution 1 for P2M_GlobalTheory_T_span_eq_top_of_stable_of_isFractionRing__d22b6a219a61
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:51.182721+00:00
-- url     : https://prove2.me/submissions/3dceedb4-13ef-4a66-ae75-ed698be63cd7

import Mathlib
import Definitions.hex_f4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfStableOfIsFractionRing
import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_07.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfStableOfIsFractionRingStatement
import Theorems.hex_2b.hex_9e.Thm_GlobalTheory_span_eq_top_of_stable_of_isFractionRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k F K : Type) [Field k] [Field F] [Field K] [Algebra k K] [Algebra F K] [FiniteDimensional F K] (B : Subalgebra k K) [IsFractionRing B K] (W : Type) [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower F K W] (S : Set W), (∀ c ∈ B, ∀ w ∈ S, (c : K) • w ∈ S) → Submodule.span K S = ⊤ → Submodule.span F S = ⊤ := by
  first | (exact @GlobalTheory.span_eq_top_of_stable_of_isFractionRing) | (exact GlobalTheory.span_eq_top_of_stable_of_isFractionRing) | (intros; apply GlobalTheory.span_eq_top_of_stable_of_isFractionRing  <;> assumption)
end _root_.GlobalTheory.T
