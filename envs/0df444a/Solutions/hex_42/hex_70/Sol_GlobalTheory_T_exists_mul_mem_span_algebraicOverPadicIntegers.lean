-- Prove2me | solution 1 for GlobalTheory.T.exists_mul_mem_span_algebraicOverPadicIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:22:33.131107+00:00
-- url     : https://prove2.me/submissions/f5430a08-0ba2-43de-8a3e-b273a294320c

import Mathlib
import Definitions.hex_4f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegers
import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_f0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegersStatement
import Theorems.hex_7d.hex_76.Thm_GlobalTheory_K5_ReprSpan_exists_mul_mem_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω →
    ∀ b ∈ Subfield.closure (Set.range (algebraMap (O0 p) Ω) ∪ {x | IsAlgZp p x}),
    ∃ g : O0 p, g ≠ 0 ∧ algebraMap (O0 p) Ω g * b ∈ Submodule.span (O0 p) {x : Ω | IsAlgZp p x} := by
  first | exact @GlobalTheory.K5.ReprSpan.exists_mul_mem_span | exact GlobalTheory.K5.ReprSpan.exists_mul_mem_span | (intros; apply GlobalTheory.K5.ReprSpan.exists_mul_mem_span <;> assumption)
end _root_.GlobalTheory.T
