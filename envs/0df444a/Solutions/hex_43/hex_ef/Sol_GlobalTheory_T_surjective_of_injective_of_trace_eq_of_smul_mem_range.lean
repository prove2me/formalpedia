-- Prove2me | solution 1 for GlobalTheory.T.surjective_of_injective_of_trace_eq_of_smul_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:51.065969+00:00
-- url     : https://prove2.me/submissions/ed129a21-75cd-47a7-b734-747cbf8809ff

import Mathlib
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfTraceOfSmulMemRange
import Mathlib
import Definitions.hex_db.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscrIsUnit
import Definitions.hex_a7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfTraceOfSmulMemRangeStatement
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_EtaleCoker_surjective_of_trace_of_smul_mem_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S A B : Type) [CommRing S] [IsLocalRing S] [IsDomain S] [CommRing A] [Algebra S A] [Module.Free S A] [Module.Finite S A] [Algebra.Etale S A] [CommRing B] [Algebra S B] [Module.Free S B] [Module.Finite S B] [Algebra.Etale S B] (φ : A →ₐ[S] B), Function.Injective φ → ∀ s : S, s ≠ 0 → (∀ b : B, s • b ∈ φ.range) → (∀ x : A, Algebra.trace S B (φ x) = Algebra.trace S A x) → Function.Surjective φ := by
  first | exact @GlobalTheory.EtaleCoker.surjective_of_trace_of_smul_mem_range | exact GlobalTheory.EtaleCoker.surjective_of_trace_of_smul_mem_range | (intros; apply GlobalTheory.EtaleCoker.surjective_of_trace_of_smul_mem_range <;> assumption)
end _root_.GlobalTheory.T
