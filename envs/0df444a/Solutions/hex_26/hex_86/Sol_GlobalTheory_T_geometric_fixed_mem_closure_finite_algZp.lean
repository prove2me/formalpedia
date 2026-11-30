-- Prove2me | solution 1 for GlobalTheory.T.geometric_fixed_mem_closure_finite_algZp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:33:24.66881+00:00
-- url     : https://prove2.me/submissions/824b0f9f-b178-49a2-b2a5-5d810661fc6d

import Mathlib
import Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricFixedMemClosureFiniteAlgZp
import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_eb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricFixedMemClosureFiniteAlgZpStatement
import Theorems.hex_99.hex_23.Thm_GlobalTheory_K5_GeoFix_fixed_mem_closure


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
  ∀ x : Ω, (∀ g ∈ Ggeo p Ω, g x = x) → ∃ S : Finset Ω, (∀ s ∈ S, IsAlgZp p s) ∧
    x ∈ Subfield.closure (Set.range (algebraMap (O0 p) Ω) ∪ (S : Set Ω)) := by
  first | exact @GlobalTheory.K5.GeoFix.fixed_mem_closure | exact GlobalTheory.K5.GeoFix.fixed_mem_closure | (intros; apply GlobalTheory.K5.GeoFix.fixed_mem_closure <;> assumption)
end _root_.GlobalTheory.T
