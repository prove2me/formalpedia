-- Prove2me | solution 1 for GlobalTheory.exists_finset_span_ge_of_forall_mem_span_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:57:46.353039+00:00
-- url     : https://prove2.me/submissions/1e295bd9-7060-490d-8b53-850726275548

import Mathlib
import Definitions.hex_ca.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocalizationAndCompletion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (g : N → M) (G : Finset M) (h : ∀ y : M, ∃ S : Finset N, y ∈ Submodule.span R (g '' (S : Set N))) :
    ∃ S : Finset N, Submodule.span R (G : Set M) ≤ Submodule.span R (g '' (S : Set N)) := by
  classical
  choose F hF using h
  refine ⟨G.biUnion F, Submodule.span_le.2 fun y hy => ?_⟩
  refine Submodule.span_mono (Set.image_mono ?_) (hF y)
  intro n hn
  simp only [Finset.coe_biUnion, Set.mem_iUnion]
  exact ⟨y, hy, hn⟩
end GlobalTheory
