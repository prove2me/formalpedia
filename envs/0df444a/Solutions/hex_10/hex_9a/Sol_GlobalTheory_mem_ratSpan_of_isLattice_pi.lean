-- Prove2me | solution 1 for GlobalTheory.mem_ratSpan_of_isLattice_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T23:21:26.34971+00:00
-- url     : https://prove2.me/submissions/7eff5749-1707-448b-bfe1-097c3414462d

import Mathlib
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntGeneratorsCardEqOfIsLatticePi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open NumberField IsDedekindDomain
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (E : Type) [Field E] [NumberField E] (n : ℕ)
    (Λ : Submodule (𝓞 E) (Fin n → E)) (hΛ : Submodule.IsLattice E Λ)
    (S : Submodule ℚ (Fin n → E)) (hS : ∀ x ∈ Λ, x ∈ S) (x : Fin n → E) : x ∈ S := by
  have hx : x ∈ Submodule.span E (Λ : Set (Fin n → E)) := by
    rw [Submodule.IsLattice.span_eq_top (self := hΛ)]; trivial
  have key : ∀ c : E, c • x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      intro c
      rw [← (integralBasis E).sum_repr c, Finset.sum_smul]
      refine S.sum_mem fun i _ => ?_
      rw [smul_assoc]
      refine S.smul_mem _ (hS _ ?_)
      rw [integralBasis_apply, algebraMap_smul]
      exact Λ.smul_mem _ hy
    | zero => intro c; simp
    | add y z _ _ hy hz => intro c; rw [smul_add]; exact S.add_mem (hy c) (hz c)
    | smul a y _ hy => intro c; rw [smul_smul]; exact hy _
  simpa using key 1
end GlobalTheory
