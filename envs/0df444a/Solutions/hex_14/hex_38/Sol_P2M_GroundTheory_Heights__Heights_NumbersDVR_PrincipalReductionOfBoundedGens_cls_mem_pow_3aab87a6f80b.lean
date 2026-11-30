-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mem_pow_3aab87a6f80b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:51:56.520134+00:00
-- url     : https://prove2.me/submissions/1b444cba-7427-406a-8065-5a5383cbb7da

import Mathlib
import Definitions.hex_d1.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPowReductionCut
import Definitions.hex_fa.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPrincipalReductionOfBoundedGens
import Theorems.hex_b3.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrincipalReductionOfBoundedGens_cls_mul_70cdbf5fe58f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
universe u
open Polynomial IsLocalRing
open GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
variable {A : Type u} [CommRing A] [IsLocalRing A] {I : Ideal A}
variable [IsNoetherianRing A]
omit [IsNoetherianRing A]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
theorem _root_.solution (n : ℕ) {x : A} (hx : x ∈ I ^ n) :
    cls I n x ∈ (Ideal.span {u | ∃ x ∈ I, u = cls I 1 x}) ^ n := by
  induction n generalizing x with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    have : I ^ n * I ≤ clsPreimage I (n + 1) ((Ideal.span {u | ∃ x ∈ I, u = cls I 1 x}) ^ (n + 1)) :=
      Ideal.mul_le.2 fun a ha b hb => by
        have hb1 : b ∈ I ^ 1 := by rwa [pow_one]
        refine ⟨by rw [pow_succ]; exact Ideal.mul_mem_mul ha hb, ?_⟩
        rw [← cls_mul ha hb1, pow_succ]
        exact Ideal.mul_mem_mul (ih ha) (Ideal.subset_span ⟨b, hb, rfl⟩)
    rw [pow_succ] at hx
    exact (this hx).2
end GroundTheory.Heights₂.Heights.NumbersDVR.PrincipalReductionOfBoundedGens
