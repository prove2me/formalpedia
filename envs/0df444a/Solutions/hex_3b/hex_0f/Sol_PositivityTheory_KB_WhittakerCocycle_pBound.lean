-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.pBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:50:36.068319+00:00
-- url     : https://prove2.me/submissions/15267bf8-154d-4443-81aa-42739f8626fc

import Definitions.hex_33.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PSmooth
import Definitions.hex_40.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_AltSmulRightComp
import Theorems.hex_51.hex_16.Thm_PositivityTheory_KB_WhittakerCocycle_nr_exists
import Theorems.hex_94.hex_10.Thm_PositivityTheory_KB_WhittakerCocycle_claim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution (U : Set V) (A : Γ →* (V →L[ℝ] V)) (φ : V → ℝ) (hL : PLoc U A φ)
    (hS : PSmooth U A φ) (hCl : PClosed U A φ) (hCoc : PCoc U A φ) (hD : PDep A φ) :
    PBound U A φ := by
  intro Hy O hO hOv _ k c hc
  obtain ⟨C, -, hC⟩ := claim hL hS hCl Hy hO hOv c hc (k + 1)
  refine ⟨C, fun h hh T M hM hT => ?_⟩
  obtain ⟨γ0, hγ0⟩ := nr_exists Hy hh
  have e1 : eta A φ c (k + 1) (fun _ => 1) = eta A φ c (k + 1) (skip 0 (cons γ0 fun _ => 1)) :=
    hD k c (k + 1) _ _ (fun n _ => by simp [skip, cons])
  have e2 : eta A φ c (k + 1) (skip 1 (cons γ0 fun _ => 1)) = eta A φ c (k + 1) (fun _ => γ0) :=
    hD k c (k + 1) _ _ (fun n hn => by
      have hn0 : n = 0 := by omega
      subst hn0
      simp [skip, cons])
  have e3 : eta A φ c (k + 1) (skip 0 (cons γ0 fun _ => 1)) h
      = eta A φ c (k + 1) (skip 1 (cons γ0 fun _ => 1)) h := by
    have e0 := hCoc Hy k c hc (k + 1) le_rfl (cons γ0 fun _ => 1) h hh
    apply sub_eq_zero.mp
    simpa [delG, Finset.sum_range_succ, sub_eq_add_neg] using e0
  rw [e1, e3, e2]
  exact hC h hh T M hM hT _ (fun _ => hγ0)
end PositivityTheory.KB.WhittakerCocycle
