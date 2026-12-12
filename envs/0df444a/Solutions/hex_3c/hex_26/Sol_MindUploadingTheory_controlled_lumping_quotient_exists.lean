-- Prove2me | solution 1 for MindUploadingTheory.controlled_lumping_quotient_exists
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:32:13.780786+00:00
-- url     : https://prove2.me/submissions/84467739-75e9-44c2-a6b8-220e9301e382

import Definitions.hex_25.hex_38.Def_MUT_ControlledLumping
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open MindUploadingTheory

theorem solution
    {S A W : Type} [Fintype S] [Fintype W] [Nonempty S] [DecidableEq W]
    (P : A → S → S → ℝ) (ω : S → W)
    (hP : controlledKernel P) (hω : Function.Surjective ω)
    (hL : stronglyLumpable P ω) :
    ∃ Q : A → W → W → ℝ, controlledKernel Q ∧
      ∀ a s w, Q a (ω s) w = blockMass P ω a s w := by
  let r : W → S := Function.surjInv hω
  have hr (w : W) : ω (r w) = w := Function.surjInv_eq hω w
  refine ⟨fun a u => blockMass P ω a (r u), ?_, ?_⟩
  · intro a u
    constructor
    · intro w
      unfold blockMass
      exact Finset.sum_nonneg fun t _ => by
        split
        · exact (hP a (r u)).1 t
        · exact le_rfl
    · unfold blockMass
      rw [Finset.sum_comm]
      simpa using (hP a (r u)).2
  · intro a s w
    exact hL a (r (ω s)) s (hr (ω s)) w
