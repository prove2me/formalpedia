-- Prove2me | solution 1 for MindUploadingTheory.controlled_lumping_full_trace_iff
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:51:15.220233+00:00
-- url     : https://prove2.me/submissions/29b24379-7449-4d87-8d9b-16e716dc61db

import Definitions.hex_25.hex_38.Def_MUT_ControlledLumping
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open MindUploadingTheory

private theorem quotient_exists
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

private theorem preserve_trace
    {S A W Y : Type} [Fintype S] [Fintype A] [Fintype W]
    [DecidableEq W] [DecidableEq Y]
    (P : A → S → S → ℝ) (Q : A → W → W → ℝ)
    (ω : S → W) (readout : W → Y)
    (_hP : controlledKernel P) (_hQ : controlledKernel Q)
    (hblock : ∀ a s w, Q a (ω s) w = blockMass P ω a s w)
    (μ : S → ℝ) (_hμ : IsFiniteLaw μ)
    (π : List Y → A → ℝ) (_hπ : ∀ history, IsFiniteLaw (π history)) :
    ∀ ys : List Y,
      observedTraceLaw P (readout ∘ ω) μ π ys =
      observedTraceLaw Q readout (lumpedInitial ω μ) π ys := by
  have group (p : S → ℝ) (g : W → ℝ) :
      ∑ w, (∑ s, if ω s = w then p s else 0) * g w = ∑ s, p s * g (ω s) := by
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have tail (ys history : List Y) (s : S) :
      controlledTraceTail P (readout ∘ ω) π s history ys =
      controlledTraceTail Q readout π (ω s) history ys := by
    induction ys generalizing history s with
    | nil => rfl
    | cons y ys ih =>
      rw [controlledTraceTail, controlledTraceTail]
      apply Finset.sum_congr rfl
      intro a _
      apply congrArg (fun z => π history a * z)
      simp_rw [Function.comp_apply, ih, hblock, blockMass]
      exact (group (P a s) (fun w => if readout w = y then
        controlledTraceTail Q readout π w (history ++ [y]) ys else 0)).symm
  intro ys
  cases ys with
  | nil => rfl
  | cons y ys =>
    rw [observedTraceLaw, observedTraceLaw]
    simp_rw [Function.comp_apply, tail, lumpedInitial]
    exact (group μ (fun w => if readout w = y then
      controlledTraceTail Q readout π w [y] ys else 0)).symm

theorem solution
    {S A W Y : Type} [Fintype S] [Fintype A] [Fintype W]
    [Nonempty S] [Nonempty A] [DecidableEq W] [DecidableEq Y]
    (P : A → S → S → ℝ) (ω : S → W) (readout : W → Y)
    (hP : controlledKernel P) (hω : Function.Surjective ω) :
    stronglyLumpable P ω ↔
      ∃ Q : A → W → W → ℝ, controlledKernel Q ∧
        (∀ a s w, Q a (ω s) w = blockMass P ω a s w) ∧
        (∀ μ : S → ℝ, IsFiniteLaw μ →
          ∀ π : List Y → A → ℝ, (∀ history, IsFiniteLaw (π history)) →
            ∀ ys : List Y,
              observedTraceLaw P (readout ∘ ω) μ π ys =
              observedTraceLaw Q readout (lumpedInitial ω μ) π ys) := by
  constructor
  · intro hL
    obtain ⟨Q, hQ, hblock⟩ := quotient_exists P ω hP hω hL
    refine ⟨Q, hQ, hblock, ?_⟩
    intro μ hμ π hπ
    exact preserve_trace P Q ω readout hP hQ hblock μ hμ π hπ
  · rintro ⟨Q, _, hblock, _⟩ a s t hst w
    rw [← hblock, ← hblock, hst]
