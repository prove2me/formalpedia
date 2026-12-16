-- Prove2me | solution 1 for Chemotaxis.HigherDim.Existence.exists_datum_finite_time_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:07:06.491994+00:00
-- url     : https://prove2.me/submissions/42263e15-6455-45cd-bb7b-cc29d5256bc0

import Mathlib
import Theorems.hex_d6.hex_94.Thm_Chemotaxis_HigherDim_Existence_exists_maximal_solution
import Theorems.hex_e8.hex_b9.Thm_Chemotaxis_HigherDim_Existence_maximal_branch_finite_of_bounded_lifespan
import Theorems.hex_71.hex_9d.Thm_Chemotaxis_HigherDim_no_solution_past

set_option maxSynthPendingDepth 3

open Set Filter Topology
open scoped ContDiff
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

theorem solution
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (P : Parameters) :
    ∃ (u₀ : Scalar n) (ε τ M : ℝ),
      ContDiff ℝ 2 u₀ ∧ 0 < ε ∧ (∀ x, ε ≤ u₀ x) ∧
      NeumannBC Ω φ u₀ ∧ 0 < τ ∧
      Nonempty (MaximalSolution Ω φ P u₀) ∧
      ∀ branch : MaximalSolution Ω φ P u₀,
        ∃ (Tmax : ℝ) (u v : ℝ → Scalar n) (hT : 0 < Tmax)
          (hsol : IsSolution Ω φ P Tmax u₀ u v)
          (halt : EndpointAlternative Ω Tmax u),
          branch = .finite Tmax u v hT hsol halt ∧
            Tmax ≤ τ ∧
            (∀ t ∈ Ico 0 Tmax, ∀ x ∈ closure Ω, u t x ≤ M) ∧
            ∀ δ > 0, ∀ s ∈ Ico 0 Tmax,
              ∃ t ∈ Ioo s Tmax, ∃ x ∈ closure Ω, u t x < δ := by
  obtain ⟨u₀, ε, τ, M, hu₀, hε, hlow, hbc, hτ, hlife⟩ :=
    Chemotaxis.HigherDim.no_solution_past hn hΩ P
  have hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, δ ≤ u₀ x :=
    ⟨ε, hε, fun x _ => hlow x⟩
  have hne : Nonempty (MaximalSolution Ω φ P u₀) :=
    exists_maximal_solution hn hΩ P u₀ hu₀.continuous.continuousOn hpos
  refine ⟨u₀, ε, τ, M, hu₀, hε, hlow, hbc, hτ, hne, ?_⟩
  intro branch
  exact maximal_branch_finite_of_bounded_lifespan P u₀ hlife branch
