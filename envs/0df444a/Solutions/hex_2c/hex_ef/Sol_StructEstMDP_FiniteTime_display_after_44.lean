-- Prove2me | solution 1 for StructEstMDP.FiniteTime.display_after_44
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:55:48.236775+00:00
-- url     : https://prove2.me/submissions/cbe50d9a-f062-43d1-8883-577a1a0e36d9

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_28.hex_cb.Thm_StructEstMDP_FiniteTime_display_41

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg)
    {m : ℕ} (D : Fin m → Traj S A)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (α ε : ℝ) (hα : 0 ≤ α) (θ₀ : EuclideanSpace ℝ (Fin p)) (π₀ : S → A → ℝ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (π Qhat : ℕ → Ω → S → A → ℝ)
    (τE τA : ℕ → Ω → Traj S A)
    (hrun : IsMLIRLRun P γ ρ r D Pr ℱ α ε θ₀ π₀ θ π Qhat τE τA)
    (K : ℕ) (hK : 1 ≤ K) (ω : Ω) :
    (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
        supNorm (softQ P γ r (θ k ω) (π k ω) - optQ P γ r (θ k ω)) ≤
      supNorm (softQ P γ r θ₀ π₀ - optQ P γ r θ₀) / (K * (1 - γ)) +
        2 * γ * ε / (1 - γ) ^ 2 + 4 * (Lr / (1 - γ)) ^ 2 / (1 - γ) * α := by
  have hsymm : ∀ f g : S → A → ℝ, supNorm (f - g) = supNorm (g - f) := by
    intro f g
    unfold supNorm
    congr 1
    funext x
    simp only [Pi.sub_apply]
    exact abs_sub_comm _ _
  have hnn : ∀ f : S → A → ℝ, 0 ≤ supNorm f := by
    intro f
    unfold supNorm
    obtain ⟨x⟩ := (inferInstance : Nonempty (S × A))
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun x : S × A => |f x.1 x.2|) (Finset.mem_univ x))
  set a : ℕ → ℝ := fun k => supNorm (softQ P γ r (θ k ω) (π k ω) - optQ P γ r (θ k ω)) with ha
  set c : ℝ := 2 * γ * ε / (1 - γ) + 4 * α * (Lr / (1 - γ)) ^ 2 with hc
  have h1γ : 0 < 1 - γ := by linarith
  have hε : 0 ≤ ε := le_trans (hnn _) (hrun.policy_eval 0 ω)
  have hc0 : 0 ≤ c := by positivity
  have hrec : ∀ k, a (k + 1) ≤ γ * a k + c := by
    intro k
    have := display_41 P ρ γ hP hγ0 hγ1 r Lr Lg h3 D Pr ℱ α ε hα θ₀ π₀ θ π Qhat τE τA hrun k ω
    simp only [ha, hc]
    rw [hsymm (optQ P γ r (θ k ω))] at this
    linarith
  have ha0 : a 0 = supNorm (softQ P γ r θ₀ π₀ - optQ P γ r θ₀) := by
    simp only [ha, hrun.init_theta ω, hrun.init_policy ω]
  have hann : ∀ k, 0 ≤ a k := fun k => hnn _
  -- (1-γ) ∑_{k<K} a k ≤ a 0 + K c
  have key : ∀ n, ∑ k ∈ Finset.range (n + 1), a k ≤
      a 0 + γ * ∑ k ∈ Finset.range n, a k + n * c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun k => a k) n]
      rw [Finset.sum_range_succ] at ih
      have := hrec n
      push_cast
      linarith
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hkey := key n
  have hle : ∑ k ∈ Finset.range n, a k ≤ ∑ k ∈ Finset.range (n + 1), a k := by
    rw [Finset.sum_range_succ]; linarith [hann n]
  set Ssum := ∑ k ∈ Finset.range (n + 1), a k
  have hS : (1 - γ) * Ssum ≤ a 0 + (n + 1 : ℝ) * c := by nlinarith
  rw [← ha0]
  have hKpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  push_cast at hKpos ⊢
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hKpos]
  have e : (a 0 / ((n + 1) * (1 - γ)) + 2 * γ * ε / (1 - γ) ^ 2 +
      4 * (Lr / (1 - γ)) ^ 2 / (1 - γ) * α) * (n + 1) = (a 0 + (n + 1) * c) / (1 - γ) := by
    rw [hc]; field_simp; ring
  rw [e, le_div_iff₀ h1γ]
  linarith
