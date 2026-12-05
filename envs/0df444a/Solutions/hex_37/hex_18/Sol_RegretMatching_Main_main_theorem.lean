-- Prove2me | solution 1 for RegretMatching.Main.main_theorem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:07:42.905472+00:00
-- url     : https://prove2.me/submissions/4ce6e672-e994-4a3b-862b-944afd117345

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting

import Theorems.hex_f0.hex_86.Thm_RegretMatching_Main_proposition
import Theorems.hex_e8.hex_23.Thm_RegretMatching_Main_step_M11

open RegretMatching.Main
open MeasureTheory ProbabilityTheory Filter Topology
theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (p₁ : ∀ i, S i → ℝ) (hp₁ : ∀ i, p₁ i ∈ stdSimplex ℝ (S i))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (play : ℕ → Ω → (∀ i, S i)) (hplay : IsPlay (rmMixed u μ p₁) P play) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ t : ℕ, T < t →
      ∃ ψ : (∀ i, S i) → ℝ, IsCorrEq u 0 ψ ∧ dist (empDist (hist play t ω)) ψ < ε := by
    classical
    have hall : ∀ᵐ ω ∂P, ∀ (i : ι) (j k : S i),
        Tendsto (fun t : ℕ => regretR u (hist play (t + 1) ω) i j k) atTop (𝓝 0) := by
      apply ae_all_iff.mpr
      intro i
      apply ae_all_iff.mpr
      intro j
      apply ae_all_iff.mpr
      intro k
      exact step_M11 u M hM μ hμ p₁ hp₁ Ω P play hplay i j k
    filter_upwards [hall] with ω hω
    apply (proposition u (fun n => play n ω) 0 le_rfl).mp
    intro i j k _ δ hδ
    rw [zero_add]
    filter_upwards [(hω i j k).eventually_lt_const hδ] with t ht
    change regretR u (hist play (t + 1) ω) i j k ≤ δ
    exact ht.le
