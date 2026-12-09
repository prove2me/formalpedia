-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FeedbackRulesForHorizon
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:54:57.461708+00:00
-- url     : https://prove2.me/submissions/7f3e9760-f640-4b3d-ab21-9255540e806d

import Theorems.hex_7f.hex_5a.Thm_Renaud2019_Parisian_Bridges_m4RationalFeedbackSelection
import Theorems.hex_f3.hex_dc.Thm_Renaud2019_Parisian_Bridges_m4GridContinuationKernel
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Select funded measurable ε-optimal Markov actions for each date of
an exact finite Parisian grid Bellman recursion. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (h : ℝ≥0) (p q : ℝ) (hp : 0 ≤ p) (n : ℕ)
    (ε : ℝ≥0∞) (hε : 0 < ε) (hε' : ε ≠ ⊤)
    (V : ℕ → ℝ → ℝ≥0∞)
    (hV : ∀ i, Measurable (V i) ∧ Monotone (V i) ∧ ∀ x, V i x ≠ ⊤) :
    let C (i : ℕ) (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
      (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (i+1) (z+L.X h ω) ∂P
    (∀ i < n, ∀ x, V i x = ⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ max 0 x), ENNReal.ofReal d+C i (x-d)) →
    ∃ a : ℕ → ℝ → ℝ, (∀ i, Measurable (a i)) ∧ (∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) ∧
      ∀ i < n, ∀ z, V i z ≤ ENNReal.ofReal (a i z)+C i (z-a i z)+ε := by
  dsimp only
  intro hRec
  let C (i : ℕ) (z : ℝ) := ∫⁻ ω, ENNReal.ofReal (Real.exp
    (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z+L.X t ξ) h ω).toReal)) * V (i+1) (z+L.X h ω) ∂P
  have hA (i : ℕ) : ∃ a : ℝ → ℝ, Measurable a ∧
      (∀ z, 0 ≤ a z ∧ a z ≤ max 0 z) ∧
      (i < n → ∀ z, V i z ≤ ENNReal.ofReal (a z)+C i (z-a z)+ε) := by
    by_cases hn : i < n
    · have hC := Bridges.m4GridContinuationKernel L h p q hp (V (i+1))
        (hV (i+1)).2.1 (hV (i+1)).1
      obtain ⟨a,ha,hA⟩ := Bridges.m4RationalFeedbackSelection (C i) hC.2 hC.1 ε hε hε'
        (fun z => (hRec i hn z) ▸ ((hV i).2.2 z))
      exact ⟨a,ha,fun z => (hA z).1,fun _ z => (hRec i hn z).trans_le (hA z).2⟩
    · exact ⟨fun _ => 0,measurable_const,fun _ => ⟨le_rfl,le_max_left _ _⟩,fun hi => (hn hi).elim⟩
  choose a ha hFund hCal using hA
  exact ⟨a,ha,hFund,hCal⟩
