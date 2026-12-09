-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteGridValueBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:09:12.919333+00:00
-- url     : https://prove2.me/submissions/2a542fa3-96fb-4e94-bbf0-094b895ea95f

import Theorems.hex_06.hex_79.Thm_Renaud2019_Parisian_Bridges_m4ActualArithmeticGridBellmanUpper
import Theorems.hex_1c.hex_4f.Thm_Renaud2019_Parisian_Bridges_m4FinitePolicyFinancingReadback
import Theorems.hex_31.hex_8b.Thm_Renaud2019_Parisian_Bridges_m4FinitePolicyAtomicCash
import Theorems.hex_4f.hex_64.Thm_Renaud2019_Parisian_Bridges_m4JointPolicyOccupationWeight
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology Classical
noncomputable section
set_option autoImplicit false

/-- Turn the finite-grid Bellman inequality into a bound for the actual
occupation objective, with the exact prefix factor available at the grid
start. The eligible-event cut is optional (take univ for ordinary grids). -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (x p q : ℝ) (hp : 0 ≤ p) (h : ℝ≥0) (hh : 0 < h) (n : ℕ)
    (s : Ω → ℝ≥0) (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (d : Fin n → Ω → ℝ) (hd : ∀ i : Fin n, Measurable[(hS i).measurableSpace] (d i))
    (hf : ∀ i ω, 0 ≤ d i ω) (hoff : ∀ i ω, ω ∉ E → d i ω = 0)
    (hZero : ∀ ω ∈ E, x+L.X (s ω) ω = 0)
    (V : ℕ → ℝ → ℝ≥0∞) (hV : ∀ i, Measurable (V i) ∧ Monotone (V i))
    (hBell : ∀ i < n, ∀ z a : ℝ, 0 ≤ a → a ≤ max 0 z →
      ENNReal.ofReal a + (∫⁻ ω, ENNReal.ofReal (Real.exp
        (-q*(h:ℝ)-p*(negativeOccupation (fun t ξ => z-a+L.X t ξ) h ω).toReal)) *
          V (i+1) (z-a+L.X h ω) ∂P) ≤ V i z) :
    let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
    let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin n, if g j ω < t then d j ω else 0
    IsParisianPolicy L x D →
    occupationPolicyValue L p q x D ≤
      (∫⁻ ω, if ω ∈ E then ENNReal.ofReal (Real.exp (-q*(s ω:ℝ)
        -p*(negativeOccupation (fun t ξ => x+L.X t ξ) (s ω) ω).toReal)) else 0 ∂P) *
        V 0 0 := by
  dsimp only
  intro hD
  let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
  let D (t : ℝ≥0) (ω : Ω) := ∑ j : Fin n, if g j ω < t then d j ω else 0
  let U := riskProcess L x D
  let W (t : ℝ≥0) (ω : Ω) := ENNReal.ofReal (Real.exp
    (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
  let w (ω : Ω) := if ω ∈ E then ENNReal.ofReal (Real.exp (-q*(s ω:ℝ)
    -p*(negativeOccupation (fun t ξ => x+L.X t ξ) (s ω) ω).toReal)) else 0
  have H := Bridges.m4FinitePolicyFinancingReadback L x n (fun i => g i) (fun i => hS i) d hd hf hD
  have hB := Bridges.m4ActualArithmeticGridBellmanUpper L hL x p q hp h hh n s E hS hE d hd hf V hV hBell hD H.1
  have hCash := Bridges.m4FinitePolicyAtomicCash L x p q D hD n (fun i => g i) d H.2
  have hW (ω : Ω) : negativeOccupation U (s ω) ω =
      negativeOccupation (fun t ξ => x+L.X t ξ) (s ω) ω := by
    have hD₀ (u : ℝ≥0) (hu : u ≤ s ω) : D u ω = 0 := by
      have hN (i : Fin n) : ¬g i ω < u := fun h =>
        (show s ω ≤ g i ω from le_self_add).not_gt (h.trans_le hu)
      simp [D,hN]
    unfold negativeOccupation
    congr 1
    ext t
    constructor <;> rintro ⟨h0,h1,h2⟩ <;> refine ⟨h0,h1,?_⟩ <;>
      simpa [U,riskProcess,hD₀ t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr h1)] using h2
  have hC : (∫⁻ ω, ∑ i : Fin n, ENNReal.ofReal (d i ω)*W (g i ω) ω ∂P) =
      ∫⁻ ω, ∑ i : Fin n, (E.indicator (W (g i ω)) ω)*ENNReal.ofReal (d i ω) ∂P := by
    apply lintegral_congr
    intro ω
    by_cases he : ω ∈ E
    · simp [he,mul_comm]
    · simp [he,hoff _ _ he]
  have hwM : Measurable w := by
    have hSm : Measurable s := by
      have H' := (hS 0).measurable.mono (hS 0).measurableSpace_le le_rfl
      simpa [ENNReal.toNNReal_coe] using H'.ennreal_toNNReal
    change Measurable (fun ω => if ω ∈ E then ENNReal.ofReal (Real.exp (-q*(s ω:ℝ)
      -p*(negativeOccupation (fun t ξ => x+L.X t ξ) (s ω) ω).toReal)) else (0:ℝ≥0∞))
    exact Measurable.ite ((hS 0).measurableSpace_le _ (hE 0))
      ((Bridges.m4JointPolicyOccupationWeight (fun t ξ => x+L.X t ξ)
        (measurable_const.add (chat04_levy_joint_time_state_measurable L)) p q).comp
        (hSm.prodMk measurable_id)) measurable_const
  have hOut : (∫⁻ ω, (if ω ∈ E then W (s ω) ω else 0) * V 0 (x+L.X (s ω) ω) ∂P) =
      (∫⁻ ω, w ω ∂P)*V 0 0 := by
    rw [←lintegral_mul_const _ hwM]
    apply lintegral_congr
    intro ω
    by_cases he : ω ∈ E <;> simp [he,w,W,hW,hZero ω]
  rw [hCash,hC]
  exact hB.trans_eq hOut
