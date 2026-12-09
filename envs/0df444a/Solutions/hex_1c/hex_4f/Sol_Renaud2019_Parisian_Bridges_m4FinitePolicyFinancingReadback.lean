-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FinitePolicyFinancingReadback
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:47:12.966601+00:00
-- url     : https://prove2.me/submissions/0af7266a-0747-47bb-abb7-cb94701f3ce3

import Theorems.hex_13.hex_f1.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentAdapted
import Theorems.hex_8f.hex_5b.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPaymentPolicy
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- An admissible finite stopping-grid strategy has the true funded
action constraint at every node and the exact payment-atom measure.
This reads back the model constraint instead of assuming it again. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (N : ℕ) (g : Fin N → Ω → ℝ≥0)
    (hG : ∀ i, IsStoppingTime 𝓕 (fun ω => (g i ω : WithTop ℝ≥0)))
    (d : Fin N → Ω → ℝ) (hd : ∀ i, Measurable[(hG i).measurableSpace] (d i))
    (h0 : ∀ i ω, 0 ≤ d i ω) :
    let D (t : ℝ≥0) (ω : Ω) := ∑ i : Fin N, if g i ω < t then d i ω else 0
    IsParisianPolicy L x D →
    (∀ i ω, d i ω ≤ max 0 (riskProcess L x D (g i ω) ω)) ∧
    ∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) =
      Measure.sum (fun i : Fin N => ENNReal.ofReal (d i ω) • Measure.dirac (g i ω:ℝ)) := by
  dsimp only
  intro hD
  let D (t : ℝ≥0) (ω : Ω) := ∑ i : Fin N, if g i ω < t then d i ω else 0
  obtain ⟨_,_,hR⟩ := Bridges.m4FinitePaymentAdapted N (fun i ω => (g i ω:ℝ≥0∞)) hG d hd h0
  have hRl (t : ℝ≥0) (ω : Ω) : rightLimit D t ω = ∑ i : Fin N, if g i ω ≤ t then d i ω else 0 := by
    simpa only [D,ENNReal.coe_lt_coe,ENNReal.coe_le_coe] using hR t ω
  have hF (t : ℝ≥0) (ω : Ω) : (∑ i : Fin N, if g i ω = t then d i ω else 0) ≤
      max 0 (x+L.X t ω-(∑ i : Fin N, if g i ω < t then d i ω else 0)) := by
    have h := hD.2.2.1 ω t
    change rightLimit D t ω-D t ω ≤ max 0 (riskProcess L x D t ω) at h
    have H (i : Fin N) : (if g i ω ≤ t then d i ω else 0) =
        (if g i ω < t then d i ω else 0) + (if g i ω = t then d i ω else 0) := by
      rcases lt_trichotomy (g i ω) t with h | h | h
      · simp [h,h.le,h.ne]
      · simp [h]
      · simp [h.not_ge,h.not_gt,h.ne']
    rw [hRl] at h
    change (∑ i : Fin N, if g i ω ≤ t then d i ω else 0)-
      (∑ i : Fin N, if g i ω < t then d i ω else 0) ≤
        max 0 (x+L.X t ω-(∑ i : Fin N, if g i ω < t then d i ω else 0)) at h
    simp_rw [H,Finset.sum_add_distrib,add_sub_cancel_left] at h
    exact h
  refine ⟨?_,?_⟩
  · intro i ω
    have H := hF (g i ω) ω
    have h := Finset.single_le_sum (f := fun j : Fin N => if g j ω = g i ω then d j ω else 0)
      (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => by split <;> simp [h0]) (Finset.mem_univ i)
    exact (by simpa only [if_pos rfl,if_true] using h : d i ω ≤ _).trans H
  · have H := (Bridges.m4FiniteStoppingPaymentPolicy L x N (fun i ω => (g i ω:ℝ≥0∞))
      hG d hd h0 (fun t ω => by simpa only [ENNReal.coe_inj,ENNReal.coe_lt_coe] using hF t ω)).2
    simpa only [D,ENNReal.coe_lt_coe,ENNReal.coe_lt_top,if_true,ENNReal.coe_toReal] using H
