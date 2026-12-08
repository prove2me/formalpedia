-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalCofinalExpectedBudgetUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:37:13.188198+00:00
-- url     : https://prove2.me/submissions/cfac786c-f04e-4150-b41a-351a3dc1524b

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_1e.hex_7e.Thm_AvramDividend_Classical_avram_sweep16_20261106_original_cofinal_source_residual_implies_full_cash
import Theorems.hex_b7.hex_7e.Thm_AvramDividend_Classical_avram_p4_f_assembly_expected_budget_witness_of_original_L1
import Theorems.hex_5c.hex_d0.Thm_AvramDividend_Classical_avram_wave6_10_original_dividendValue_eq_iSup_natural_ruin_stopped

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

/-- Bounded-localizer expected cash plus terminal budgets imply the
unrestricted classical dividend upper bound on the same probability
space. No first moment or Standing is required by this consumer. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth :
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 w (Ioi 0)) ∧
      (X.BoundedVariation → ContDiffOn ℝ 1 w (Ioi 0)))
    (hw_gen : ∀ y > 0, X.GeneratorIntegrable w y ∧
      X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y > 0, 1 ≤ deriv w y)
    (hCofinalBudget : ∀ x ≥ 0, ∀ D : ℝ≥0 → Ω → ℝ, IsAdmissible X x D →
      ∃ S : ℕ → Ω → ℝ≥0∞,
        (∀ k, IsStoppingTime 𝓕.rightCont (S k)) ∧
        (∀ ω, Monotone (fun k => S k ω)) ∧
        (∀ ω, (⨆ k : ℕ, S k ω) = ⊤) ∧
        ∀ n k : ℕ,
          let τ := fun ω => (min (min (ruinTime X x D ω) (n : ℝ≥0∞)) (S k ω)).toNNReal
          let W := fun ω => if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω then
            x + X.X (τ ω) ω - rightLimit D (τ ω) ω
            else riskProcess X x D (τ ω) ω
          let Cash := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (τ ω : ℝ),
            ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal
          let Term := fun ω => Real.exp (-(q * (τ ω : ℝ))) * w (W ω)
          Integrable Term P ∧ Integrable Cash P ∧
            (∫ ω, Term ω + Cash ω ∂P) ≤ w x) :
    ∀ x ≥ 0, valueFunction X q x ≤ ENNReal.ofReal (w x) := by
  intro x hx
  unfold valueFunction
  refine iSup_le fun D => iSup_le fun hD => ?_
  have hDTop : IsAdmissibleLe X x ⊤ D := ⟨hD, fun _ _ _ => le_top⟩
  have hw_smooth_top :
      (¬ X.BoundedVariation → ContDiffOn ℝ 2 w
        {y : ℝ | 0 < y ∧ ENNReal.ofReal y < ⊤}) ∧
      (X.BoundedVariation → ContDiffOn ℝ 1 w
        {y : ℝ | 0 < y ∧ ENNReal.ofReal y < ⊤}) := by
    have he : {y : ℝ | 0 < y ∧ ENNReal.ofReal y < ⊤} = Ioi 0 := by
      ext y
      simp only [mem_setOf_eq,ENNReal.ofReal_lt_top,and_true,mem_Ioi]
    rw [he]
    exact hw_smooth
  obtain ⟨S,hSstop,hSmono,hSsup,hBudget⟩ := hCofinalBudget x hx D hD
  let τ := fun (n k : ℕ) ω =>
    (min (min (ruinTime X x D ω) (n : ℝ≥0∞)) (S k ω)).toNNReal
  have hClosed (T : ℝ) : (∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic T,
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω) ∂P) ≤
        ENNReal.ofReal (w x) := by
    refine avram_sweep16_20261106_original_cofinal_source_residual_implies_full_cash
      X q hq w ⊤ (by simp) hw0 hw_cont hw_neg hw_smooth_top
      (fun y hy _ => hw_gen y hy) (fun y hy _ => hw_grad y hy)
      x hx le_top D hDTop T S hSstop hSmono hSsup τ (fun _ _ _ => rfl) ?_
    intro n k
    let W := fun ω => if τ n k ω = 0 ∨ (τ n k ω : ℝ≥0∞) < ruinTime X x D ω then
      x + X.X (τ n k ω) ω - rightLimit D (τ n k ω) ω
      else riskProcess X x D (τ n k ω) ω
    let Cash := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (τ n k ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal
    let Term := fun ω => Real.exp (-(q * (τ n k ω : ℝ))) * w (W ω)
    have h : Integrable Term P ∧ Integrable Cash P ∧
        (∫ ω, Term ω + Cash ω ∂P) ≤ w x := hBudget n k
    obtain ⟨M,G,H,hM,hG,hH,hM0,hGH,hPay⟩ :=
      avram_p4_f_assembly_expected_budget_witness_of_original_L1 X w x Term Cash h.1 h.2.1 h.2.2
    exact ⟨W,Cash,Term,M,G,H,fun _ => rfl,fun _ => rfl,fun _ => rfl,
      h.1,h.2.1,hM,hG,hH,hM0,hGH,hPay⟩
  rw [avram_wave6_10_original_dividendValue_eq_iSup_natural_ruin_stopped X q x D hD]
  refine iSup_le fun n => le_trans ?_ (hClosed (n : ℝ))
  apply lintegral_mono
  intro ω
  apply lintegral_mono_set
  intro t ht
  change 0 ≤ t ∧ (t = 0 ∨ ENNReal.ofReal t < min (ruinTime X x D ω) (n : ℝ≥0∞)) at ht
  change (0 ≤ t ∧ (t = 0 ∨ ENNReal.ofReal t < ruinTime X x D ω)) ∧ t ≤ (n : ℝ)
  rcases ht.2 with h | h
  · exact ⟨⟨ht.1,Or.inl h⟩,h.trans_le (Nat.cast_nonneg n)⟩
  · have hn : ENNReal.ofReal t ≤ ENNReal.ofReal (n : ℝ) := by
      rw [ENNReal.ofReal_natCast]
      exact h.le.trans (min_le_right _ _)
    exact ⟨⟨ht.1,Or.inr (h.trans_le (min_le_left _ _))⟩,
      (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg n)).1 hn⟩

