-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_scaled_cumulant_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:34:00.303756+00:00
-- url     : https://prove2.me/submissions/936bc04b-c517-4416-b84c-050fe861ee8c

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_4e.hex_bc.Thm_BOLDSelect_Balance_pairwise_logMGF_factorization

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma ge8_real (F : Measure ℝ) [IsProbabilityMeasure F] (t : ℝ)
    (ht : t ∈ integrableExpSet id F) :
    BellWilliams2001.ThresholdPolicy.logMGF F id t = ((Real.log (mgf id F t) : ℝ) : EReal) := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  have hint : Integrable (fun ω : ℝ => Real.exp (t * id ω)) F := ht
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le))]
  have hpos : 0 < mgf id F t := mgf_pos hint
  rw [ENNReal.log_ofReal_of_pos (by simpa [mgf] using hpos)]
  rfl

lemma ge8_lim (F : Measure ℝ) [IsProbabilityMeasure F] (t₀ : ℝ)
    (ht : t₀ ∈ interior (integrableExpSet id F)) (t : ℕ → ℝ) (htt : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => Real.log (mgf id F (t n))) atTop (𝓝 (Real.log (mgf id F t₀))) := by
  have hc : ContinuousAt (mgf id F) t₀ :=
    continuousOn_mgf.continuousAt (isOpen_interior.mem_nhds ht)
  have hpos : 0 < mgf id F t₀ :=
    mgf_pos (integrable_of_mem_integrableExpSet (interior_subset (s := integrableExpSet id F) ht))
  exact ((Real.continuousAt_log hpos.ne').tendsto.comp hc.tendsto).comp htt

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (hF : ∀ x, IsProbabilityMeasure (F x))
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n : ℕ => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n : ℕ => (m₂ n : ℝ) / n) atTop (𝓝 α₂))
    (γ₁ γ₂ : ℝ) (hγ₁ : γ₁ / α₁ ∈ interior (integrableExpSet id (F x)))
    (hγ₂ : γ₂ / α₂ ∈ interior (integrableExpSet id (F y))) :
    (∀ᶠ n : ℕ in atTop, BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => γ₁ * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
          γ₂ * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) n ≠ ⊤) ∧
    Tendsto (fun n : ℕ => (BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => γ₁ * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
          γ₂ * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) n).toReal / n) atTop
      (𝓝 (α₁ * (BellWilliams2001.ThresholdPolicy.logMGF (F x) id (γ₁ / α₁)).toReal +
        α₂ * (BellWilliams2001.ThresholdPolicy.logMGF (F y) id (γ₂ / α₂)).toReal)) := by
  have := hF x
  have := hF y
  -- the arguments `n γ / m n = γ / (m n / n)` converge
  have ht₁ : Tendsto (fun n : ℕ => γ₁ / ((m₁ n : ℝ) / n)) atTop (𝓝 (γ₁ / α₁)) :=
    tendsto_const_nhds.div hm₁ h₁.ne'
  have ht₂ : Tendsto (fun n : ℕ => γ₂ / ((m₂ n : ℝ) / n)) atTop (𝓝 (γ₂ / α₂)) :=
    tendsto_const_nhds.div hm₂ h₂.ne'
  have hin₁ : ∀ᶠ n : ℕ in atTop, γ₁ / ((m₁ n : ℝ) / n) ∈ integrableExpSet id (F x) :=
    ht₁.eventually (mem_of_superset (isOpen_interior.mem_nhds hγ₁) interior_subset)
  have hin₂ : ∀ᶠ n : ℕ in atTop, γ₂ / ((m₂ n : ℝ) / n) ∈ integrableExpSet id (F y) :=
    ht₂.eventually (mem_of_superset (isOpen_interior.mem_nhds hγ₂) interior_subset)
  have hpos₁ : ∀ᶠ n : ℕ in atTop, 0 < (m₁ n : ℝ) / n := hm₁.eventually (lt_mem_nhds h₁)
  have hpos₂ : ∀ᶠ n : ℕ in atTop, 0 < (m₂ n : ℝ) / n := hm₂.eventually (lt_mem_nhds h₂)
  -- the closed form of the cumulant
  set r₁ : ℕ → ℝ := fun n => Real.log (mgf id (F x) (γ₁ / ((m₁ n : ℝ) / n))) with hr₁
  set r₂ : ℕ → ℝ := fun n => Real.log (mgf id (F y) (γ₂ / ((m₂ n : ℝ) / n))) with hr₂
  have key : ∀ᶠ n : ℕ in atTop, BellWilliams2001.ThresholdPolicy.logMGF P
      (fun ω => γ₁ * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
        γ₂ * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) n =
      (((m₁ n : ℝ) * r₁ n + (m₂ n : ℝ) * r₂ n : ℝ) : EReal) := by
    filter_upwards [hin₁, hin₂, hpos₁, hpos₂, eventually_gt_atTop 0] with n a1 a2 a3 a4 hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e0 : BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => γ₁ * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
          γ₂ * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) n =
        BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => (n * γ₁) * ((∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n) +
          (n * γ₂) * ((∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n)) 1 := by
      unfold BellWilliams2001.ThresholdPolicy.logMGF
      congr 2; funext ω; congr 2; ring
    obtain ⟨f1, f2, f3⟩ := pairwise_logMGF_factorization P F W hW x y hxy (m₁ n) (m₂ n)
      (n * γ₁) (n * γ₂)
    have q₁ : (n : ℝ) * γ₁ / (m₁ n) = γ₁ / ((m₁ n : ℝ) / n) := by
      have : (m₁ n : ℝ) ≠ 0 := by
        intro h; rw [h, zero_div] at a3; exact lt_irrefl _ a3
      field_simp
    have q₂ : (n : ℝ) * γ₂ / (m₂ n) = γ₂ / ((m₂ n : ℝ) / n) := by
      have : (m₂ n : ℝ) ≠ 0 := by
        intro h; rw [h, zero_div] at a4; exact lt_irrefl _ a4
      field_simp
    rw [e0, f1, f2, f3, q₁, q₂, ge8_real _ _ a1, ge8_real _ _ a2]
    simp only [hr₁, hr₂]
    rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul]
    rfl
  refine ⟨key.mono fun n hn => by rw [hn]; exact EReal.coe_ne_top _, ?_⟩
  have hlim : Tendsto (fun n : ℕ => (m₁ n : ℝ) / n * r₁ n + (m₂ n : ℝ) / n * r₂ n) atTop
      (𝓝 (α₁ * Real.log (mgf id (F x) (γ₁ / α₁)) + α₂ * Real.log (mgf id (F y) (γ₂ / α₂)))) :=
    (hm₁.mul (ge8_lim _ _ hγ₁ _ ht₁)).add (hm₂.mul (ge8_lim _ _ hγ₂ _ ht₂))
  rw [ge8_real _ _ (interior_subset hγ₁), ge8_real _ _ (interior_subset hγ₂), EReal.toReal_coe,
    EReal.toReal_coe]
  refine hlim.congr' ?_
  filter_upwards [key, eventually_gt_atTop 0] with n hn hn0
  rw [hn, EReal.toReal_coe]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
  field_simp

