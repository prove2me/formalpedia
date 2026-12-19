-- Prove2me | solution 1 for UniformKIV.bounded_bernstein_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:13:43.011378+00:00
-- url     : https://prove2.me/submissions/d4df5130-9880-4dd6-b49c-b2211a9b2f42

import Mathlib
import Theorems.hex_8b.hex_ae.Thm_SupportVectorMachines_Concentration_theorem_6_14_bernstein_hilbert_space

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory

namespace UniformKIV.Bern

lemma thr_arith {σ a τ sn x : ℝ} (hσ : 0 < σ) (ha : 0 < a) (hτ : Real.log 2 ≤ τ) (hsn : 0 < sn)
    (hx : 3 * σ * Real.sqrt τ + 4 * a * τ / sn < x) :
    Real.sqrt (2 * σ ^ 2 * τ / sn ^ 2) + Real.sqrt (σ ^ 2 / sn ^ 2) + 2 * a * τ / (3 * sn ^ 2) ≤
      sn⁻¹ * x := by
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hτ0 : 0 < τ := by linarith
  have e1 : Real.sqrt (2 * σ ^ 2 * τ / sn ^ 2) = σ * Real.sqrt 2 * Real.sqrt τ / sn := by
    rw [Real.sqrt_div' _ (sq_nonneg sn), Real.sqrt_sq hsn.le, Real.sqrt_mul' _ hτ0.le,
      Real.sqrt_mul' _ (sq_nonneg σ), Real.sqrt_sq hσ.le]; ring
  have e2 : Real.sqrt (σ ^ 2 / sn ^ 2) = σ / sn := by
    rw [Real.sqrt_div' _ (sq_nonneg sn), Real.sqrt_sq hsn.le, Real.sqrt_sq hσ.le]
  rw [e1, e2]
  have hs2 : Real.sqrt 2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsτ : 0.83 ≤ Real.sqrt τ := by
    rw [Real.le_sqrt (by norm_num) hτ0.le]; nlinarith
  have hkey : σ * Real.sqrt 2 * Real.sqrt τ + σ + 2 * a * τ / (3 * sn) ≤
      3 * σ * Real.sqrt τ + 4 * a * τ / sn := by
    have h1 : σ * Real.sqrt 2 * Real.sqrt τ + σ ≤ 3 * σ * Real.sqrt τ := by
      have h3 : 1 ≤ (3 - Real.sqrt 2) * Real.sqrt τ := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hσ.le]
    have h2 : 2 * a * τ / (3 * sn) ≤ 4 * a * τ / sn := by
      rw [div_le_div_iff₀ (by positivity) hsn]; nlinarith [mul_pos (mul_pos ha hτ0) hsn]
    linarith
  have : σ * Real.sqrt 2 * Real.sqrt τ / sn + σ / sn + 2 * a * τ / (3 * sn ^ 2) =
      sn⁻¹ * (σ * Real.sqrt 2 * Real.sqrt τ + σ + 2 * a * τ / (3 * sn)) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left (hkey.trans hx.le) (inv_nonneg.2 hsn.le)

end UniformKIV.Bern

open UniformKIV.Bern in
theorem solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (ρ : Measure H) [IsProbabilityMeasure ρ] (a σ : ℝ) (hσ : 0 ≤ σ)
    (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) (hmean : ∫ x, x ∂ρ = 0) (hvar : ∫ x, ‖x‖ ^ 2 ∂ρ ≤ σ ^ 2)
    (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    (Measure.pi (fun _ : Fin n => ρ)
      {u | 3 * σ * Real.sqrt (Real.log (2 / η)) + 4 * a * Real.log (2 / η) / Real.sqrt n <
        ‖(Real.sqrt n)⁻¹ • ∑ i, u i‖}).toReal ≤ η := by
  classical
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hint2 : Integrable (fun x : H => ‖x‖ ^ 2) ρ := by
    refine (integrable_const (a ^ 2)).mono' (continuous_norm.pow 2).aestronglyMeasurable
      (ha.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  -- degenerate case: the summands vanish almost surely
  by_cases hdeg : σ = 0 ∨ a ≤ 0
  · have hz : ∀ᵐ x ∂ρ, x = 0 := by
      rcases hdeg with h | h
      · subst h
        have h0 : ∫ x, ‖x‖ ^ 2 ∂ρ = 0 := le_antisymm (by simpa using hvar)
          (integral_nonneg fun x => by positivity)
        have := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint2).1 h0
        exact this.mono fun x hx => by simpa using hx
      · exact ha.mono fun x hx => norm_le_zero_iff.1 (hx.trans h)
    have hthr : 0 ≤ 3 * σ * Real.sqrt (Real.log (2 / η)) + 4 * a * Real.log (2 / η) / Real.sqrt n := by
      obtain ⟨x0, hx0⟩ := ha.exists
      have ha0 : 0 ≤ a := (norm_nonneg _).trans hx0
      have : 0 ≤ Real.log (2 / η) := Real.log_nonneg (by rw [le_div_iff₀ hη0]; linarith)
      positivity
    have hS : (Measure.pi fun _ : Fin n => ρ) (⋃ i, (fun u : Fin n → H => u i) ⁻¹' {0}ᶜ) = 0 :=
      measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ (ae_iff.1 hz)
    have hsub : {u : Fin n → H | 3 * σ * Real.sqrt (Real.log (2 / η)) +
        4 * a * Real.log (2 / η) / Real.sqrt n < ‖(Real.sqrt n)⁻¹ • ∑ i, u i‖} ⊆
        ⋃ i, (fun u : Fin n → H => u i) ⁻¹' {0}ᶜ := by
      intro u hu
      by_contra hc
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
        not_exists, not_not] at hc
      have hu' : 3 * σ * Real.sqrt (Real.log (2 / η)) + 4 * a * Real.log (2 / η) / Real.sqrt n <
        ‖(Real.sqrt n)⁻¹ • ∑ i, u i‖ := hu
      simp [hc] at hu'
      linarith
    rw [measure_mono_null hsub hS, ENNReal.toReal_zero]; exact hη0.le
  push_neg at hdeg
  obtain ⟨hσ0, ha0⟩ := hdeg
  have hσ0' : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
  set τ := Real.log (2 / η) with hτdef
  have hτ2 : Real.log 2 ≤ τ := Real.log_le_log two_pos (by rw [le_div_iff₀ hη0]; linarith)
  have hτ0 : 0 < τ := lt_of_lt_of_le (Real.log_pos one_lt_two) hτ2
  have hB := SupportVectorMachines.Concentration.theorem_6_14_bernstein_hilbert_space
    (Measure.pi fun _ : Fin n => ρ) a σ ha0 hσ0' n (by omega) (fun i u => u i)
    (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ => fun x : H => x) (fun _ => aemeasurable_id))
    (fun i => by
      have e := integral_comp_eval (μ := fun _ : Fin n => ρ) (i := i) (f := fun x : H => x)
        aestronglyMeasurable_id
      try simp only at e
      rw [e]; exact hmean)
    (fun i => (measurePreserving_eval (fun _ : Fin n => ρ) i).quasiMeasurePreserving.ae
      (p := fun x : H => ‖x‖ ≤ a) ha)
    (fun i => by
      have e := integral_comp_eval (μ := fun _ : Fin n => ρ) (i := i) (f := fun x : H => ‖x‖ ^ 2)
        (continuous_norm.pow 2).aestronglyMeasurable
      try simp only at e
      rw [e]; exact hvar)
    τ hτ0
  have hexp : Real.exp (-τ) = η / 2 := by
    rw [hτdef, Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  rw [hexp] at hB
  refine le_trans ?_ (hB.trans (by linarith))
  rw [← measureReal_def]
  refine measureReal_mono (fun u hu => ?_)
  have hu' : 3 * σ * Real.sqrt τ + 4 * a * τ / Real.sqrt n < ‖(Real.sqrt n)⁻¹ • ∑ i, u i‖ := hu
  show Real.sqrt (2 * σ ^ 2 * τ / n) + Real.sqrt (σ ^ 2 / n) + 2 * a * τ / (3 * n) ≤
    ‖(1 / (n : ℝ)) • ∑ i, u i‖
  have hn' : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
  have hT := thr_arith hσ0' ha0 hτ2 hsn hu'
  rw [← hn'] at hT
  have e : (1 / (n : ℝ)) = (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), one_div]
  have hnorm : ‖(1 / (n : ℝ)) • ∑ i, u i‖ = (Real.sqrt n)⁻¹ * ‖(Real.sqrt n)⁻¹ • ∑ i, u i‖ := by
    rw [e, mul_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsn]
  rw [hnorm]; exact hT
