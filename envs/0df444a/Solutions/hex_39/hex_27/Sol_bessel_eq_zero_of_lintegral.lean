-- Prove2me | solution 1 for bessel_eq_zero_of_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:47.772337+00:00
-- url     : https://prove2.me/submissions/1192f90f-c2cb-4b6a-afd7-4370883883ef

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_14.hex_16.Thm_bessel_energy_hasDerivAt
public import Theorems.hex_94.hex_77.Thm_bessel_energy_deriv_ge
public import Theorems.hex_cc.hex_bc.Thm_IsAdmissiblePath_hasDerivWithinAt


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k a : ℝ} (hk : 0 < k) (ha : 0 ≤ a) {n : ℤ} {f f' : ℝ → ℂ}
    (hf : ∀ ρ, a < ρ → HasDerivAt f (f' ρ) ρ)
    (hf' : ∀ ρ, a < ρ →
      HasDerivAt f' (-(f' ρ) / ρ - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * f ρ) ρ)
    (hfin : ∫⁻ ρ in Ioi a, ENNReal.ofReal (ρ * (‖f' ρ‖ ^ 2 + ‖f ρ‖ ^ 2)) ≠ ∞) :
    ∀ ρ, a < ρ → f ρ = 0 := by
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ,
      E = fun r => r * (‖f' r + f r / (2 * r)‖ ^ 2 + k ^ 2 * ‖f r‖ ^ 2) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun r => (((n : ℝ) ^ 2 - 1 / 4) / r *
      (star (f r) * (f' r + f r / (2 * r)) + star (f' r + f r / (2 * r)) * f r)).re := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |(n : ℝ) ^ 2 - 1 / 4| / k := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hE0 : ∀ r, 0 < r → 0 ≤ E r := fun r hr => by rw [hE]; positivity
  have hdE : ∀ r, a < r → HasDerivAt E (D r) r := fun r hr => by
    rw [hE, hD]; exact bessel_energy_hasDerivAt (ha.trans_lt hr) (hf r hr) (hf' r hr)
  have hDge : ∀ r, a < r → -(c / r ^ 2) * E r ≤ D r := fun r hr => by
    rw [hE, hD, hc]; exact bessel_energy_deriv_ge hk (ha.trans_lt hr) _ _
  -- Grönwall
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun r => E r * Real.exp (-c * r⁻¹) := ⟨_, rfl⟩
  have hdQ : ∀ r, a < r → HasDerivAt Q
      (D r * Real.exp (-c * r⁻¹) + E r * (Real.exp (-c * r⁻¹) * (-c * -(r ^ 2)⁻¹))) r := by
    intro r hr
    rw [hQ]
    exact (hdE r hr).mul (((hasDerivAt_inv (ha.trans_lt hr).ne').const_mul (-c)).exp)
  have hQmono : MonotoneOn Q (Ioi a) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi a) (f' := fun r =>
      D r * Real.exp (-c * r⁻¹) + E r * (Real.exp (-c * r⁻¹) * (-c * -(r ^ 2)⁻¹)))
      (fun r hr => (hdQ r hr).continuousAt.continuousWithinAt) (fun r hr => ?_) (fun r hr => ?_)
    · rw [interior_Ioi] at hr ⊢; exact (hdQ r hr).hasDerivWithinAt
    · rw [interior_Ioi] at hr
      have := hDge r hr
      have he := Real.exp_pos (-c * r⁻¹)
      have : 0 ≤ D r + E r * (c / r ^ 2) := by linarith
      calc (0 : ℝ) ≤ Real.exp (-c * r⁻¹) * (D r + E r * (c / r ^ 2)) := by positivity
        _ = _ := by field_simp
  -- contradiction
  intro ρ0 hρ0
  by_contra hne
  have hρ0p : 0 < ρ0 := ha.trans_lt hρ0
  have hEρ0 : 0 < E ρ0 := by
    rw [hE]
    have : 0 < ‖f ρ0‖ := norm_pos_iff.2 hne
    positivity
  set δ := Q ρ0 with hδ
  have hδ0 : 0 < δ := by rw [hδ, hQ]; positivity
  set C : ℝ := 2 + 1 / (2 * ρ0 ^ 2) + k ^ 2 with hC
  have hC0 : 0 < C := by positivity
  have hlow : ∀ r, ρ0 < r → δ / C ≤ r * (‖f' r‖ ^ 2 + ‖f r‖ ^ 2) := by
    intro r hr
    have hr0 : 0 < r := hρ0p.trans hr
    have h1 : δ ≤ Q r := hQmono hρ0 (hρ0.trans hr) hr.le
    have h2 : Q r ≤ E r := by
      rw [hQ]
      exact mul_le_of_le_one_right (hE0 r hr0)
        (Real.exp_le_one_iff.2 (by have := inv_pos.2 hr0; nlinarith))
    have h3 : E r ≤ C * (r * (‖f' r‖ ^ 2 + ‖f r‖ ^ 2)) := by
      rw [hE]
      have hn : ‖f' r + f r / (2 * r)‖ ≤ ‖f' r‖ + ‖f r‖ / (2 * r) := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
        norm_num
      have hsq : ‖f' r + f r / (2 * r)‖ ^ 2 ≤ 2 * ‖f' r‖ ^ 2 + ‖f r‖ ^ 2 / (2 * ρ0 ^ 2) := by
        have h4 : (‖f' r‖ + ‖f r‖ / (2 * r)) ^ 2 ≤ 2 * ‖f' r‖ ^ 2 + 2 * (‖f r‖ / (2 * r)) ^ 2 := by
          nlinarith [sq_nonneg (‖f' r‖ - ‖f r‖ / (2 * r))]
        have h5 : 2 * (‖f r‖ / (2 * r)) ^ 2 ≤ ‖f r‖ ^ 2 / (2 * ρ0 ^ 2) := by
          rw [div_pow, mul_pow]
          have : ρ0 ^ 2 ≤ r ^ 2 := by nlinarith
          calc 2 * (‖f r‖ ^ 2 / (2 ^ 2 * r ^ 2)) = ‖f r‖ ^ 2 / (2 * r ^ 2) := by ring
            _ ≤ ‖f r‖ ^ 2 / (2 * ρ0 ^ 2) := by gcongr
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]
      have : 0 ≤ ‖f' r‖ ^ 2 := by positivity
      have : 0 ≤ ‖f r‖ ^ 2 := by positivity
      have : 0 ≤ ‖f r‖ ^ 2 / (2 * ρ0 ^ 2) := by positivity
      calc r * (‖f' r + f r / (2 * r)‖ ^ 2 + k ^ 2 * ‖f r‖ ^ 2)
          ≤ r * (2 * ‖f' r‖ ^ 2 + ‖f r‖ ^ 2 / (2 * ρ0 ^ 2) + k ^ 2 * ‖f r‖ ^ 2) := by gcongr
        _ ≤ C * (r * (‖f' r‖ ^ 2 + ‖f r‖ ^ 2)) := by
          rw [hC]
          have : 0 ≤ 1 / (2 * ρ0 ^ 2) * ‖f' r‖ ^ 2 + k ^ 2 * ‖f' r‖ ^ 2 + 2 * ‖f r‖ ^ 2 := by
            positivity
          have e : ‖f r‖ ^ 2 / (2 * ρ0 ^ 2) = 1 / (2 * ρ0 ^ 2) * ‖f r‖ ^ 2 := by ring
          rw [e]; nlinarith
    rw [div_le_iff₀ hC0]; nlinarith
  apply hfin
  refine eq_top_iff.2 ?_
  calc (∞ : ℝ≥0∞) = ∫⁻ _ in Ioi ρ0, ENNReal.ofReal (δ / C) := by
        rw [setLIntegral_const, Real.volume_Ioi, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    _ ≤ ∫⁻ r in Ioi ρ0, ENNReal.ofReal (r * (‖f' r‖ ^ 2 + ‖f r‖ ^ 2)) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall
          fun r hr => ENNReal.ofReal_le_ofReal (hlow r hr)))
    _ ≤ _ := lintegral_mono_set (Ioi_subset_Ioi hρ0.le)
