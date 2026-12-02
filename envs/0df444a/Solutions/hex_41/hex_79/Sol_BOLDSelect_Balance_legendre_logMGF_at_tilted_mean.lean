-- Prove2me | solution 1 for BOLDSelect.Balance.legendre_logMGF_at_tilted_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:20:24.770894+00:00
-- url     : https://prove2.me/submissions/de4f8164-5364-4a32-b686-c9445ece2fd7

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma leg1_jensen (F : Measure ℝ) [IsProbabilityMeasure F] (hint : Integrable id F) (p : ℝ)
    (hmean : ∫ t, t ∂F = p) (l : ℝ) :
    ((l * p : ℝ) : EReal) ≤ BellWilliams2001.ThresholdPolicy.logMGF F id l := by
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  have hf : Integrable (fun t : ℝ => Real.exp (l * p) * (1 + l * (t - p))) F := by
    have h1 : Integrable (fun t : ℝ => t) F := hint
    exact ((integrable_const 1).add ((h1.sub (integrable_const p)).const_mul l)).const_mul _
  have hval : ∫ t, Real.exp (l * p) * (1 + l * (t - p)) ∂F = Real.exp (l * p) := by
    have h1 : Integrable (fun t : ℝ => t) F := hint
    rw [integral_const_mul]
    have e : ∫ a, (1 + l * (a - p)) ∂F = ∫ a, ((1 - l * p) + l * a) ∂F := by
      congr 1; ext a; ring
    rw [e, integral_add (integrable_const _) (h1.const_mul l), integral_const, integral_const_mul,
      hmean]
    simp
  have hle : ENNReal.ofReal (Real.exp (l * p)) ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (l * id t)) ∂F := by
    rcases eq_top_or_lt_top (∫⁻ t, ENNReal.ofReal (Real.exp (l * id t)) ∂F) with h | h
    · rw [h]; exact le_top
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[F] fun t => Real.exp (l * id t) :=
      Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
    have hI : Integrable (fun t => Real.exp (l * id t)) F :=
      ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).2 h⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnn]
    apply ENNReal.ofReal_le_ofReal
    rw [← hval]
    refine integral_mono hf hI fun t => ?_
    have := Real.add_one_le_exp (l * (t - p))
    have hexp : Real.exp (l * id t) = Real.exp (l * p) * Real.exp (l * (t - p)) := by
      rw [← Real.exp_add]; simp only [id]; ring_nf
    simp only
    rw [hexp]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have := ENNReal.log_monotone hle
  rwa [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at this

/-- The log-MGF of the tilted law is a shift of the original log-MGF. -/
lemma leg1_tilt_logMGF (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hint : Integrable (fun w => Real.exp (l * w)) F) (γ : ℝ) :
    BellWilliams2001.ThresholdPolicy.logMGF (F.tilted (fun w => l * w)) id (γ - l) =
      ((-Real.log (∫ w, Real.exp (l * w) ∂F) : ℝ) : EReal) +
        BellWilliams2001.ThresholdPolicy.logMGF F id γ := by
  set c := ∫ w, Real.exp (l * w) ∂F with hc
  have hc0 : 0 < c := integral_exp_pos hint
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  rw [lintegral_tilted]
  have hpt : ∀ w : ℝ, ENNReal.ofReal (Real.exp (l * w) / c) *
      ENNReal.ofReal (Real.exp ((γ - l) * id w)) =
      ENNReal.ofReal c⁻¹ * ENNReal.ofReal (Real.exp (γ * id w)) := by
    intro w
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    calc Real.exp (l * w) / c * Real.exp ((γ - l) * id w)
        = c⁻¹ * (Real.exp (l * w) * Real.exp ((γ - l) * w)) := by (try simp only [id, id_eq]); ring
      _ = c⁻¹ * Real.exp (γ * id w) := by
        rw [← Real.exp_add]; (try simp only [id, id_eq]); congr 2; ring
  rw [← hc]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by fun_prop), ENNReal.log_mul_add,
    ENNReal.log_ofReal_of_pos (inv_pos.mpr hc0), Real.log_inv]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) :
    BellWilliams2001.ThresholdPolicy.legendre (BellWilliams2001.ThresholdPolicy.logMGF F id)
        (deriv (cgf id F) l) = ((l * deriv (cgf id F) l - cgf id F l : ℝ) : EReal) := by
  have hint : Integrable (fun w => Real.exp (l * w)) F := by
    have h := interior_subset (s := integrableExpSet id F) hl
    exact h
  have : IsProbabilityMeasure (F.tilted (fun w => l * w)) := isProbabilityMeasure_tilted hint
  set v := deriv (cgf id F) l with hv
  set c := ∫ w, Real.exp (l * w) ∂F with hc
  have hc0 : 0 < c := integral_exp_pos hint
  have hcgf : cgf id F l = Real.log c := by
    simp [cgf, mgf, hc]
  have hL : BellWilliams2001.ThresholdPolicy.logMGF F id l = ((Real.log c : ℝ) : EReal) := by
    unfold BellWilliams2001.ThresholdPolicy.logMGF
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[F] fun t => Real.exp (l * id t) :=
      Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
    show ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (l * ω)) ∂F) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.log_ofReal_of_pos hc0]
  have hintT : Integrable id (F.tilted (fun w => l * w)) := by
    have := (memLp_tilted_mul hl 1).integrable le_rfl
    simpa using this
  have hmean : ∫ w, w ∂(F.tilted (fun w => l * w)) = v := by
    simpa using integral_tilted_mul_self hl
  unfold BellWilliams2001.ThresholdPolicy.legendre
  apply le_antisymm
  · refine iSup_le fun γ => ?_
    have hj := leg1_jensen _ hintT v hmean (γ - l)
    rw [leg1_tilt_logMGF F l hint γ, ← hc] at hj
    rw [hcgf]
    induction h : BellWilliams2001.ThresholdPolicy.logMGF F id γ using EReal.rec with
    | bot =>
      rw [h, EReal.add_bot] at hj
      exact absurd (le_bot_iff.mp hj) (EReal.coe_ne_bot _)
    | top => simp
    | coe L =>
      rw [h] at hj
      rw [← EReal.coe_add] at hj
      have hj' : (γ - l) * v ≤ -Real.log c + L := EReal.coe_le_coe_iff.mp hj
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  · refine le_trans ?_ (le_iSup _ l)
    rw [hL, hcgf, ← EReal.coe_sub]


