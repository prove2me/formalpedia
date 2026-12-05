-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_nonnegative_tilt_density_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:46:17.483647+00:00
-- url     : https://prove2.me/submissions/4b2f03f3-3584-44c0-963c-062dcf1d90fe

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Definitions.hex_f5.hex_17.Def_Kyprianou_Ch03_EsscherDensity
import Theorems.hex_cc.hex_d8.Thm_Kyprianou_Ch03_expMoment_forward
import Theorems.hex_7b.hex_a9.Thm_Kyprianou_Ch03_esscherDensityMartingaleRightContinuousV1
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set MeasureTheory Filter Topology ProbabilityTheory Kyprianou.Ch08
open scoped NNReal ENNReal

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    let Z := fun (t : ℝ≥0) w => Real.exp (θ * D.X t w - ψ θ * (t : ℝ))
    Martingale Z F P ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t) ∧
      (∀ t : ℝ≥0, (∫ w, Z t w ∂P) = 1) := by
  intro Z
  have hin (t : ℝ≥0) : Integrable (fun w => Real.exp (θ * D.X t w)) P := by
    by_cases ht : 0 < t
    · exact (hψ θ t hθ ht).1
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      simp [ht0,D.levy.start_zero,integrable_const]
  have hmass (t : ℝ≥0) : (∫ w, Z t w ∂P) = 1 := by
    by_cases ht : 0 < t
    · have hlog := (hψ θ t hθ ht).2
      let I := ∫ w, Real.exp (θ * D.X t w) ∂P
      have hI : 0 < I := (integral_pos_iff_support_of_nonneg
        (fun w => Real.exp_nonneg _) (hin t)).2 (by
          have hA : Function.support (fun w => Real.exp (θ * D.X t w)) = Set.univ := by
            ext w; simp [Function.mem_support, (Real.exp_pos _).ne']
          rw [hA, measure_univ]; norm_num)
      change ψ θ = Real.log I / (t : ℝ) at hlog
      have htc : (t : ℝ) ≠ 0 := ne_of_gt (NNReal.coe_pos.mpr ht)
      have hprod : ψ θ * (t : ℝ) = Real.log I := (eq_div_iff htc).mp hlog
      calc
        _ = Real.exp (-Real.log I) * I := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          exact ae_of_all P (fun w => by simp only [Z,hprod,← Real.exp_add]; congr 1; ring)
        _ = 1 := by rw [Real.exp_neg, Real.exp_log hI, inv_mul_cancel₀ hI.ne']
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      simp [Z,ht0,D.levy.start_zero]
  have hlarge := Kyprianou.Ch03.expMoment_forward P D.X D.levy D.triplet D.characteristic θ hin
  have h := Kyprianou.Ch03.esscherDensityMartingaleRightContinuousV1 P F D.X D.levy hF
    D.triplet D.characteristic θ hlarge
  have hlog := (hψ θ 1 hθ (by positivity)).2
  change ψ θ = Real.log (∫ w, Real.exp (θ * D.X 1 w) ∂P) / ((1 : ℝ≥0) : ℝ) at hlog
  simp only [NNReal.coe_one, div_one] at hlog
  have hEq : Kyprianou.Ch03.esscherDensity D.X θ
      (Real.log (∫ w, Real.exp (θ * D.X 1 w) ∂P)) = Z := by
    rw [← hlog]
    rfl
  have hm : Martingale Z F P := hEq ▸ h.1
  have hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t :=
    hEq ▸ h.2
  exact ⟨hm,hr,hmass⟩
