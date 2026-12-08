-- Prove2me | solution 1 for Noba2018.Periodic.positive_drift_classical
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:32:20.803039+00:00
-- url     : https://prove2.me/submissions/851d1308-bfb8-4a98-bb7f-0729382e15ce

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_8a.hex_ad.Thm_Noba2018_Periodic_Bridges_positiveDriftScaleExplicit
import Theorems.hex_51.hex_da.Thm_Noba2018_Periodic_Bridges_zeroJumpDeterministicPath
import Theorems.hex_e3.hex_6c.Thm_Noba2018_Periodic_Bridges_exponentialScaleClassicalBarrierZero
import Theorems.hex_65.hex_35.Thm_Noba2018_Periodic_Bridges_deterministicClassicalBarrierGeometry
import Theorems.hex_36.hex_6f.Thm_Noba2018_Periodic_Bridges_deterministicZeroBarrierCash
import Theorems.hex_ca.hex_cc.Thm_Noba2018_Periodic_Bridges_stoppedDividendCashPrefixBound
import Theorems.hex_1d.hex_6a.Thm_Noba2018_Periodic_Bridges_openCashPrefixEnvelope
import Theorems.hex_f1.hex_d6.Thm_Noba2018_Periodic_Bridges_discountedMeasureLEOfPrefixLE
import Theorems.hex_bb.hex_08.Thm_Noba2018_Periodic_Bridges_discountedDeterministicReferenceCash
import Theorems.hex_32.hex_b4.Thm_AvramDividend_Classical_barrierStrategy_admissibleLe_nonnegative_barrier
import Theorems.hex_ec.hex_e0.Thm_AvramDividend_Classical_barrierStrategy_eq_add_initial_excess_above_barrier
import Theorems.hex_a0.hex_df.Thm_AvramDividend_Classical_dividendValue_add_initial_lump

open Set Filter MeasureTheory AvramDividend.Classical Noba2018.Periodic.Bridges
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hF : 𝓕.IsRightContinuous)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, L.X t ω = L.c * (t : ℝ)) ∧
    (∀ x : ℝ, W x = if x < 0 then 0 else Real.exp (q*x/L.c)/L.c) ∧
    cstar W = 0 ∧
    (∀ x ≥ 0, valueFunction L q x = ENNReal.ofReal (x + L.c/q)) := by
  letI : IsProbabilityMeasure P := L.isProbability
  have hp := zeroJumpDeterministicPath L hν hσ
  have hw := positiveDriftScaleExplicit L hc hσ hν q hq W hW
  have hbar := exponentialScaleClassicalBarrierZero q L.c hq hc W hw
  refine ⟨hp, hw, hbar, ?_⟩
  have hd : L.drift = L.c := by simp [SpectrallyNegativeLevy.drift,hν]
  have hpathZero : ∀ᵐ w ∂P, (∀ t : ℝ≥0, runningSup L t w = L.drift * (t : ℝ)) ∧
      ruinTime L 0 (barrierStrategy L 0 0) w = ⊤ := by
    filter_upwards [hp] with w hw
    have H := deterministicClassicalBarrierGeometry L w hc.le hw
    exact ⟨by simpa only [hd] using H.1, (H.2 0 le_rfl).2⟩
  have hZero := deterministicZeroBarrierCash L q hq (by rw [hd]; exact hc.le) hpathZero
  rw [hd] at hZero
  have hAdm (x : ℝ) (hx : 0 ≤ x) := barrierStrategy_admissibleLe_nonnegative_barrier L x 0 hx (by simp)
  have hAtt (x : ℝ) (hx : 0 ≤ x) : dividendValue L q x (barrierStrategy L x 0) =
      ENNReal.ofReal (x+L.c/q) := by
    rcases hx.eq_or_lt with rfl | hx'
    · simpa only [zero_add] using hZero
    · have hAdd := dividendValue_add_initial_lump L q x 0 (by simp) hx'
        (barrierStrategy L 0 0) (hAdm 0 le_rfl)
      rw [barrierStrategy_eq_add_initial_excess_above_barrier L x 0 (by simp) hx', hAdd, hZero, sub_zero,
        ← ENNReal.ofReal_add hx (div_nonneg hc.le hq.le)]
  intro x hx
  refine le_antisymm ?_ ?_
  · unfold valueFunction
    refine iSup_le fun D => iSup_le fun hD => ?_
    let ν : Measure ℝ := ENNReal.ofReal x • Measure.dirac 0 +
      ENNReal.ofReal L.c • volume.restrict (Ioi 0)
    let f : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.exp (-(q*t)))
    have hRef : (∫⁻ t, f t ∂ν) = ENNReal.ofReal (x+L.c/q) :=
      discountedDeterministicReferenceCash q L.c x hq hc.le hx
    unfold dividendValue
    change (∫⁻ w, ∫⁻ t in paymentTimes (ruinTime L x D w), f t ∂(dividendMeasure D w) ∂P) ≤ _
    have hBound : ∀ᵐ w ∂P,
        (∫⁻ t in paymentTimes (ruinTime L x D w), f t ∂(dividendMeasure D w)) ≤
          ENNReal.ofReal (x+L.c/q) := by
      filter_upwards [hp] with w hw
      rw [← hRef]
      apply discountedMeasureLEOfPrefixLE _ ν q hq
      intro t
      by_cases ht : 0 < t
      · have hb := stoppedDividendCashPrefixBound L x hx hc.le w hw D hD
          (fun μ b C H => by
            have he := openCashPrefixEnvelope μ C 0 b (by simp)
              (fun s hs hsb => by simpa using H s hs hsb)
            simpa using he) t ht
        have hNt : ν (Iio t) = ENNReal.ofReal (x+L.c*t) := by
          have hr : Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t := by ext y; simp [and_comm]
          unfold ν
          rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
            Measure.dirac_apply_of_mem (show (0 : ℝ) ∈ Iio t from ht), Measure.restrict_apply measurableSet_Iio, hr,
            Real.volume_Ioo, sub_zero, smul_eq_mul, smul_eq_mul, mul_one,
            ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add hx (mul_nonneg hc.le ht.le)]
        exact hb.trans_eq hNt.symm
      · rw [Measure.restrict_apply measurableSet_Iio]
        have he : Iio t ∩ paymentTimes (ruinTime L x D w) = ∅ := by
          apply eq_empty_iff_forall_notMem.2
          rintro y ⟨hy, hy'⟩
          exact ht (hy'.1.trans_lt hy)
        rw [he,measure_empty]
        exact bot_le
    exact (lintegral_mono_ae hBound).trans (by simp)
  · rw [← hAtt x hx]
    unfold valueFunction
    exact le_iSup_of_le (barrierStrategy L x 0)
      (le_iSup (fun _ : IsAdmissible L x (barrierStrategy L x 0) =>
        dividendValue L q x (barrierStrategy L x 0)) (hAdm x hx).1)
