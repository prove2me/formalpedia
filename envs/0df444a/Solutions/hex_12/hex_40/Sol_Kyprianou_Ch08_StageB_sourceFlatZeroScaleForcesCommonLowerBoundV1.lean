-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceFlatZeroScaleForcesCommonLowerBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:58:07.082342+00:00
-- url     : https://prove2.me/submissions/13c4dc42-01aa-495c-9485-5233f8106fd3

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_c4.hex_8c.Thm_Kyprianou_Ch08_StageB_sourceSuppliedUpperIntervalScaleRatioV1
import Theorems.hex_0a.hex_5e.Thm_Kyprianou_Ch08_StageB_source_result81_strict_exit_clocks_aemeasurable
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (b : ℝ) (hb : 0 < b)
    (hflat : ∀ c : ℝ, b ≤ c → W 0 b = W 0 c) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, -b ≤ D.X t ω := by
  let Y := shifted D.X b
  let L := tauMinus Y 0
  let U (n : ℕ) := tauPlus Y (b + (n : ℝ))
  have hEv (n : ℕ) : ∀ᵐ ω ∂P, U n ω < L ω := by
    let B := {ω | U n ω < L ω}
    have hbn : b ≤ b + (n : ℝ) := le_add_of_nonneg_right (by positivity)
    have h := sourceSuppliedUpperIntervalScaleRatioV1 Ω P D ψ W hψ hW
      0 b (b+(n:ℝ)) le_rfl (hb.trans_le hbn) hbn
    have h₁ : upBeforeDownExpectation P D.X 0 b (b+(n:ℝ)) = 1 := by
      rw [h.2,hflat _ hbn,div_self h.1.ne']
    have hm := source_result81_strict_exit_clocks_aemeasurable Ω P D b (b+(n:ℝ))
    have hBm : NullMeasurableSet B P := nullMeasurableSet_lt hm.1 hm.2
    have hEq : (fun ω => if U n ω < L ω then discountedAt 0 (U n ω) else 0) =
        B.indicator (fun _ => (1 : ℝ)) := by
      funext ω
      by_cases hw : U n ω < L ω
      · have hfin : U n ω ≠ ⊤ := ne_top_of_lt hw
        cases he : U n ω with
        | top => exact (hfin he).elim
        | coe t =>
          have hBω : ω ∈ B := hw
          rw [if_pos (he ▸ hw), Set.indicator_of_mem hBω]
          simp [discountedAt]
      · simp [B, hw]
    unfold upBeforeDownExpectation at h₁
    change (∫ ω, (if U n ω < L ω then discountedAt 0 (U n ω) else 0) ∂P) = 1 at h₁
    rw [hEq, integral_indicator₀ hBm, setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h₁
    have hPB : P B = 1 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P B) ENNReal.one_ne_top).1
      (by simpa using h₁)
    exact (mem_ae_iff_prob_eq_one₀ hBm).2 hPB
  filter_upwards [ae_all_iff.mpr hEv,D.levy.cadlag_ae] with ω hω hc
  intro t
  have ht0 : D.X 0 ω = 0 := congrFun D.levy.start_zero ω
  rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from zero_le) with rfl | ht
  · simpa [ht0] using hb.le
  by_contra! hbad
  have hLt : L ω ≤ (t : WithTop ℝ≥0) := by
    apply sInf_le
    exact ⟨t,ht,rfl,by change b + D.X t ω < 0; linarith⟩
  obtain ⟨K,hK⟩ := Kyprianou.Ch01.cadlag_runningSup_bddAbove (fun s => D.X s ω) hc (t+1)
  obtain ⟨n,hn⟩ := exists_nat_gt K
  have hUb : ((t+1 : ℝ≥0) : WithTop ℝ≥0) ≤ U n ω := by
    apply le_sInf
    rintro _ ⟨s,hs,rfl,hcross⟩
    apply WithTop.coe_le_coe.mpr
    by_contra! hst
    have hk := hK ⟨s,hst.le,rfl⟩
    change b + (n : ℝ) < b + D.X s ω at hcross
    linarith
  have htU : (t : WithTop ℝ≥0) < U n ω :=
    (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right _ zero_lt_one)).trans_le hUb
  exact (not_lt_of_ge (hLt.trans htU.le)) (hω n)
