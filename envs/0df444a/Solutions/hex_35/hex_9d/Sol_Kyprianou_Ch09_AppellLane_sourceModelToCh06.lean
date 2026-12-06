-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.sourceModelToCh06
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:52:32.671556+00:00
-- url     : https://prove2.me/submissions/1d4f32e1-f19b-434e-a308-5815a198cdd5

import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ)
    (levyMeasure : Measure ℝ) (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hlevyMeasure : Kyprianou.Ch09.B1.IsJumpMeasureFor P X levyMeasure) :
    Kyprianou.Ch06.IsRealLevyProcess P X ∧
      ∃ b σ2, Kyprianou.Ch06.IsLevyKhintchineTriplet P X b σ2 levyMeasure := by
  have hMeas (t : ℝ≥0) : Measurable (X t) := by
    have hFt : Measurable[F t] (X t) := by
      apply Measurable.of_comap_le
      rw [hX.2.1 t]
      apply le_sup_of_le_left
      unfold PerfCorrMSQ.natFiltr
      exact le_iSup_of_le t (le_iSup_of_le le_rfl le_rfl)
    exact hFt.mono (F.le t) le_rfl
  constructor
  · refine ⟨hMeas, Eventually.of_forall fun w => by rw [hX.1.start_zero], ?_, ?_, ?_⟩
    · intro s t
      have h := (hX.1.stationary_increments s t).map_eq
      change Measure.map (fun w => X (s+t) w - X s w) P =
        Measure.map (fun w => X t w - X 0 w) P at h
      simpa only [hX.1.start_zero, sub_zero] using h
    · intro n times htimes A hA
      have h := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (hX.1.indep_increments n times htimes.monotone)) Finset.univ (sets := A) (fun i _ => hA i)
      have he : {w : Ω | ∀ i : Fin n, X (times i.succ) w - X (times i.castSucc) w ∈ A i} =
          ⋂ i ∈ Finset.univ, (fun w : Ω =>
            X (times i.succ) w - X (times i.castSucc) w) ⁻¹' A i := by
        ext w
        simp only [mem_setOf_eq, mem_iInter, Finset.mem_univ, true_implies, mem_preimage]
      rw [he]
      exact h
    · filter_upwards [hX.1.cadlag_ae] with w hw
      exact fun t => ⟨(hw t).1, Or.inr (hw t).2⟩
  · obtain ⟨hzero, hm, b, v, hv, htr⟩ := hlevyMeasure
    let σ2 : ℝ≥0 := ⟨v,hv⟩
    have hInt : Integrable (fun x : ℝ => min 1 (x^2)) levyMeasure := integrableOn_univ.mp hm
    have hpos : ∀ᵐ x : ℝ ∂levyMeasure, 0 ≤ min 1 (x^2) :=
      Eventually.of_forall fun x => le_min zero_le_one (sq_nonneg x)
    have hBound := (hasFiniteIntegral_iff_ofReal hpos).mp hInt.2
    refine ⟨b, σ2, hzero, hBound, ?_, ?_⟩
    · intro θ
      simpa only [Complex.ofReal_mul, mul_assoc, mul_ite, mul_one, mul_zero]
        using (htr θ).1
    · intro t θ
      have hσ : ((σ2 : ℝ) : ℂ) = (v : ℂ) := rfl
      simpa only [Complex.ofReal_mul, Complex.ofReal_div, hσ,
        Complex.ofReal_pow, Complex.ofReal_ofNat, mul_assoc, mul_ite, mul_one, mul_zero]
        using (htr θ).2 t
