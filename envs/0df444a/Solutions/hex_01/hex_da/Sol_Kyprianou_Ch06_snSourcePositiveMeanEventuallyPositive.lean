-- Prove2me | solution 1 for Kyprianou.Ch06.snSourcePositiveMeanEventuallyPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:08:16.124171+00:00
-- url     : https://prove2.me/submissions/c4efa623-917a-4a76-a8f6-22923d88293e

import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Theorems.hex_89.hex_26.Thm_Kyprianou_Ch06_realLevyIntegerSkeletonStrongLaw
import Theorems.hex_01.hex_5d.Thm_Kyprianou_Ch06_snIntegerEscapeAndBoundedInfimumEventuallyPositive
import Theorems.hex_4b.hex_c1.Thm_Kyprianou_Ch06_snPositiveMeanInfimumLimit
import Theorems.hex_06.hex_b7.Thm_Kyprianou_Ch04_limitingDrawdown_positiveMeanClassification
import Theorems.hex_12.hex_57.Thm_Kyprianou_Ch04_nonpositiveSecantSlopeIff
import Theorems.hex_15.hex_50.Thm_Kyprianou_Ch04_infimumLimitSupport
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology Pointwise
set_option autoImplicit false

/-- The finite positive mean spectrally negative source is eventually strictly positive. -/
theorem solution {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (b mu : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧ (∫ w, X 1 w ∂P) = mu ∧ 0 < mu) :
    ∀ᵐ w ∂P, ∃ a : NNReal, ∀ t > a, 0 < X t w := by
  let Y : NNReal → NullMeasurableSpace Omega P → ℝ := fun t w => X t w
  let _ : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  have hId : @Measurable (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) := fun _ hs => hs.nullMeasurableSet
  have hmap : @Measure.map (NullMeasurableSpace Omega P) Omega inferInstance mOmega
      (fun w => w) P.completion = P := by
    ext A hA
    rw [Measure.map_apply hId hA]
    rfl
  have hInt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Omega → E) (hf : AEStronglyMeasurable f P) :
      (∫ w : NullMeasurableSpace Omega P, f w ∂P.completion) = ∫ w, f w ∂P := by
    have hh := integral_map hId.aemeasurable
      (show AEStronglyMeasurable f (@Measure.map (NullMeasurableSpace Omega P) Omega
        inferInstance mOmega (fun w => w) P.completion) by rw [hmap]; exact hf)
    rw [hmap] at hh
    exact hh.symm
  have hmapf (f : Omega → ℝ) (hf : Measurable f) :
      P.completion.map (fun w : NullMeasurableSpace Omega P => f w) = P.map f := by
    have hfc : Measurable (fun w : NullMeasurableSpace Omega P => f w) :=
      fun _ hs => (hf hs).nullMeasurableSet
    ext A hA
    rw [Measure.map_apply hfc hA,Measure.map_apply hf hA]
    rfl
  have hY : IsRealLevyProcess P.completion Y := by
    refine ⟨fun t _ hs => (hX.1 t hs).nullMeasurableSet,
      hX.2.1,?_,hX.2.2.2.1,hX.2.2.2.2⟩
    intro s t
    exact (hmapf _ ((hX.1 (s+t)).sub (hX.1 s))).trans
      ((hX.2.2.1 s t).trans (hmapf _ (hX.1 t)).symm)
  have hT : IsLevyKhintchineTriplet P.completion Y b sigma2 nu := by
    refine ⟨hTriplet.1,hTriplet.2.1,hTriplet.2.2.1,?_⟩
    intro t theta
    change (∫ w : NullMeasurableSpace Omega P,
      Complex.exp (Complex.I*(↑(theta*X t w):ℂ)) ∂P.completion) = _
    have hm : Measurable (fun w : Omega => Complex.exp (Complex.I*(↑(theta*X t w):ℂ))) := by
      have h := hX.1 t
      fun_prop
    exact (hInt (fun w : Omega => Complex.exp (Complex.I*(↑(theta*X t w):ℂ)))
      hm.aestronglyMeasurable).trans (hTriplet.2.2.2 t theta)
  have hNeg : nu (Ici 0) = 0 := by
    rw [show Ici (0:ℝ) = Ioi 0 ∪ {0} by ext t; simp [le_iff_lt_or_eq,eq_comm]]
    apply le_antisymm _ (zero_le)
    exact (measure_union_le _ _).trans (by rw [hNoPositiveJumps,hTriplet.1,add_zero])
  obtain ⟨F,L,hEq,hb,hs,hnu⟩ :=
    Bridges.spectrallyNegativeSourceToAvram P.completion Y b sigma2 nu hY hT hNeg
  have hmY : Integrable (Y 1) P.completion := by
    have hh := (integrable_map_measure
      (show AEStronglyMeasurable (X 1) (@Measure.map (NullMeasurableSpace Omega P) Omega
        inferInstance mOmega (fun w => w) P.completion) by
          rw [hmap]; exact hMean.1.aestronglyMeasurable) hId.aemeasurable)
    apply hh.mp
    rw [hmap]
    exact hMean.1
  have hEq1 : L.X 1 =ᵐ[P.completion] Y 1 := hEq.mono fun w hw => hw 1
  have hML : Integrable (L.X 1) P.completion ∧
      (∫ w, L.X 1 w ∂P.completion) = mu ∧ 0 < mu := by
    refine ⟨hmY.congr hEq1.symm,?_,hMean.2.2⟩
    rw [integral_congr_ae hEq1]
    exact (hInt _ hMean.1.aestronglyMeasurable).trans hMean.2.1
  have hStrong := realLevyIntegerSkeletonStrongLaw P X hX hMean.1
  rw [hMean.2.1] at hStrong
  have hEscape : ∀ᵐ w ∂P.completion, Tendsto (fun n : ℕ => L.X (n:NNReal) w) atTop atTop := by
    filter_upwards [show ∀ᵐ w ∂P.completion, Tendsto
      (fun n : ℕ => (n:ℝ)⁻¹*X (n:NNReal) w) atTop (nhds mu) from hStrong,hEq] with w hw he
    have ht := Tendsto.atTop_mul_pos hMean.2.2 (tendsto_natCast_atTop_atTop (R:=ℝ)) hw
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (n:ℝ)*((n:ℝ)⁻¹*X (n:NNReal) w) = L.X (n:NNReal) w
    rw [← mul_assoc,mul_inv_cancel₀ hn0,one_mul,he]
  have hNot : ¬ (∀ᵐ w ∂P.completion, Antitone (fun t : NNReal => L.X t w)) := by
    intro h
    have hneg := (integral_nonpos_of_ae (show ∀ᵐ w ∂P.completion, L.X 1 w ≤ 0 by
      filter_upwards [h] with w hw
      have hz := hw (show (0:NNReal) ≤ 1 from zero_le)
      change L.X 1 w ≤ L.X 0 w at hz
      rw [L.X_zero] at hz
      exact hz) : (∫ w, L.X 1 w ∂P.completion) ≤ 0)
    linarith [hML.2.1,hML.2.2]
  have hSlope := (snPositiveMeanInfimumLimit P.completion F L mu hML).1
  have hzero : L.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hcv := levy_laplace_exponent_convexOn_nonnegative L
  have hpos : ¬ (∀ ε : ℝ, 0 < ε → ∃ x : ℝ, 0 < x ∧ L.ψ x < ε*x) := by
    intro h
    have hn := (Kyprianou.Ch04.nonpositiveSecantSlopeIff L.ψ hcv hzero).mp h
    rw [hSlope,max_eq_right hMean.2.2.le] at hn
    linarith [hMean.2.2]
  have hmass := Kyprianou.Ch04.limitingDrawdown_positiveMeanClassification P.completion F L hNot hpos
  have hBdd : ∀ᵐ w ∂P.completion, BddBelow (range (fun t : NNReal => L.X t w)) := by
    apply (ae_iff_measure_eq ((Kyprianou.Ch04.infimumLimitSupport P.completion F L 1 zero_lt_one).1.nullMeasurableSet)).mpr
    rw [measure_univ]
    exact (ENNReal.toReal_eq_one_iff _).mp hmass
  have hFinal := snIntegerEscapeAndBoundedInfimumEventuallyPositive P.completion F L hEscape hBdd
  have hSource : ∀ᵐ w ∂P.completion, ∃ a : NNReal, ∀ t > a, 0 < X t w := by
    filter_upwards [hFinal,hEq] with w hw he
    obtain ⟨a,ha⟩ := hw
    exact ⟨a,fun t ht => by simpa [he t,Y] using ha t ht⟩
  exact hSource
