-- Prove2me | solution 1 for Kyprianou.Ch06.snSourcePositiveMeanInfimumLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:29:29.82269+00:00
-- url     : https://prove2.me/submissions/34b23628-bcdd-43c9-8ec4-36baad31ff89

import Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
import Theorems.hex_49.hex_41.Thm_Kyprianou_Ch06_snFiniteMeanLargeNegativeJumpIntegrable
import Theorems.hex_cc.hex_92.Thm_Kyprianou_Ch06_snPositiveMeanIntegratedTailInfimumLimit
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_35.hex_33.Thm_Kyprianou_Ch06_Bridges_negRealLevyProcessV2
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set Kyprianou.Ch06 AvramDividend.Classical
open scoped NNReal ENNReal Topology Pointwise
set_option autoImplicit false

/-- Transfer the positive-mean integrated-tail infimum limit to the Chapter 6 source law. -/
theorem solution {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (b mu : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Ioi 0) = 0)
    (hMean : Integrable (X 1) P ∧ (∫ w, X 1 w ∂P) = mu ∧ 0 < mu) :
    ∀ q : ℝ, 0 < q →
      Tendsto (fun t : NNReal => ∫ w,
        Real.exp (-q*runningMaximum (fun u w => -X u w) t w) ∂P)
        atTop (nhds (mu/(mu+q*(sigma2:ℝ)/2+
          ∫ t in Ioi (0:ℝ), (1-Real.exp (-q*t))*(nu (Iio (-t))).toReal))) := by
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
  have hLarge : IntegrableOn (fun y : ℝ => y) (Iic (-1:ℝ)) L.ν := by
    rw [hnu]
    exact snFiniteMeanLargeNegativeJumpIntegrable P X b mu sigma2 nu
      hX hTriplet hNoPositiveJumps hMean
  intro q hq
  have hlim := ((snPositiveMeanIntegratedTailInfimumLimit P.completion F L mu hML hLarge).2 q hq).2
  rw [hs,hnu] at hlim
  have hZ := Bridges.negRealLevyProcessV2 P X hX
  have hfun (t : NNReal) : (∫ w, Real.exp (q *
      sInf ((fun s : NNReal => L.X s w) '' Iic t)) ∂P.completion) =
      ∫ w, Real.exp (-q*runningMaximum (fun u w => -X u w) t w) ∂P := by
    have he : (fun w => Real.exp (q*sInf ((fun s : NNReal => L.X s w) '' Iic t))) =ᵐ[P.completion]
        (fun w : NullMeasurableSpace Omega P =>
          Real.exp (-q*runningMaximum (fun u w => -X u w) t w)) := by
      filter_upwards [hEq] with w hw
      have hI : (fun s : NNReal => L.X s w) '' Iic t =
          (fun s : NNReal => X s w) '' Icc 0 t := by
        ext r
        simp [hw,Y,Iic,mem_Icc,zero_le]
      rw [hI]
      change Real.exp (q * sInf ((fun s : NNReal => X s w) '' Icc 0 t)) =
        Real.exp (-q * sSup ((fun u : NNReal => -X u w) '' Icc 0 t))
      have hneg : (fun u : NNReal => -X u w) '' Icc 0 t =
          -((fun u : NNReal => X u w) '' Icc 0 t) := by
        ext r
        simp [neg_eq_iff_eq_neg]
      rw [hneg,Real.sSup_neg]
      congr 1
      ring
    rw [integral_congr_ae he]
    have hmax := Bridges.randomMaximumAEMeasurableAllTimesV2 P
      (fun u w => -X u w) hZ (fun _ => t) aemeasurable_const
    exact hInt _ ((aemeasurable_const.mul hmax).exp).aestronglyMeasurable
  have heq : (fun t : NNReal => ∫ w, Real.exp (q*
      sInf ((fun s : NNReal => L.X s w) '' Iic t)) ∂P.completion) =
      (fun t : NNReal => ∫ w, Real.exp (-q*
        runningMaximum (fun u w => -X u w) t w) ∂P) := funext hfun
  rw [heq] at hlim
  convert hlim using 1 <;> ring
