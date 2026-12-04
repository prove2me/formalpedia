-- Prove2me | solution 1 for borelPredictableCompensationFromFutureIndependenceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T14:10:40.182163+00:00
-- url     : https://prove2.me/submissions/3cb6170f-8479-4f5b-95c7-5795fb59e7e1

import Theorems.hex_78.hex_2f.Thm_Kyprianou_Ch04_actualPoissonFutureIndependenceV1
import Theorems.hex_11.hex_6e.Thm_Kyprianou_Ch04_predictableCompensationFromRectangleCounts
import Mathlib.Probability.Independence.Integration
import Theorems.hex_6c.hex_9d.Thm_ProbabilityTheory_integral_id_poissonMeasure
import Theorems.hex_b5.hex_16.Thm_ProbabilityTheory_integrable_id_poissonMeasure
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

private theorem independentNonnegativeCountAndPastIndicatorMomentV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (N : Ω → ENNReal) (A : Set Ω) (hN : Measurable N) (hA : MeasurableSet A)
    (hi : IndepFun N (A.indicator (fun _ => (1 : ENNReal))) P) :
    (∫⁻ w, N w * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      (∫⁻ w, N w ∂P) * P A := by
  let g : Ω → ENNReal := A.indicator (fun _ => (1 : ENNReal))
  let f : ENNReal × ENNReal → ENNReal := fun z => z.1 * z.2
  have hg : Measurable g := measurable_const.indicator hA
  have hf : Measurable f := measurable_fst.mul measurable_snd
  have he := IndepFun.map_prod_eq_prod_map_map hN.aemeasurable hg.aemeasurable hi
  have hint : ∀ (a : ENNReal), (∫⁻ b, a * b ∂P.map g) = a * ∫⁻ b, b ∂P.map g :=
    fun a => lintegral_const_mul a measurable_id
  calc
    (∫⁻ w, N w * g w ∂P) =
      (∫⁻ z, f z ∂P.map (fun w => (N w,g w))) := (lintegral_map hf (hN.prodMk hg)).symm
    _ = ∫⁻ z, f z ∂(P.map N).prod (P.map g) := by rw [he]
    _ = ∫⁻ a, ∫⁻ b, a * b ∂P.map g ∂P.map N := lintegral_prod f hf.aemeasurable
    _ = (∫⁻ a, a ∂P.map N) * ∫⁻ b, b ∂P.map g := by
      simp_rw [hint]
      exact lintegral_mul_const _ measurable_id
    _ = (∫⁻ w, N w ∂P) * P A := by
      rw [lintegral_map (show Measurable (fun a : ENNReal => a) from measurable_id) hN,
        lintegral_map (show Measurable (fun a : ENNReal => a) from measurable_id) hg]
      congr 1
      exact lintegral_indicator_one hA

open LevyStochCalc.Poisson Kyprianou.Ch04
open scoped NNReal

private theorem physicalPoissonCountAllMeansV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (N : PoissonRandomMeasure.{0,0,0} P ν) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∫⁻ w, N.N w B ∂P) = referenceIntensity ν B := by
  let c := referenceIntensity ν B
  by_cases hc : c = ⊤
  · rw [show referenceIntensity ν B = ⊤ from hc]
    calc
      (∫⁻ w, N.N w B ∂P) = ∫⁻ _w : Ω, (⊤ : ENNReal) ∂P :=
        lintegral_congr_ae (N.infinite_at_infinite_intensity hB hc)
      _ = ⊤ := by simp
  · let k : NNReal := c.toNNReal
    have hm := N.poisson_law hB hc
    have hPo (r : NNReal) :
        (∫⁻ n : ℕ, (n : ENNReal) ∂ProbabilityTheory.poissonMeasure r) = (r : ENNReal) := by
      have he := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (ProbabilityTheory.integrable_id_poissonMeasure r) (Filter.Eventually.of_forall fun n : ℕ => Nat.cast_nonneg (α := ℝ) n)
      rw [ProbabilityTheory.integral_id_poissonMeasure] at he
      simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] using he.symm
    calc
      (∫⁻ w, N.N w B ∂P) = ∫⁻ p : ENNReal, p ∂P.map (fun w => N.N w B) :=
        (lintegral_map (show Measurable (fun p : ENNReal => p) from measurable_id) (N.measurable_eval hB)).symm
      _ = ∫⁻ n : ℕ, (n : ENNReal) ∂ProbabilityTheory.poissonMeasure k := by
        rw [hm]
        change (∫⁻ p : ENNReal, p ∂(Measure.map (fun n : ℕ => (n : ENNReal))
          (ProbabilityTheory.poissonMeasure k))) = _
        exact lintegral_map (show Measurable (fun p : ENNReal => p) from measurable_id)
          (measurable_of_countable _)
      _ = (k : ENNReal) := hPo k
      _ = referenceIntensity ν B := ENNReal.coe_toNNReal hc

private theorem futureIndependentPoissonRectangleMomentV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hInd : IsFutureIndependentPoissonMeasure P ν F N)
    (u t : NNReal) (B : Set ℝ) (A : Set Ω)
    (hut : u ≤ t) (hB : MeasurableSet B) (hA : MeasurableSet[F u] A) :
    (∫⁻ w, N.N w (Ioc (u : ℝ) (t : ℝ) ×ˢ B) * A.indicator (fun _ => (1 : ENNReal)) w ∂P) =
      referenceIntensity ν (Ioc (u : ℝ) (t : ℝ) ×ˢ B) * P A := by
  let R : Set (ℝ × ℝ) := Ioc (u : ℝ) (t : ℝ) ×ˢ B
  let f : Ω → ENNReal := fun w => N.N w R
  let g : Ω → ENNReal := A.indicator (fun _ => 1)
  have hR : MeasurableSet R := measurableSet_Ioc.prod hB
  have hf : Measurable f := N.measurable_eval hR
  have hg : Measurable[F u] g := measurable_const.indicator hA
  have hi : IndepFun f g P := by
    change Indep (MeasurableSpace.comap f inferInstance) (MeasurableSpace.comap g inferInstance) P
    exact ProbabilityTheory.indep_of_indep_of_le_right (hInd u t B hut hB)
      (measurable_iff_comap_le.mp hg)
  rw [independentNonnegativeCountAndPastIndicatorMomentV1 P f A hf (F.le u A hA) hi]
  rw [physicalPoissonCountAllMeansV1 P ν N R hR]

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hInd : IsFutureIndependentPoissonMeasure P ν F N)
    (psi : ℝ → ℝ → Ω → ENNReal)
    (hPsi : Measurable[F.predictable.prod inferInstance]
      (fun z : (NNReal × Ω) × ℝ => psi (z.1.1 : ℝ) z.2 z.1.2)) :
    ∀ t : NNReal,
      (∫⁻ w, ∫⁻ z in Icc (0 : ℝ) (t : ℝ) ×ˢ univ, psi z.1 z.2 w ∂(N.N w) ∂P) =
      (∫⁻ w, ∫⁻ s in Icc (0 : ℝ) (t : ℝ), (∫⁻ mark, psi s mark w ∂ν) ∂volume ∂P) := by
  exact Kyprianou.Ch04.predictableCompensationFromRectangleCounts P ν F N
    (futureIndependentPoissonRectangleMomentV1 P ν F N hInd) psi hPsi

