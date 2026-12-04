-- Prove2me | solution 1 for bivariateLifetimeModelJointLaplaceGivesGenuineTripletAndScalarLawsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:50:32.085178+00:00
-- url     : https://prove2.me/submissions/6c19de59-7a06-4539-9abe-a6246a6a44f2

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Exponential
import Theorems.hex_97.hex_d5.Thm_Kyprianou_Ch06_Bridges_bivariateProjectionSubordinator
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
import Theorems.hex_84.hex_d5.Thm_nonnegativeBivariateExponentialMarginalsAdmitLevyTripletV1
import Theorems.hex_ea.hex_6a.Thm_Kyprianou_Ch06_Bridges_subordinatorToPublished
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch05
open scoped ENNReal NNReal Topology
set_option autoImplicit false

/-- An independent lifetime and joint exponential Laplace marginals of
a nonnegative bivariate process provide exactly the genuine Chapter 5
killed bivariate subordinator triplet. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : NNReal → Ω → NNReal × NNReal) (D : Ω → WithTop NNReal) (η : ℝ)
    (hZ : IsBivariateSubordinator P Z) (hZero : ∀ w, Z 0 w = (0,0))
    (hD : Measurable D) (hEta : 0 ≤ η)
    (hDZero : η = 0 → ∀ w, D w = ⊤)
    (hSurv : ∀ t : NNReal, P {w | (t:WithTop NNReal) < D w} =
      ENNReal.ofReal (Real.exp (-η*(t:ℝ))))
    (hIndep : IndepFun D (fun w t => Z t w) P)
    (k : ℝ → ℝ → ℝ)
    (hLap : ∀ (t : NNReal) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      (∫ w, Real.exp (-a*((Z t w).1:ℝ)-b*((Z t w).2:ℝ)) ∂P) =
        Real.exp (-(t:ℝ)*k a b))
    (hLim : Tendsto (fun a : ℝ => k a a) (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    ∃ (dT dH : ℝ) (Pi : Measure (ℝ × ℝ)),
      Pi {(0,0)} = 0 ∧
      Kyprianou.Ch05.IsKilledBivariateSubordinator P (fun t w => ((Z t w).1:ℝ))
        (fun t w => ((Z t w).2:ℝ)) D η dT dH Pi := by
  let law (t : ℝ) : ProbabilityMeasure (NNReal × NNReal) :=
    ⟨P.map (Z t.toNNReal),⟨by
      rw [Measure.map_apply (hZ.1 _) MeasurableSet.univ,preimage_univ,measure_univ]⟩⟩
  have hLaw (t a b : ℝ) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (∫ z : NNReal × NNReal, Real.exp (-a*(z.1:ℝ)-b*(z.2:ℝ)) ∂(law t : Measure _)) =
        Real.exp (-t*k a b) := by
    have hm : Measurable (fun z : NNReal × NNReal => Real.exp (-a*(z.1:ℝ)-b*(z.2:ℝ))) :=
      Real.continuous_exp.measurable.comp
        ((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).sub
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_snd)))
    change (∫ z : NNReal × NNReal, Real.exp (-a*(z.1:ℝ)-b*(z.2:ℝ)) ∂(P.map (Z t.toNNReal))) = _
    rw [integral_map (hZ.1 _).aemeasurable hm.aestronglyMeasurable,
      hLap _ a b ha hb,Real.coe_toNNReal _ ht.le]
  obtain ⟨dT,dH,Pi,hDT,hDH,hSupp,hPi0,hPiInt,hL⟩ :=
    nonnegativeBivariateExponentialMarginalsAdmitLevyTripletV1 law k hLaw hLim
  let c (f : NNReal → NNReal × NNReal) (t : NNReal) : ℝ × ℝ :=
    ((f t).1,(f t).2)
  have hc : Measurable c := by
    apply measurable_pi_lambda
    intro t
    exact (NNReal.continuous_coe.measurable.comp (measurable_pi_apply t).fst).prodMk
      (NNReal.continuous_coe.measurable.comp (measurable_pi_apply t).snd)
  have hJ := hIndep.comp measurable_id hc
  have hT : IsSubordinatorProcess P (fun t w => ((Z t w).1:ℝ)) :=
    Kyprianou.Ch06.Bridges.bivariateProjectionSubordinator P Z hZ
      (fun z : NNReal × NNReal => (z.1:ℝ)) (NNReal.continuous_coe.comp continuous_fst)
      (fun _ _ h => NNReal.coe_le_coe.mpr h.1) rfl
      (fun _ _ h => NNReal.coe_sub h.1)
  have hH : IsSubordinatorProcess P (fun t w => ((Z t w).2:ℝ)) :=
    Kyprianou.Ch06.Bridges.bivariateProjectionSubordinator P Z hZ
      (fun z : NNReal × NNReal => (z.2:ℝ)) (NNReal.continuous_coe.comp continuous_snd)
      (fun _ _ h => NNReal.coe_le_coe.mpr h.2) rfl
      (fun _ _ h => NNReal.coe_sub h.2)
  have hScalarT : Kyprianou.Ch03.IsSubordinator P (fun t w => ((Z t w).1:ℝ)) := by
    have he : (fun (t : NNReal) w => if t = 0 then 0 else ((Z t w).1:ℝ)) =
        (fun t w => ((Z t w).1:ℝ)) := by
      funext t w
      by_cases ht : t = 0 <;> simp [ht,hZero]
    exact he ▸ (Kyprianou.Ch06.Bridges.subordinatorToPublished P _ hT)
  have hScalarH : Kyprianou.Ch03.IsSubordinator P (fun t w => ((Z t w).2:ℝ)) := by
    have he : (fun (t : NNReal) w => if t = 0 then 0 else ((Z t w).2:ℝ)) =
        (fun t w => ((Z t w).2:ℝ)) := by
      funext t w
      by_cases ht : t = 0 <;> simp [ht,hZero]
    exact he ▸ (Kyprianou.Ch06.Bridges.subordinatorToPublished P _ hH)
  refine ⟨dT,dH,Pi,hPi0,?_⟩
  refine ⟨hScalarT,hScalarH,hEta,hDT,hDH,hD,hDZero,hSurv,?_ ,
    hSupp,hPiInt,?_⟩
  · exact hJ
  · intro t a b ha hb
    rw [hLap t a b ha hb,hL a b ha hb]
