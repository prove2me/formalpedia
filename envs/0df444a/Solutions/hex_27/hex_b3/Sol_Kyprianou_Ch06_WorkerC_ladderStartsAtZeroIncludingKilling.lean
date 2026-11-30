-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.ladderStartsAtZeroIncludingKilling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:01:59.825839+00:00
-- url     : https://prove2.me/submissions/db2baf14-fce9-4e53-8916-d48d26d0da54

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧
        (∀ i : Fin k, X (s + times i) omega - X s omega ∈ A i)} =
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i}) :
    let bounded : Set Omega :=
      {omega | BddAbove (Set.range (fun t : NNReal => X t omega))}
    let totalLocalTime : Omega → WithTop NNReal := fun omega =>
      sSup ((fun t : NNReal => (L t omega : WithTop NNReal)) '' Set.univ)
    let ladder : NNReal → Omega → NNReal × NNReal := fun t omega =>
      ((inverseLocalTime L t omega).untopD 0,
        (runningMaximum X
          ((inverseLocalTime L t omega).untopD 0) omega).toNNReal)
    let killed : Omega → NNReal → WithTop NNReal × WithTop NNReal :=
      fun omega t => if (t : WithTop NNReal) < totalLocalTime omega then
        (((ladder t omega).1 : WithTop NNReal), ((ladder t omega).2 : WithTop NNReal))
      else (⊤, ⊤)
    (∀ᵐ omega ∂P, ladder 0 omega = (0, 0)) := by
  dsimp only
  filter_upwards [hX.2.1, hLocal.2.2.2.1] with w hz hw
  obtain ⟨f, hf, hsupp⟩ := hw.2.2
  let μ := f.measure + ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac (0 : NNReal)
  have hcontact : (0 : NNReal) ∈ MaximumContactTimes X w := by
    change X 0 w = runningMaximum X 0 w
    simp [runningMaximum, Icc_self]
  have hsupport : (0 : NNReal) ∈ μ.support := by
    change (0 : NNReal) ∈ (f.measure +
      ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac 0).support
    rw [hsupp]
    exact subset_closure hcontact
  have hpositive (e : NNReal) (he : 0 < e) : 0 < L e w := by
    by_contra hn
    have hLe : L e w = 0 := le_antisymm (le_of_not_gt hn) zero_le
    have hL0 : L 0 w = 0 := le_antisymm
      ((hw.2.1 (zero_le : (0 : NNReal) ≤ e)).trans_eq hLe) zero_le
    have hμ : μ = f.measure := by simp [μ, hL0]
    have hAtom : f.measure {0} = 0 := by
      have hf0 : Function.leftLim (fun t : NNReal => f t) 0 = f 0 :=
        leftLim_eq_of_isBot (fun _ => bot_le)
      rw [StieltjesFunction.measure_singleton, hf0, sub_self, ENNReal.ofReal_zero]
    have hIoc : f.measure (Ioc 0 e) = 0 := by
      rw [StieltjesFunction.measure_Ioc, hf, hf, hLe, hL0]
      simp
    have hnull : μ (Iio e) = 0 := by
      rw [hμ]
      apply le_antisymm _ bot_le
      calc
        f.measure (Iio e) ≤ f.measure ({0} ∪ Ioc 0 e) := measure_mono (by
          intro t ht
          by_cases h : t = 0
          · exact Or.inl h
          · exact Or.inr ⟨bot_lt_iff_ne_bot.mpr h, le_of_lt ht⟩)
        _ ≤ f.measure {0} + f.measure (Ioc 0 e) := measure_union_le _ _
        _ = 0 := by rw [hAtom, hIoc, add_zero]
    exact (ne_of_gt ((Measure.mem_support_iff_forall 0).mp hsupport
      (Iio e) (Iio_mem_nhds he))) hnull
  have hinv : inverseLocalTime L 0 w = 0 := by
    cases h : inverseLocalTime L 0 w using WithTop.recTopCoe with
    | top =>
      have hle : inverseLocalTime L 0 w ≤ ((1 : NNReal) : WithTop NNReal) :=
        sInf_le ⟨1,hpositive 1 zero_lt_one,rfl⟩
      rw [h] at hle
      exact (WithTop.not_top_le_coe 1 hle).elim
    | coe u =>
      by_contra hn
      have hu : 0 < u := by
        apply bot_lt_iff_ne_bot.mpr
        intro hu
        apply hn
        simp [hu]
      have hle : inverseLocalTime L 0 w ≤ ((u / 2 : NNReal) : WithTop NNReal) :=
        sInf_le ⟨u / 2, hpositive _ (by positivity), rfl⟩
      rw [h] at hle
      exact (not_le_of_gt (half_lt_self hu)) (WithTop.coe_le_coe.mp hle)
  simp [hinv, runningMaximum, Icc_self, hz]
