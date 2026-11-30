-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.zeroProcessCanonicalExcursionLawV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:45:00.236539+00:00
-- url     : https://prove2.me/submissions/a924fc99-3cab-44e2-bdc4-e40503a11479

import Theorems.hex_01.hex_9e.Thm_Kyprianou_Ch06_Bridges_zeroPathProbabilityOneAEV2
import Theorems.hex_0d.hex_14.Thm_Kyprianou_Ch06_Bridges_zeroPathExcursionConfigurationV2
import Theorems.hex_00.hex_ae.Thm_Kyprianou_Ch06_Bridges_abstractZeroPoissonRandomMeasureV2
import Theorems.hex_48.hex_e2.Thm_Kyprianou_Ch06_Bridges_abstractPoissonRandomMeasureAEModificationV2
import Theorems.hex_98.hex_83.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionMarkProjectionsMeasurableV2
import Theorems.hex_5f.hex_bf.Thm_Kyprianou_Ch06_finiteTotalLocalTimeAttainedV2
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Dirac
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

/-- Regenerative Poisson excursion law with killing. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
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
        P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (hZero : P {w | ∀ t : NNReal, X t w = 0} = 1) :
    let E := ExcursionMarkV2
    let config := preterminalExcursionConfigurationV2 X L
    let life := totalLocalTimeV2 L
    let term := terminalExcursionV2 X L
    let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
    let Marked := NNReal × E
    let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
    let actual : Omega → WithTop NNReal × Option E × Measure Marked :=
      fun omega => (life omega, term omega, config omega)
    ∃ n : Measure E, SigmaFinite n ∧ MeasurableSet Einf ∧
      n Einf < ⊤ ∧
      (∀ t : NNReal,
        P {omega | (t : WithTop NNReal) < life omega} =
          ENNReal.ofReal (Real.exp (-((n Einf).toReal) * (t : Real)))) ∧
      (P {omega | ∀ t : NNReal, X t omega = 0} = 1 →
        n = 0 ∧ ∀ᵐ omega ∂P,
          life omega = ⊤ ∧ term omega = none ∧ config omega = 0) ∧
      (P {omega | ¬ BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        n Einf = 0 ∧
        ∃ N : Omega → Measure Marked,
          (∀ᵐ omega ∂P, N omega = config omega) ∧
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 P
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) N) ∧
      (P {omega | BddAbove (Set.range (fun t : NNReal => X t omega))} = 1 →
        (P {omega | ∀ t : NNReal, X t omega = 0} ≠ 1 → 0 < n Einf) ∧
        ∃ (Q : Measure State) (hQ : IsProbabilityMeasure Q),
          letI : IsProbabilityMeasure Q := hQ
          Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 Q
            ((Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))).prod n) (fun z => z.1) ∧
          (∀ᵐ z ∂Q, ∃ A : Set Marked,
            A.Countable ∧
            (∀ a ∈ A, 0 < a.1) ∧
            (∀ a ∈ A, ∀ b ∈ A, a.1 = b.1 → a = b) ∧
            z.1 = Measure.sum (fun a : A => Measure.dirac a.val) ∧
            z.2.2.2 = z.1.restrict
              {a : Marked | (a.1 : WithTop NNReal) < z.2.1} ∧
            (if z.2.1 = ⊤ then
              z.2.2.1 = none ∧ ∀ a ∈ A, excursionLifetimeV2 a.2 ≠ ⊤
            else
              ∃ m : E, z.2.2.1 = some m ∧
                (z.2.1.untopD 0, m) ∈ A ∧ excursionLifetimeV2 m = ⊤ ∧
                ∀ a ∈ A, excursionLifetimeV2 a.2 = ⊤ →
                  z.2.1 ≤ (a.1 : WithTop NNReal))) ∧
          Measure.map actual P = Measure.map (fun z : State => z.2) Q) := by
  classical
  dsimp only
  let E := ExcursionMarkV2
  let Marked := NNReal × E
  let State := Measure Marked × WithTop NNReal × Option E × Measure Marked
  let Einf : Set E := {z | excursionLifetimeV2 z = ⊤}
  let life := totalLocalTimeV2 L
  let term := terminalExcursionV2 X L
  let config := preterminalExcursionConfigurationV2 X L
  have hzero := Bridges.zeroPathProbabilityOneAEV2 P X hX hZero
  have hatt := finiteTotalLocalTimeAttainedV2 P X F L hX hLocal hComplete
    hAdapted hIndependentOfPast
  have hgood : ∀ᵐ w ∂P, life w = ⊤ ∧ term w = none ∧ config w = 0 := by
    filter_upwards [hzero,hatt,hLocal.2.2.2.1] with w hz ha hl
    exact Bridges.zeroPathExcursionConfigurationV2 X L w hz hl.2.1 hl.2.2 ha
  have hE : MeasurableSet Einf :=
    measurableSet_eq_fun Bridges.canonicalExcursionMarkProjectionsMeasurableV2.1
      measurable_const
  have hi : ((Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))).prod
      (0 : Measure E)) = (0 : Measure Marked) := by simp
  refine ⟨(0 : Measure E),inferInstance,hE,by simp,?_,?_,?_,?_⟩
  · intro t
    have h : {w | (t : WithTop NNReal) < life w} =ᵐ[P] (univ : Set Omega) := by
      filter_upwards [hgood] with w hw
      change ((t : WithTop NNReal) < life w) = True
      rw [hw.1]
      exact eq_true (WithTop.coe_lt_top t)
    rw [measure_congr h,measure_univ]
    simp
  · intro _
    exact ⟨rfl,hgood⟩
  · intro _
    refine ⟨by simp, (fun _ => 0),hgood.mono (fun _ h => h.2.2.symm),?_⟩
    rw [hi]
    exact Bridges.abstractZeroPoissonRandomMeasureV2 P
  · intro _
    refine ⟨fun h => False.elim (h hZero),?_⟩
    let z0 : State := (0,⊤,none,0)
    let Q : Measure State := Measure.dirac z0
    have hQ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
    have hM0 : MeasurableSet {m : Measure Marked | m = 0} := by
      have he : {m : Measure Marked | m = 0} = {m : Measure Marked | m univ = 0} := by
        ext m
        exact Measure.measure_univ_eq_zero.symm
      rw [he]
      exact measurableSet_eq_fun (Measure.measurable_coe MeasurableSet.univ)
        measurable_const
    have hn : MeasurableSet ({none} : Set (Option E)) := by
      unfold instMeasurableSpaceOption_definitions
      apply MeasurableSpace.measurableSet_comap.mpr
      refine ⟨Set.range (Sum.inl : Unit → Unit ⊕ E),measurableSet_range_inl,?_⟩
      ext o
      cases o <;> simp
    have hS : MeasurableSet {z : State | z.1 = 0 ∧ z.2.1 = ⊤ ∧
        z.2.2.1 = none ∧ z.2.2.2 = 0} :=
      (measurable_fst hM0).inter
        ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
          (((measurable_fst.comp (measurable_snd.comp measurable_snd)) hn).inter
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)) hM0)))
    have hstate : ∀ᵐ z ∂Q, z.1 = 0 ∧ z.2.1 = ⊤ ∧
        z.2.2.1 = none ∧ z.2.2.2 = 0 := by
      change ∀ᵐ z ∂Measure.dirac z0, z.1 = 0 ∧ z.2.1 = ⊤ ∧
        z.2.2.1 = none ∧ z.2.2.2 = 0
      exact (ae_dirac_iff hS).mpr (by simp [z0])
    refine ⟨Q,hQ,?_,?_,?_⟩
    · rw [hi]
      exact Bridges.abstractPoissonRandomMeasureAEModificationV2 Q 0
        (fun _ => 0) (fun z => z.1)
        (Bridges.abstractZeroPoissonRandomMeasureV2 Q) measurable_fst
        (hstate.mono fun _ h => h.1.symm)
    · filter_upwards [hstate] with z hz
      refine ⟨∅,Set.countable_empty,by simp,by simp,?_,?_,?_⟩
      · rw [hz.1]
        ext B hB
        rw [Measure.sum_apply _ hB]
        simp
      · rw [hz.1,hz.2.2.2]
        simp
      · simp [hz.2.1,hz.2.2.1]
    · let c : WithTop NNReal × Option E × Measure Marked := (⊤,none,0)
      have he : (fun w => (life w,term w,config w)) =ᵐ[P] fun _ => c := by
        filter_upwards [hgood] with w hw
        simp [c,hw.1,hw.2.1,hw.2.2]
      have he' : (fun z : State => z.2) =ᵐ[Q] fun _ => c := by
        filter_upwards [hstate] with z hz
        change (z.2.1,z.2.2.1,z.2.2.2) = c
        simp [c,hz.2.1,hz.2.2.1,hz.2.2.2]
      change P.map (fun w => (life w,term w,config w)) = Q.map (fun z : State => z.2)
      rw [Measure.map_congr he,Measure.map_congr he',Measure.map_const,Measure.map_const]
      simp
