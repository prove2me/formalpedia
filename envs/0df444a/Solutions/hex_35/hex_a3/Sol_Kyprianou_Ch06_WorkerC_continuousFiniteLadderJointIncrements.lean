-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.continuousFiniteLadderJointIncrements
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T14:10:57.703542+00:00
-- url     : https://prove2.me/submissions/f54abc25-75ce-4554-a880-96f7e608eb9a

import Theorems.hex_f0.hex_01.Thm_Kyprianou_Ch06_WorkerC_continuousLadderIncrementRegeneration
import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
import Theorems.hex_b7.hex_05.Thm_Kyprianou_Ch06_WorkerC_orderedLadderIncrementProduct
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Theorems.hex_ab.hex_f5.Thm_Kyprianou_Ch06_WorkerC_continuousInverseContact
import Theorems.hex_0b.hex_76.Thm_Kyprianou_Ch06_WorkerC_finiteLadderMeasurableMonotone
import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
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
    (∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) →
    (∀ᵐ omega ∂P, ∀ t : NNReal, inverseLocalTime L t omega ≠ ⊤) →
      (∀ s t : NNReal,
        Measure.map (fun omega => ladder (s + t) omega - ladder s omega) P =
          Measure.map (ladder t) P) ∧
      (∀ (k : Nat) (times : Fin (k + 1) → NNReal),
        StrictMono times →
          ∀ A : Fin k → Set (NNReal × NNReal),
            (∀ i, MeasurableSet (A i)) →
            P {omega | ∀ i : Fin k,
              ladder (times i.succ) omega -
                ladder (times i.castSucc) omega ∈ A i} =
              ∏ i : Fin k,
                P {omega | ladder (times i.succ) omega -
                  ladder (times i.castSucc) omega ∈ A i}) := by
  classical
  dsimp only
  intro hc hf
  let T : NNReal → Omega → WithTop NNReal := fun r w => inverseLocalTime L r w
  let Y : NNReal → Omega → NNReal × NNReal := fun r w =>
    ((T r w).untopD 0,(runningMaximum X ((T r w).untopD 0) w).toNNReal)
  have hStop (r : NNReal) : IsStopTime F (T r) :=
    (Kyprianou.Ch06.inverseLocalTimeStoppingTimesComplete P F X L hLocal hComplete r).1
  have hNest (a b : NNReal) (hab : a ≤ b) :=
    Kyprianou.Ch06.WorkerC.stoppedInformationNestedTimes F (T a) (T b)
      hLocal.1.1 (hStop a) (hStop b) (fun w =>
        (Kyprianou.Ch06.WorkerC.inverseClockSurvivalAndMonotonicity L w).1 hab)
  have hContact : ∀ᵐ w ∂P, ∀ r,
      X ((T r w).untopD 0) w = runningMaximum X ((T r w).untopD 0) w := by
    filter_upwards [hf,hc,hLocal.2.2.2.1,hX.2.2.2.2] with w hw hcw hl hx
    intro r
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (hw r)
    have hR : T r w = (u : WithTop NNReal) := hu.symm
    have hb (v : NNReal) : BddAbove ((fun z : NNReal => X z w) '' Icc 0 v) := by
      have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
        (fun z => X z w) (fun z => (hx z).1) (fun z => by
          rcases (hx z).2 with h | h
          · subst z
            exact ⟨X 0 w,by simp⟩
          · exact h) v
      obtain ⟨b,hb⟩ := h
      exact ⟨b,fun y ⟨v,hv,hy⟩ => hy ▸ hb ⟨⟨v,hv⟩,rfl⟩⟩
    have hlevel := (Kyprianou.Ch06.WorkerC.continuousInverseRestart L w hl.2.1
      hcw.1 hcw.2 r u hR).1
    have he := Kyprianou.Ch06.WorkerC.continuousInverseContact X L w
      (fun z => (hx z).1) hb hl.2.1 hl.2.2 r u hR hlevel
    simpa only [hR,WithTop.untopD_coe] using he
  have hY (r : NNReal) : @Measurable Omega (NNReal × NNReal)
      (InformationAtStop F (T r)) inferInstance (Y r) := by
    have ht := (hNest r r le_rfl).2
    have hx := Kyprianou.Ch06.WorkerC.stoppedRealEvaluationComplete P F hLocal.1 hComplete
      X hAdapted (by filter_upwards [hX.2.2.2.2] with w hw; exact fun t => (hw t).1)
      (T r) (hStop r)
    let Z : Omega → NNReal × NNReal := fun w =>
      ((T r w).untopD 0,(X ((T r w).untopD 0) w).toNNReal)
    have hz : @Measurable Omega (NNReal × NNReal)
        (InformationAtStop F (T r)) inferInstance Z :=
      ((WithTop.measurable_untopD 0).comp ht).prodMk (measurable_real_toNNReal.comp hx)
    let N : Set Omega := {w | Z w ≠ Y r w}
    have hn : P N = 0 := ae_iff.mp (show Z =ᵐ[P] Y r from by
      filter_upwards [hContact] with w hw
      simp [Z,Y,hw r])
    have hNull (A : Set Omega) (hA : P A = 0) :
        @MeasurableSet Omega (InformationAtStop F (T r)) A := by
      apply MeasurableSpace.measurableSet_generateFrom
      intro t
      exact hComplete t _ (measure_mono_null inter_subset_left hA)
    intro B hB
    let U := Y r ⁻¹' B
    let V := Z ⁻¹' B
    have he : U \ N = V \ N := by
      ext w
      by_cases hw : w ∈ N
      · simp [hw]
      · have hEq : Z w = Y r w := by simpa [N] using hw
        simp [U,V,hw,hEq]
    have hUN : P (U ∩ N) = 0 := measure_mono_null inter_subset_right hn
    have hu : U = (U \ N) ∪ (U ∩ N) := by ext w; simp
    change @MeasurableSet Omega (InformationAtStop F (T r)) U
    rw [hu,he]
    exact ((hz hB).diff (hNull N hn)).union (hNull _ hUN)
  have hReg (s t : NNReal) (D : Set Omega)
      (hD : @MeasurableSet Omega (InformationAtStop F (T s)) D)
      (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      P {w | w ∈ D ∧ Y (s+t) w-Y s w ∈ B} = P D * P {w | Y t w ∈ B} :=
    Kyprianou.Ch06.WorkerC.continuousLadderIncrementRegeneration P F X L hX hLocal
      hComplete hc hf s t D hD B hB
  have hLaw (s t : NNReal) (B : Set (NNReal × NNReal)) (hB : MeasurableSet B) :
      P {w | Y (s+t) w-Y s w ∈ B} = P {w | Y t w ∈ B} := by
    simpa using hReg s t univ (@MeasurableSet.univ Omega (InformationAtStop F (T s))) B hB
  have hMeas : ∀ r, Measurable (Y r) :=
    (Kyprianou.Ch06.WorkerC.finiteLadderMeasurableMonotone P F X L hX hLocal
      hComplete hAdapted hIndependentOfPast hf).1
  constructor
  · intro s t
    ext B hB
    have hDiff : Measurable (fun w => Y (s+t) w-Y s w) :=
      ((hMeas (s+t)).fst.sub (hMeas s).fst).prodMk
        ((hMeas (s+t)).snd.sub (hMeas s).snd)
    rw [Measure.map_apply hDiff hB,Measure.map_apply (hMeas t) hB]
    exact hLaw s t B hB
  · apply Kyprianou.Ch06.WorkerC.orderedLadderIncrementProduct P F Y T
      (fun a b hab => (hNest a b hab).1) hY
    intro s t hst D hD B hB
    have h := hReg s (t-s) D hD B hB
    have hl := hLaw s (t-s) B hB
    rw [add_tsub_cancel_of_le hst] at h hl
    rw [← hl] at h
    exact h
