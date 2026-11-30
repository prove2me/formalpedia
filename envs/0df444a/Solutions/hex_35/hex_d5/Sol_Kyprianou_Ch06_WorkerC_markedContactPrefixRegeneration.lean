-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedContactPrefixRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:49:31.421438+00:00
-- url     : https://prove2.me/submissions/c8bf9b38-1399-43ff-907c-a09b95441084

import Theorems.hex_d8.hex_ed.Thm_Kyprianou_Ch06_WorkerC_markedContactIndexRegeneration
import Theorems.hex_f7.hex_7f.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationNestedTimes
import Theorems.hex_d5.hex_67.Thm_Kyprianou_Ch06_WorkerC_stoppedRealEvaluationComplete
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Killed chronological contact increments regenerate independently of the
entire finite contact prefix, including the zero-length increment. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega Real (F t) inferInstance (X t))
    (hMarked : IsIndependentlyMarkedMaximumClock P X L) :
    let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
    let T : Nat → Omega → WithTop NNReal := fun n w =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
    let Y : Nat → Omega → NNReal × NNReal := fun n w =>
      ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
    ∀ (n k : Nat) (D : Set (Fin (n+1) → WithTop NNReal × (NNReal × NNReal))),
      MeasurableSet D → ∀ B : Set (NNReal × NNReal), MeasurableSet B →
      P {w | T (n+k) w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D ∧
        Y (n+k) w - Y n w ∈ B} =
      P {w | T n w ≠ ⊤ ∧ (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D} *
        P {w | T k w ≠ ⊤ ∧ Y k w ∈ B} := by
  classical
  dsimp only
  let C : Omega → Set NNReal := fun w => {r | X r w = runningMaximum X r w}
  let T : Nat → Omega → WithTop NNReal := fun n w =>
    sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | n ≤ (C w ∩ Ioc 0 t).ncard})
  let Y : Nat → Omega → NNReal × NNReal := fun n w =>
    ((T n w).untopD 0,(X ((T n w).untopD 0) w).toNNReal)
  obtain ⟨hStop,hReg⟩ := Kyprianou.Ch06.WorkerC.markedContactIndexRegeneration
    P F X L hX hL hComplete hMarked
  have hMono (w : Omega) : Monotone (fun n => T n w) := by
    intro a b hab
    apply le_sInf
    rintro _ ⟨t,ht,rfl⟩
    exact sInf_le ⟨t,hab.trans ht,rfl⟩
  have hT0 (w : Omega) : T 0 w = 0 := by
    apply le_antisymm _ bot_le
    exact sInf_le ⟨0,Nat.zero_le _,rfl⟩
  have hY0 : ∀ᵐ w ∂P, Y 0 w = 0 := by
    filter_upwards [hX.2.1] with w hw
    simp [Y,hT0,hw]
  have hMeas (i n : Nat) (hi : i ≤ n) :
      @Measurable Omega (WithTop NNReal × (NNReal × NNReal))
        (InformationAtStop F (T n)) inferInstance (fun w => (T i w,Y i w)) := by
    have hNest := Kyprianou.Ch06.WorkerC.stoppedInformationNestedTimes F (T i) (T n)
      hL.1.1 (hStop i) (hStop n) (fun w => hMono w hi)
    have hx := Kyprianou.Ch06.WorkerC.stoppedRealEvaluationComplete P F hL.1 hComplete
      X hAdapted (by filter_upwards [hX.2.2.2.2] with w hw; exact fun t => (hw t).1)
      (T i) (hStop i)
    have hZ : @Measurable Omega (NNReal × NNReal)
        (InformationAtStop F (T n)) inferInstance (Y i) :=
      ((WithTop.measurable_untopD 0).comp hNest.2).prodMk
        (measurable_real_toNNReal.comp (hx.mono hNest.1 le_rfl))
    exact hNest.2.prodMk hZ
  intro n k D hD B hB
  have hDm : @MeasurableSet Omega (InformationAtStop F (T n))
      {w | (fun i : Fin (n+1) => (T i.val w,Y i.val w)) ∈ D} := by
    letI : MeasurableSpace Omega := InformationAtStop F (T n)
    exact (measurable_pi_lambda _ (fun i : Fin (n+1) => hMeas i.val n (Nat.le_of_lt_succ i.isLt))) hD
  by_cases hk : k = 0
  · subst k
    have hmass : P {w | T 0 w ≠ ⊤ ∧ Y 0 w ∈ B} =
        if (0 : NNReal × NNReal) ∈ B then 1 else 0 := by
      rw [show P {w | T 0 w ≠ ⊤ ∧ Y 0 w ∈ B} =
          P {w : Omega | (0 : NNReal × NNReal) ∈ B} from by
            apply measure_congr
            filter_upwards [hY0] with w hw
            apply propext
            change (T 0 w ≠ ⊤ ∧ Y 0 w ∈ B) ↔ (0 : NNReal × NNReal) ∈ B
            simp [hT0,hw]]
      split_ifs with hb <;> simp [hb]
    rw [hmass]
    by_cases hb : (0 : NNReal × NNReal) ∈ B <;> simp [hb]
  · exact hReg n k (Nat.pos_of_ne_zero hk) _ hDm B hB
