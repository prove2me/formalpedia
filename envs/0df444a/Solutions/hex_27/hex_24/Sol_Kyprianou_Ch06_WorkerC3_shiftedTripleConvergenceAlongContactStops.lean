-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC3.shiftedTripleConvergenceAlongContactStops
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T22:29:11.847251+00:00
-- url     : https://prove2.me/submissions/39e9afbc-e270-4301-96fd-e8acce5d9541

import Theorems.hex_b3.hex_6a.Thm_Kyprianou_Ch06_WorkerC3_shiftedTripleMeasurableVersions
import Theorems.hex_7a.hex_6b.Thm_Kyprianou_Ch06_WorkerC3_eventualFiniteStoppingTimes
import Theorems.hex_38.hex_a6.Thm_Kyprianou_Ch06_WorkerC3_stopTimeMeasurableInFiltration
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- Measurable shifted path observables along decreasing stopping times
converge to the shifted observable at their limiting stopping time. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsContinuousLocalTimeAtMaximum P F X L)
    (T : Omega → WithTop NNReal) (R : Nat → Omega → WithTop NNReal)
    (hT : IsStopTime F T) (hR : ∀ n, IsStopTime F (R n))
    (hTmeas : Measurable T) (hRmeas : ∀ n, Measurable (R n))
    (hLe : ∀ᵐ w ∂P, ∀ n, T w ≤ R n w)
    (hLim : ∀ᵐ w ∂P, Tendsto (fun n => R n w) atTop (nhds (T w))) :
    let D (n : Nat) := {w | R n w ≠ ⊤}
    let A := {w | T w ≠ ⊤}
    ∃ Y : Nat → Omega → NNReal → Real × Real × NNReal,
      ∃ V : Omega → NNReal → Real × Real × NNReal,
      ∃ Z : Omega → NNReal → Real × Real × NNReal,
      (∀ n u, Measurable (fun w => Y n w u)) ∧
      (∀ u, Measurable (fun w => V w u)) ∧
      (∀ u, Measurable (fun w => Z w u)) ∧
      (∀ n, ∀ᵐ w ∂P, w ∈ D n →
        Y n w = ShiftedLocalTimeTriple X L (R n) w) ∧
      (∀ᵐ w ∂P, w ∈ A →
        V w = ShiftedLocalTimeTriple X L T w) ∧
      (∀ᵐ w ∂P, Z w = OriginalLocalTimeTriple X L w) ∧
      (∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ A) ∧
      (∀ᵐ w ∂P, w ∈ A → ∀ u,
        Tendsto (fun n => Y n w u) atTop (nhds (V w u))) := by
  classical
  dsimp only
  let D (n : Nat) := {w | R n w ≠ ⊤}
  let A := {w | T w ≠ ⊤}
  have hLm (t : NNReal) : Measurable (L t) :=
    (hL.2.1 t).mono (hL.1.2 t) le_rfl
  have hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) :=
    (hL.2.2.1.mono fun _ hw => hw.1)
  obtain ⟨E,hE,hExact,hOrig,hShift⟩ :=
    WorkerC3.shiftedTripleMeasurableVersions P X L hX hLm hCont
  let Y (n : Nat) (w : Omega) (u : NNReal) := E (w,R n w) u
  let V (w : Omega) (u : NNReal) := E (w,T w) u
  let Z (w : Omega) (u : NNReal) := E (w,0) u
  have hY (n : Nat) (u : NNReal) : Measurable (fun w => Y n w u) :=
    (hE u).comp (measurable_id.prodMk (hRmeas n))
  have hV (u : NNReal) : Measurable (fun w => V w u) :=
    (hE u).comp (measurable_id.prodMk hTmeas)
  have hZ (u : NNReal) : Measurable (fun w => Z w u) :=
    (hE u).comp (measurable_id.prodMk measurable_const)
  have hYE (n : Nat) : ∀ᵐ w ∂P, w ∈ D n →
      Y n w = ShiftedLocalTimeTriple X L (R n) w := by
    filter_upwards [hExact] with w hw
    intro _
    funext u
    simpa [ShiftedLocalTimeTriple] using congrFun (hw (R n w)) u
  have hVE : ∀ᵐ w ∂P, w ∈ A →
      V w = ShiftedLocalTimeTriple X L T w := by
    filter_upwards [hExact] with w hw
    intro _
    funext u
    simpa [ShiftedLocalTimeTriple] using congrFun (hw (T w)) u
  have hZE : ∀ᵐ w ∂P, Z w = OriginalLocalTimeTriple X L w := by
    filter_upwards [hOrig] with w hw
    simpa [Z] using hw
  have hEvents := WorkerC3.eventualFiniteStoppingTimes P T R hLe hLim
  have hLimit : ∀ᵐ w ∂P, w ∈ A → ∀ u,
      Tendsto (fun n => Y n w u) atTop (nhds (V w u)) := by
    filter_upwards [hExact,hShift,hLim,hLe,hEvents] with w hw hc hl hle hevent
    intro hA u
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hA
    have hUn : Tendsto (fun n => WithTop.untopD (0 : NNReal) (R n w)) atTop
        (nhds t) := by
      have hh := (WithTop.tendsto_untopD (0 : NNReal)
        (a := T w) hA).comp hl
      change Tendsto (fun n => WithTop.untopD (0 : NNReal) (R n w)) atTop
        (nhds (WithTop.untopD (0 : NNReal) (T w))) at hh
      have hval : WithTop.untopD (0 : NNReal) (T w) = t := by
        calc
          WithTop.untopD (0 : NNReal) (T w) = (↑t : WithTop NNReal).untopD 0 :=
            congrArg (WithTop.untopD (0 : NNReal)) ht.symm
          _ = t := rfl
      rw [hval] at hh
      exact hh
    have hFin : ∀ᶠ n in atTop, R n w ≠ ⊤ := by
      have hEv := hevent
      filter_upwards [hEv] with n hn
      exact hn.mpr hA
    have hLower : ∀ᶠ n in atTop, t ≤ WithTop.untopD (0 : NNReal) (R n w) := by
      filter_upwards [hFin] with n hn
      obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hn
      have hle' : (t : WithTop NNReal) ≤ R n w := by
        simpa [ht] using hle n
      have hle'' := hle'
      rw [← hv] at hle''
      have htv : t ≤ v := WithTop.coe_le_coe.mp hle''
      have hval : WithTop.untopD (0 : NNReal) (R n w) = v := by
        calc
          WithTop.untopD (0 : NNReal) (R n w) = (↑v : WithTop NNReal).untopD 0 :=
            congrArg (WithTop.untopD (0 : NNReal)) hv.symm
          _ = v := rfl
      rw [hval]
      exact htv
    have hWithin : Tendsto (fun n => WithTop.untopD (0 : NNReal) (R n w)) atTop
        (nhdsWithin t (Ici t)) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨hUn,hLower⟩
    have hShiftCont := hc t u
    have hEval : Tendsto
        (fun n => E (w,(↑(WithTop.untopD (0 : NNReal) (R n w)) : WithTop NNReal)) u) atTop
        (nhds (E (w,(t : WithTop NNReal)) u)) := by
      have hh := hShiftCont.tendsto.comp hWithin
      change Tendsto (fun n => E (w,(↑(WithTop.untopD (0 : NNReal) (R n w)) : WithTop NNReal)) u)
        atTop (nhds (E (w,(t : WithTop NNReal)) u)) at hh
      exact hh
    have hFin : ∀ᶠ n in atTop, R n w ≠ ⊤ := by
      have hh := hevent
      filter_upwards [hh] with n hn
      exact hn.mpr hA
    have hEqY : ∀ᶠ n in atTop,
        Y n w u = E (w,(↑(WithTop.untopD (0 : NNReal) (R n w)) : WithTop NNReal)) u := by
      filter_upwards [hFin] with n hn
      have hco : (R n w) = (↑(WithTop.untopD (0 : NNReal) (R n w)) : WithTop NNReal) := by
        obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp hn
        have hval : WithTop.untopD (0 : NNReal) (R n w) = v := by
          calc
            WithTop.untopD (0 : NNReal) (R n w) = (↑v : WithTop NNReal).untopD 0 :=
              congrArg (WithTop.untopD (0 : NNReal)) hv.symm
            _ = v := rfl
        calc
          R n w = (↑v : WithTop NNReal) := hv.symm
          _ = (↑(WithTop.untopD (0 : NNReal) (R n w)) : WithTop NNReal) :=
            congrArg (fun q : NNReal => (q : WithTop NNReal)) hval.symm
      change E (w,R n w) u =
        E (w,(↑(WithTop.untopD (0 : NNReal) (R n w)) : WithTop NNReal)) u
      exact congrArg (fun q : WithTop NNReal => E (w,q) u) hco
    have hEqV : V w u = E (w,(t : WithTop NNReal)) u := by
      change E (w,T w) u = E (w,(t : WithTop NNReal)) u
      rw [← ht]
    have hConv := hEval.congr' (hEqY.mono fun n hn => hn.symm)
    rw [hEqV]
    exact hConv
  exact ⟨Y,V,Z,hY,hV,hZ,hYE,hVE,hZE,hEvents,hLimit⟩
