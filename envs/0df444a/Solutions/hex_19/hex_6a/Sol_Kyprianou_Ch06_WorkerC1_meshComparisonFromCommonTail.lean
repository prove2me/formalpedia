-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshComparisonFromCommonTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:32:20.118092+00:00
-- url     : https://prove2.me/submissions/60783f55-aa50-4e81-9614-32d83f80d96b

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Vn Vm Zn Zm Bn Bm F : Omega → Real) (cn cm : Real)
    (E : Set Omega) (hE : MeasurableSet E)
    (hVn : Integrable Vn P) (hVm : Integrable Vm P)
    (hZn : Integrable Zn P) (hZm : Integrable Zm P)
    (hBn : Integrable Bn P) (hBm : Integrable Bm P) (hF : Integrable F P)
    (hdec_n : ∀ᵐ w ∂P, Vn w = Zn w + Bn w)
    (hdec_m : ∀ᵐ w ∂P, Vm w = Zm w + Bm w)
    (hBnF : |∫ w in E, Bn w ∂P - ∫ w in E, F w ∂P| ≤ cn * P.real E)
    (hBmF : |∫ w in E, Bm w ∂P - ∫ w in E, F w ∂P| ≤ cm * P.real E) :
    |∫ w in E, Zn w - Zm w ∂P| ≤ (∫ w in E, |Vn w - Vm w| ∂P) + (cn + cm) * P.real E := by
  have hVnOn : IntegrableOn Vn E P := hVn.integrableOn
  have hVmOn : IntegrableOn Vm E P := hVm.integrableOn
  have hZnOn : IntegrableOn Zn E P := hZn.integrableOn
  have hZmOn : IntegrableOn Zm E P := hZm.integrableOn
  have hBnOn : IntegrableOn Bn E P := hBn.integrableOn
  have hBmOn : IntegrableOn Bm E P := hBm.integrableOn
  have hE_n : ∀ᵐ w ∂P, w ∈ E → Vn w = (Zn w + Bn w) :=
    hdec_n.mono fun w hw _ => hw
  have hE_m : ∀ᵐ w ∂P, w ∈ E → Vm w = (Zm w + Bm w) :=
    hdec_m.mono fun w hw _ => hw
  have hcong_n : (∫ w in E, Vn w ∂P) = (∫ w in E, (Zn w + Bn w) ∂P) :=
    setIntegral_congr_ae hE hE_n
  have hcong_m : (∫ w in E, Vm w ∂P) = (∫ w in E, (Zm w + Bm w) ∂P) :=
    setIntegral_congr_ae hE hE_m
  have hEq_n : (∫ w in E, Vn w ∂P) = (∫ w in E, Zn w ∂P) + (∫ w in E, Bn w ∂P) := by
    rw [hcong_n, integral_add hZnOn hBnOn]
  have hEq_m : (∫ w in E, Vm w ∂P) = (∫ w in E, Zm w ∂P) + (∫ w in E, Bm w ∂P) := by
    rw [hcong_m, integral_add hZmOn hBmOn]
  have hVdiff : (∫ w in E, Vn w ∂P) - (∫ w in E, Vm w ∂P)
      = (∫ w in E, (Vn w - Vm w) ∂P) := by
    rw [integral_sub hVnOn hVmOn]
  have hZsub : (∫ w in E, Zn w - Zm w ∂P)
      = (∫ w in E, Zn w ∂P) - (∫ w in E, Zm w ∂P) :=
    integral_sub hZnOn hZmOn
  have htri : abs ((∫ w in E, Vn w ∂P) - (∫ w in E, Vm w ∂P))
      ≤ (∫ w in E, |Vn w - Vm w| ∂P) := by
    rw [hVdiff]
    exact abs_integral_le_integral_abs
  have hAlg : (∫ w in E, Zn w ∂P) - (∫ w in E, Zm w ∂P)
      = (((∫ w in E, Vn w ∂P) - (∫ w in E, Vm w ∂P))
        + ((∫ w in E, Bm w ∂P) - (∫ w in E, F w ∂P)))
        - ((∫ w in E, Bn w ∂P) - (∫ w in E, F w ∂P)) := by
    linarith [hEq_n, hEq_m]
  have hsub_le' : ∀ a b : Real, abs (a - b) ≤ abs a + abs b := by
    intro a b
    calc abs (a - b) = abs (a + -b) := by rw [sub_eq_add_neg]
      _ ≤ abs a + abs (-b) := abs_add_le _ _
      _ = abs a + abs b := by rw [abs_neg]
  have hAbs : abs ((∫ w in E, Zn w ∂P) - (∫ w in E, Zm w ∂P))
      ≤ abs ((∫ w in E, Vn w ∂P) - (∫ w in E, Vm w ∂P))
        + (abs ((∫ w in E, Bm w ∂P) - (∫ w in E, F w ∂P))
          + abs ((∫ w in E, Bn w ∂P) - (∫ w in E, F w ∂P))) := by
    rw [hAlg]
    set A := (∫ w in E, Vn w ∂P) - (∫ w in E, Vm w ∂P)
    set B := (∫ w in E, Bm w ∂P) - (∫ w in E, F w ∂P)
    set C := (∫ w in E, Bn w ∂P) - (∫ w in E, F w ∂P)
    calc abs ((A + B) - C) ≤ abs (A + B) + abs C := hsub_le' _ _
      _ ≤ (abs A + abs B) + abs C := by gcongr; exact abs_add_le _ _
      _ = abs A + (abs B + abs C) := by ring
  calc abs (∫ w in E, Zn w - Zm w ∂P)
      = abs ((∫ w in E, Zn w ∂P) - (∫ w in E, Zm w ∂P)) := by rw [hZsub]
    _ ≤ _ := hAbs
    _ ≤ (∫ w in E, |Vn w - Vm w| ∂P) + (cn + cm) * P.real E := by
        have hle := add_le_add htri (add_le_add hBmF hBnF)
        have hmul : (cn + cm) * P.real E = cn * P.real E + cm * P.real E := by ring
        linarith
