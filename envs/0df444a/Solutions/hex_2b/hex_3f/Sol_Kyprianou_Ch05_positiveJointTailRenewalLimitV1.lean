-- Prove2me | solution 1 for Kyprianou.Ch05.positiveJointTailRenewalLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:56:52.431928+00:00
-- url     : https://prove2.me/submissions/b71af99d-beab-424f-95d7-ab502c04f085

import Theorems.hex_a6.hex_c5.Thm_Kyprianou_Ch05_positiveTailBoundedAntitoneExtensionV1
import Theorems.hex_7f.hex_a0.Thm_Kyprianou_Ch05_normalisedCutoffLevyTailIntegrableV1
import Theorems.hex_3d.hex_2e.Thm_Kyprianou_Ch05_blackwellCutoffAntitoneRenewalLimitV1
import Theorems.hex_07.hex_ba.Thm_Kyprianou_Ch05_positiveJointTailKernelRealV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- Convergence of the positive joint-tail jump potential. -/
theorem solution
    (V Pi : Measure Real) (mu a b : Real) (hmu : 0 < mu) (ha : 0 < a) (hb : 0 ≤ b)
    (hfinite : ∀ x : Real, V (Icc 0 x) ≠ ⊤)
    (hBlackwell : ∀ r : Real, 0 < r →
      Tendsto (fun x : Real => (V (Ioc x (x+r))).toReal) atTop (nhds (r/mu)))
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) ≠ ⊤)
    (hi : IntegrableOn (fun t : Real => (Pi (Ioi t)).toReal) (Ici 0)) :
    Tendsto (fun x : Real =>
      (jumpPotentialKernel V Pi x (Ioi a) (Ioi b ∩ Icc 0 x)).toReal) atTop
      (nhds ((∫ t in Ici 0, (if b < t then (Pi (Ioi (a+t))).toReal else 0) ∂volume) / mu)) := by
  let C : Real := max 1 (Pi (Ioi a)).toReal
  let g : Real → Real := fun t => (Pi (Ioi (max a (t+a)))).toReal / C
  obtain ⟨hC,hg,hn,hbound,heq⟩ :
      0 < C ∧ Antitone g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, g t ≤ 1) ∧
        (∀ t : Real, 0 ≤ t → g t = (Pi (Ioi (t+a))).toReal / C) :=
    positiveTailBoundedAntitoneExtensionV1 Pi a ha hfin
  have hgint := normalisedCutoffLevyTailIntegrableV1 Pi a b C ha hb hC hfin hi g hg heq
  have hscale (t : Real) (ht : 0 ≤ t) : C * g t = (Pi (Ioi (a+t))).toReal := by
    rw [heq t ht, add_comm t a, mul_comm C, div_mul_cancel₀ _ hC.ne']
  have h := blackwellCutoffAntitoneRenewalLimitV1 V mu hmu hfinite hBlackwell
    g hg hn hbound b hgint
  have hleft (x : Real) :
      (jumpPotentialKernel V Pi x (Ioi a) (Ioi b ∩ Icc 0 x)).toReal =
        C * ∫ v in Icc 0 x, (if b < x-v then g (x-v) else 0) ∂V := by
    rw [positiveJointTailKernelRealV1 V Pi x a b ha hb hfin, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := V) measurableSet_Icc] with v hv
    have ht : 0 ≤ x-v := sub_nonneg.mpr hv.2
    by_cases hcut : b < x-v
    · simp only [if_pos hcut, hscale (x-v) ht]
      congr 2
      ring
    · simp [hcut]
  have hright :
      (∫ t in Ici 0, (if b < t then (Pi (Ioi (a+t))).toReal else 0) ∂volume) =
        C * ∫ t in Ici 0, (if b < t then g t else 0) ∂volume := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ici] with t ht
    by_cases hcut : b < t
    · simp only [if_pos hcut, hscale t ht]
    · simp [hcut]
  simp only [hleft, hright, mul_div_assoc]
  exact tendsto_const_nhds.mul h
