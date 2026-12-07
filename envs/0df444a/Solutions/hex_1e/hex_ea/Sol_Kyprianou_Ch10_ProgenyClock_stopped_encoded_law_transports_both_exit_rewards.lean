-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.stopped_encoded_law_transports_both_exit_rewards
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:52:23.809828+00:00
-- url     : https://prove2.me/submissions/0ea075ea-1330-413f-8b93-0010fd0abc9c

import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    (P : Measure Ω) (R : Measure D) (F : Ω → E) (G : D → E)
    (hF : AEMeasurable F P) (hG : AEMeasurable G R) (hLaw : P.map F = R.map G)
    (low upper : E → ℝ≥0∞) (hl : Measurable low) (hu : Measurable upper)
    (discount : ℝ≥0∞ → ℝ≥0∞) (hd : Measurable discount)
    (Yup Ylo : Set Ω) (Xup Xlo : Set D)
    (Ydu Ydl : Ω → ℝ≥0∞) (Xdu Xdl : D → ℝ≥0∞)
    (hY : ∀ᵐ w ∂P,
      (w ∈ Yup ↔ upper (F w) < low (F w)) ∧
      (w ∈ Ylo ↔ low (F w) < upper (F w)) ∧
      (w ∈ Yup → Ydu w = discount (upper (F w))) ∧
      (w ∈ Ylo → Ydl w = discount (low (F w))))
    (hX : ∀ᵐ w ∂R,
      (w ∈ Xup ↔ upper (G w) < low (G w)) ∧
      (w ∈ Xlo ↔ low (G w) < upper (G w)) ∧
      (w ∈ Xup → Xdu w = discount (upper (G w))) ∧
      (w ∈ Xlo → Xdl w = discount (low (G w)))) :
    (∫⁻ w, Yup.indicator Ydu w ∂P) = (∫⁻ w, Xup.indicator Xdu w ∂R) ∧
    (∫⁻ w, Ylo.indicator Ydl w ∂P) = (∫⁻ w, Xlo.indicator Xdl w ∂R) := by
  classical
  let U := {e | upper e < low e}
  let L := {e | low e < upper e}
  let Ureward := U.indicator (discount ∘ upper)
  let Lreward := L.indicator (discount ∘ low)
  have hUr : Measurable Ureward := (hd.comp hu).indicator (measurableSet_lt hu hl)
  have hLr : Measurable Lreward := (hd.comp hl).indicator (measurableSet_lt hl hu)
  have transfer (J : E → ℝ≥0∞) (hJ : Measurable J)
      (A : Ω → ℝ≥0∞) (B : D → ℝ≥0∞)
      (hA : A =ᵐ[P] fun w => J (F w)) (hB : B =ᵐ[R] fun w => J (G w)) :
      (∫⁻ w, A w ∂P) = (∫⁻ w, B w ∂R) := by
    calc
      _ = ∫⁻ w, J (F w) ∂P := lintegral_congr_ae hA
      _ = ∫⁻ e, J e ∂P.map F := (lintegral_map' hJ.aemeasurable hF).symm
      _ = ∫⁻ e, J e ∂R.map G := by rw [hLaw]
      _ = ∫⁻ w, J (G w) ∂R := lintegral_map' hJ.aemeasurable hG
      _ = _ := (lintegral_congr_ae hB).symm
  constructor
  · apply transfer Ureward hUr
    · filter_upwards [hY] with w h
      by_cases hw : w ∈ Yup
      · simp [Ureward, U, hw, h.1.mp hw, h.2.2.1 hw]
      · have hh : ¬ upper (F w) < low (F w) := fun h' => hw (h.1.mpr h')
        simp [Ureward, U, hw, hh]
    · filter_upwards [hX] with w h
      by_cases hw : w ∈ Xup
      · simp [Ureward, U, hw, h.1.mp hw, h.2.2.1 hw]
      · have hh : ¬ upper (G w) < low (G w) := fun h' => hw (h.1.mpr h')
        simp [Ureward, U, hw, hh]
  · apply transfer Lreward hLr
    · filter_upwards [hY] with w h
      by_cases hw : w ∈ Ylo
      · simp [Lreward, L, hw, h.2.1.mp hw, h.2.2.2 hw]
      · have hh : ¬ low (F w) < upper (F w) := fun h' => hw (h.2.1.mpr h')
        simp [Lreward, L, hw, hh]
    · filter_upwards [hX] with w h
      by_cases hw : w ∈ Xlo
      · simp [Lreward, L, hw, h.2.1.mp hw, h.2.2.2 hw]
      · have hh : ¬ low (G w) < upper (G w) := fun h' => hw (h.2.1.mpr h')
        simp [Lreward, L, hw, hh]

