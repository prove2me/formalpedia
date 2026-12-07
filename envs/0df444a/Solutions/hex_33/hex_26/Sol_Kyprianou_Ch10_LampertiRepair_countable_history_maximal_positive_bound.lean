-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.countable_history_maximal_positive_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:17:47.939056+00:00
-- url     : https://prove2.me/submissions/f5056f30-00b8-4390-a068-33f5e2c81f1d

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_8d.hex_d8.Thm_Kyprianou_Ch10_LampertiRepair_countable_adapted_threshold_witness_measure_bound

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (b : Time) (τ : ℕ → Time) (hτ : ∀ i, b ≤ τ i)
    (X : Time → Ω → ℝ) (Z : Ω → ℝ)
    (hX : ∀ t ≥ b, StronglyMeasurable[F t] (X t)) (hI : ∀ t, Integrable (X t) P) (hZ : Integrable Z P)
    (hRep : ∀ t ≥ b, ∀ A : Set Ω, MeasurableSet[F t] A →
      (∫ w in A, X t w ∂P) = ∫ w in A, Z w ∂P)
    (C : ℝ) (hCZ : ∀ᵐ w ∂P, |Z w| ≤ C) (ε : ℝ) (hε : 0 ≤ ε) :
    ENNReal.ofReal ε * P (⋃ n, {w | ε ≤ X (τ n) w}) ≤
      ENNReal.ofReal (∫ w, |Z w| ∂P) := by
  let Q := P.withDensity (fun w => ENNReal.ofReal |Z w|)
  let E (t : Time) := {w | ε ≤ X t w}
  have hE (t : Time) (ht : b ≤ t) : MeasurableSet[F t] (E t) :=
    measurableSet_le measurable_const (hX t ht).measurable
  have hU (A : Set Ω) (hA : MeasurableSet A) : Q A ≤ ENNReal.ofReal C * P A := by
    change (P.withDensity (fun w => ENNReal.ofReal |Z w|)) A ≤ _
    rw [withDensity_apply _ hA]
    calc
      _ ≤ ∫⁻ _ in A, ENNReal.ofReal C ∂P :=
        lintegral_mono_ae ((ae_restrict_of_ae hCZ).mono (fun _ hw => ENNReal.ofReal_le_ofReal hw))
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]
  have hL (t : Time) (ht : b ≤ t) (A : Set Ω) (hA : MeasurableSet[F t] A) (hs : A ⊆ E t) :
      ENNReal.ofReal ε * P A ≤ Q A := by
    have hAm : MeasurableSet A := F.le _ _ hA
    have he : (∫ _ in A, ε ∂P) = ε * (P A).toReal := by
      simp only [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
    have hB : ε * (P A).toReal ≤ ∫ w in A, |Z w| ∂P := by
      calc
        _ = ∫ _ in A, ε ∂P := he.symm
        _ ≤ ∫ w in A, X t w ∂P :=
          integral_mono_ae ((integrable_const ε).integrableOn) (hI t).integrableOn
            ((ae_restrict_mem hAm).mono (fun w hw => hs hw))
        _ = ∫ w in A, Z w ∂P := hRep t ht A hA
        _ ≤ ∫ w in A, |Z w| ∂P :=
          integral_mono_ae hZ.integrableOn hZ.abs.integrableOn (ae_of_all _ (fun _ => le_abs_self _))
    have hBound := ENNReal.ofReal_le_ofReal hB
    rw [ENNReal.ofReal_mul hε,ENNReal.ofReal_toReal (measure_ne_top P A)] at hBound
    rw [ofReal_integral_eq_lintegral_ofReal hZ.abs.integrableOn (ae_of_all _ (fun _ => abs_nonneg _))] at hBound
    change ENNReal.ofReal ε * P A ≤ (P.withDensity (fun w => ENNReal.ofReal |Z w|)) A
    rwa [withDensity_apply _ hAm]
  have H := Kyprianou.Ch10.LampertiRepair.countable_adapted_threshold_witness_measure_bound P Q F b τ hτ E hE
    (ENNReal.ofReal ε) (ENNReal.ofReal C) hU hL
  have hQ : Q univ = ENNReal.ofReal (∫ w, |Z w| ∂P) := by
    change (P.withDensity (fun w => ENNReal.ofReal |Z w|)) univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal hZ.abs (ae_of_all _ (fun _ => abs_nonneg _))]
  exact H.trans_eq hQ
