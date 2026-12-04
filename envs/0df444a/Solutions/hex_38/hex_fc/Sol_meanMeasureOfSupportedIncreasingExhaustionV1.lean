-- Prove2me | solution 1 for meanMeasureOfSupportedIncreasingExhaustionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:00:29.80329+00:00
-- url     : https://prove2.me/submissions/52f07e7c-18a7-457f-b067-a5ffd0b6c26d

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem solution
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (M : Ω → Measure A) (μ : Measure A)
    (S C : Set A) (B : ℕ → Set A) (hB : ∀ n, MeasurableSet (B n))
    (hC : MeasurableSet C) (hMono : Monotone B) (hCover : (⋃ n, B n) = S)
    (hM : ∀ᵐ w ∂P, M w (C ∩ S) = M w C) (hμ : μ (C ∩ S) = μ C)
    (hMeas : ∀ n, AEMeasurable (fun w => M w (C ∩ B n)) P)
    (hMean : ∀ n, (∫⁻ w, M w (C ∩ B n) ∂P) = μ (C ∩ B n)) :
    (∫⁻ w, M w C ∂P) = μ C := by
  have hCcover : (⋃ n, C ∩ B n) = C ∩ S := by
    rw [← hCover, Set.inter_iUnion]
  have hinc : Monotone (fun n => C ∩ B n) := fun i j hij => Set.inter_subset_inter_right C (hMono hij)
  have hCμ (m : Measure A) : m (C ∩ S) = ⨆ n, m (C ∩ B n) := by
    rw [← hCcover]
    have hdir : Directed (· ⊆ ·) (fun n => C ∩ B n) := hinc.directed_le
    simpa only [lintegral_one, Measure.restrict_apply_univ] using
      (setLIntegral_iUnion_of_directed (μ := m) (fun _ : A => (1 : ENNReal)) hdir)
  rw [← hμ, hCμ μ, ← lintegral_congr_ae hM]
  simp_rw [hCμ]
  rw [lintegral_iSup' hMeas (Filter.Eventually.of_forall (fun w i j hij => measure_mono (hinc hij)))]
  exact iSup_congr hMean

