-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.bounded_history_martingale_admits_terminal_representation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:05:00.82631+00:00
-- url     : https://prove2.me/submissions/84b7c70e-1fc4-4b4d-ba99-7a6e47930966

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (W : Time → Ω → ℝ)
    (hW : StronglyAdapted F W) (hI : ∀ a, Integrable (W a) P)
    (hPast : ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[F a] A →
      (∫ w in A, W a w ∂P) = ∫ w in A, W b w ∂P)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ᵐ w ∂P, ∀ t : Time, ‖W t w‖ ≤ C) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧
      (∀ᵐ w ∂P, ‖Z w‖ ≤ C) ∧
      (∀ a : Time, ∀ A : Set Ω, MeasurableSet[F a] A →
        (∫ w in A, W a w ∂P) = ∫ w in A, Z w ∂P) ∧
      Tendsto (fun n : ℕ => ∫ w, |Z w - W n w| ∂P) atTop (𝓝 0) := by
  let G : Filtration ℕ m := ⟨fun n => F n, fun _ _ h => F.mono (Nat.cast_le.mpr h), fun n => F.le _⟩
  let M (n : ℕ) := W (n : Time)
  have hM : Martingale M G P := by
    refine martingale_of_setIntegral_eq_succ (fun i => hW _) (fun i => hI _) ?_
    intro i A hA
    exact hPast _ _ (Nat.cast_le.mpr (Nat.le_succ i)) A hA
  have hb (n : ℕ) : eLpNorm (M n) 1 P ≤ ENNReal.ofReal C := by
    have H := eLpNorm_le_of_ae_bound (p := 1) (hBound.mono (fun _ hw => hw (n : Time)))
    simpa [M] using H
  let Z := G.limitProcess M P
  have hZ := hM.submartingale.ae_tendsto_limitProcess hb
  have hZMeas : StronglyMeasurable Z :=
    Filtration.stronglyMeasurable_limit_process'
  have hZB : ∀ᵐ w ∂P, ‖Z w‖ ≤ C := by
    filter_upwards [hZ,hBound] with w hw hw'
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hw)
      (Eventually.of_forall fun n => hw' (n : Time))
  have hZI : Integrable Z P := Integrable.of_bound hZMeas.aestronglyMeasurable C hZB
  refine ⟨Z,hZI,hZB,?_,?_⟩
  · intro a A hA
    let aM := F.le a _ hA
    have H : Tendsto (fun n : ℕ => ∫ w in A, M n w ∂P) atTop (𝓝 (∫ w in A, Z w ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => C)
        (fun n => (hI (n : Time)).integrableOn.aestronglyMeasurable) (integrable_const _) ?_ ?_
      · exact fun n => ae_restrict_of_ae (hBound.mono (fun _ hw => hw (n : Time)))
      · exact ae_restrict_of_ae hZ
    have H' : (fun n : ℕ => ∫ w in A, M n w ∂P) =ᶠ[atTop]
        fun _ => ∫ w in A, W a w ∂P := by
      filter_upwards [eventually_ge_atTop ⌈a⌉₊] with n hn
      have ha : a ≤ (n : Time) := (Nat.le_ceil a).trans (Nat.cast_le.mpr hn)
      exact (hPast a (n : Time) ha A hA).symm
    exact tendsto_nhds_unique (H.congr' H') tendsto_const_nhds |>.symm
  · have H : Tendsto (fun n : ℕ => ∫ w, |Z w - M n w| ∂P) atTop
        (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 2*C)
        (fun n => (hZI.sub (hI (n : Time))).abs.aestronglyMeasurable) (integrable_const _) ?_ ?_
      · intro n
        filter_upwards [hZB,hBound] with w hz hw
        rw [Real.norm_eq_abs,abs_abs]
        exact (abs_sub _ _).trans (by rw [← Real.norm_eq_abs,← Real.norm_eq_abs]; linarith [hw (n : Time)])
      · filter_upwards [hZ] with w hw
        have HZ : Tendsto (fun n : ℕ => M n w) atTop (𝓝 (Z w)) := hw
        simpa only [sub_self,abs_zero] using ((tendsto_const_nhds (x := Z w)).sub HZ).abs
    simpa [M] using H
