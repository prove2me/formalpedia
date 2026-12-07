-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_unbounded_stopped_history_optional_sampling_from_limits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:12:27.589028+00:00
-- url     : https://prove2.me/submissions/778923dc-1892-482c-a83a-fa306d71f89e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_9f.hex_15.Thm_Kyprianou_Ch10_LampertiRepair_right_continuous_adapted_clamped_evaluation_version
import Theorems.hex_db.hex_b8.Thm_Kyprianou_Ch10_LampertiRepair_actual_stopped_history_event_remains_admissible_on_finite_cutoff
import Theorems.hex_c8.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_bounded_martingale_optional_sampling_on_actual_stopped_history
import Theorems.hex_df.hex_8f.Thm_Kyprianou_Ch10_LampertiRepair_bounded_stopped_finite_slice_integrals_converge

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration Time m) (M : Time → Ω → ℝ) (hM : Martingale M F P)
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => M s w) (Ici t) t)
    (B : Time → ℝ) (hDom : ∀ a : Time, ∀ᵐ w ∂P, ∀ t ≤ a, ‖M t w‖ ≤ B a)
    (α β : Ω → Mass) (hα : IsStoppingTime F α) (hβ : IsStoppingTime F β)
    (hOrd : ∀ w, α w ≤ β w)
    (X Y : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hUniform : ∀ᵐ w ∂P, ∀ n : ℕ, ‖M (min (n : Mass) (α w)).toNNReal w‖ ≤ C ∧
      ‖M (min (n : Mass) (β w)).toNNReal w‖ ≤ C)
    (hX : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => M (min (n : Mass) (α w)).toNNReal w) atTop (𝓝 (X w)))
    (hY : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => M (min (n : Mass) (β w)).toNNReal w) atTop (𝓝 (Y w)))
    (hInf : ∀ᵐ w ∂P, α w = ⊤ → X w = Y w)
    (A : Set Ω) (hA : MeasurableSet[hα.measurableSpace] A) :
    (∫ w in A, X w ∂P) = ∫ w in A, Y w ∂P := by
  let S (n : ℕ) (w : Ω) : Time := (min (n : Mass) (α w)).toNNReal
  let U (n : ℕ) (w : Ω) : Time := (min (n : Mass) (β w)).toNNReal
  let Xn (n : ℕ) (w : Ω) := M (S n w) w
  let Yn (n : ℕ) (w : Ω) := M (U n w) w
  have hFin (n : ℕ) (ρ : Ω → Mass) (w : Ω) : min (n : Mass) (ρ w) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_left _ _)
  have hc (n : ℕ) (ρ : Ω → Mass) (w : Ω) :
      ((min (n : Mass) (ρ w)).toNNReal : Mass) = min (n : Mass) (ρ w) :=
    ENNReal.coe_toNNReal (hFin n ρ w)
  have hOrd' (n : ℕ) (w : Ω) : S n w ≤ U n w := ENNReal.coe_le_coe.mp (by
    change ((min (n : Mass) (α w)).toNNReal : Mass) ≤ ((min (n : Mass) (β w)).toNNReal : Mass)
    rw [hc,hc]; exact min_le_min_left _ (hOrd w))
  have hCap (n : ℕ) (w : Ω) : U n w ≤ (n : Time) := ENNReal.coe_le_coe.mp (by
    change ((min (n : Mass) (β w)).toNNReal : Mass) ≤ _
    rw [hc]; exact min_le_left _ _)
  have hAm : MeasurableSet A := hα.measurableSpace_le A hA
  have hγ (n : ℕ) : MeasurableSet {w | α w ≤ (n : Mass)} := F.le n _ (hα (n : Time))
  have hXi (n : ℕ) : Integrable (Xn n) P := by
    obtain ⟨V,hV,hVEq⟩ := Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_clamped_evaluation_version P F M hM.stronglyAdapted hR α hα
    have H : V (n : Time) =ᵐ[P] Xn n := hVEq.mono (fun _ hw => hw (n : Time))
    have HB : ∀ᵐ w ∂P, ‖V n w‖ ≤ C := by
      filter_upwards [H,hUniform] with w hw hz
      rw [hw]
      exact (hz n).1
    exact (Integrable.of_bound ((hV n).mono (F.le _) |>.aestronglyMeasurable) C HB).congr H
  have hYi (n : ℕ) : Integrable (Yn n) P := by
    obtain ⟨V,hV,hVEq⟩ := Kyprianou.Ch10.LampertiRepair.right_continuous_adapted_clamped_evaluation_version P F M hM.stronglyAdapted hR β hβ
    have H : V (n : Time) =ᵐ[P] Yn n := hVEq.mono (fun _ hw => hw (n : Time))
    have HB : ∀ᵐ w ∂P, ‖V n w‖ ≤ C := by
      filter_upwards [H,hUniform] with w hw hz
      rw [hw]
      exact (hz n).2
    exact (Integrable.of_bound ((hV n).mono (F.le _) |>.aestronglyMeasurable) C HB).congr H
  have hXI : Integrable X P := by
    apply Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae _ (fun n => (hXi n).aestronglyMeasurable) hX) C
    filter_upwards [hX,hUniform] with w hw hz
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hw) (Eventually.of_forall fun n => (hz n).1)
  have hYI : Integrable Y P := by
    apply Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae _ (fun n => (hYi n).aestronglyMeasurable) hY) C
    filter_upwards [hY,hUniform] with w hw hz
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hw) (Eventually.of_forall fun n => (hz n).2)
  have hEqual (n : ℕ) :
      (∫ w in A ∩ {w | α w ≤ (n : Mass)}, Xn n w ∂P) =
        ∫ w in A ∩ {w | α w ≤ (n : Mass)}, Yn n w ∂P := by
    obtain ⟨hS,hS'⟩ := Kyprianou.Ch10.LampertiRepair.actual_stopped_history_event_remains_admissible_on_finite_cutoff F α hα (n : Time)
    obtain ⟨hU,_⟩ := Kyprianou.Ch10.LampertiRepair.actual_stopped_history_event_remains_admissible_on_finite_cutoff F β hβ (n : Time)
    exact Kyprianou.Ch10.LampertiRepair.bounded_martingale_optional_sampling_on_actual_stopped_history
      P F M hM hR (S n) (U n) hS hU (hOrd' n) n (hCap n) (fun _ => B (n+1))
      (integrable_const _) (hDom _) _ (hS' A hA)
  let A₀ := A ∩ {w | α w ≠ ⊤}
  let Ainf := A ∩ {w | α w = ⊤}
  have hZ0 : (∫ w in A₀, X w ∂P) = ∫ w in A₀, Y w ∂P := by
    have hx := Kyprianou.Ch10.LampertiRepair.bounded_stopped_finite_slice_integrals_converge P α hγ A hAm Xn X hXi C hC
      (hUniform.mono (fun _ hw n => (hw n).1)) hX
    have hy := Kyprianou.Ch10.LampertiRepair.bounded_stopped_finite_slice_integrals_converge P α hγ A hAm Yn Y hYi C hC
      (hUniform.mono (fun _ hw n => (hw n).2)) hY
    exact tendsto_nhds_unique hx (hy.congr (fun n => (hEqual n).symm))
  have hAinf : MeasurableSet Ainf := by
    have he : {w | α w = ⊤} = (⋃ n : ℕ, {w | α w ≤ (n : Mass)})ᶜ := by
      ext w
      constructor
      · intro hw hmem
        obtain ⟨n,hn⟩ := mem_iUnion.mp hmem
        exact ENNReal.natCast_ne_top n (top_unique (hw ▸ hn))
      · intro hw
        by_contra H
        obtain ⟨n,hn⟩ := exists_nat_ge (α w).toNNReal
        refine hw (mem_iUnion.mpr ⟨n,?_⟩)
        have HH := ENNReal.coe_le_coe.mpr (show (α w).toNNReal ≤ (n : Time) from hn)
        rwa [ENNReal.coe_toNNReal H] at HH
    exact hAm.inter (by rw [he]; exact (MeasurableSet.iUnion hγ).compl)
  have hDisj : Disjoint A₀ Ainf :=
    Set.disjoint_left.mpr fun w h1 h2 => (show α w ≠ ⊤ from h1.2) h2.2
  have hCover : A₀ ∪ Ainf = A := by
    ext w
    change (w ∈ A ∧ α w ≠ ⊤ ∨ w ∈ A ∧ α w = ⊤) ↔ w ∈ A
    by_cases h : α w = ⊤ <;> simp [h]
  have hInfinity : (∫ w in Ainf, X w ∂P) = ∫ w in Ainf, Y w ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hInf,ae_restrict_mem hAinf] with w hw h
    exact hw h.2
  rw [← hCover,
    setIntegral_union hDisj hAinf hXI.integrableOn hXI.integrableOn,
    setIntegral_union hDisj hAinf hYI.integrableOn hYI.integrableOn,hZ0,hInfinity]
