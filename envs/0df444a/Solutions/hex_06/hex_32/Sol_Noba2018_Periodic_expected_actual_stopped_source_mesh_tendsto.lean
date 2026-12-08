-- Prove2me | solution 1 for Noba2018.Periodic.expected_actual_stopped_source_mesh_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:47:46.43436+00:00
-- url     : https://prove2.me/submissions/85c34fd2-9a26-4694-90b5-dec3db332d4e

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_af.hex_4c.Thm_Noba2018_Periodic_expected_uniform_left_source_mesh_tendsto_v2
import Theorems.hex_b6.hex_2e.Thm_Noba2018_Periodic_expected_discounted_source_cell

open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (H : ℝ≥0) (θ : Ω → ℝ≥0) (hθ : Measurable θ)
    (U V : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U)
    (q R : ℝ) (hq : 0 ≤ q) (G w : ℝ → ℝ)
    (hG : ContinuousOn G (Icc 0 R)) (hGm : Measurable G)
    (hw : Measurable w) (M : ℝ) (hM : ∀ z, ‖w z‖ ≤ M)
    (hBand : ∀ ω s, s < θ ω → U s ω ∈ Icc 0 R)
    (hV : ∀ ω t, 0 < t → Tendsto (U · ω) (𝓝[<] t) (𝓝 (V t ω)))
    (u : ℕ → ℕ → ℝ≥0) (Δ : ℕ → ℝ≥0) (K : ℕ → ℕ)
    (hCover : ∀ m t, ∃ i, t ≤ u m i) (hH : ∀ m, u m (K m) = H)
    (hu : ∀ m, StrictMono (u m)) (hu0 : ∀ m, u m 0 = 0)
    (hWidth : ∀ m i, u m (i+1) = u m i+Δ m) (hΔ : Tendsto Δ atTop (𝓝 0))
    (hActive : ∀ m i, MeasurableSet[𝓕 (u m i)] {ω | u m i < θ ω})
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ z ∈ Icc (0 : ℝ) R,
      |Real.exp (-q*(Δ m : ℝ)) * (∫ η, w (z+L.X (Δ m) η) ∂P) -
        w z - (Δ m : ℝ)*G z| ≤ (Δ m : ℝ)*ε) :
    let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
    let S := fun m i ω => if u m i < θ ω then
      Real.exp (-q*(u m (i+1) : ℝ))*w (U (u m i) ω+(L.X (u m (i+1)) ω-L.X (u m i) ω)) -
      Real.exp (-q*(u m i : ℝ))*w (U (u m i) ω) else 0
    (∀ m, Integrable (fun ω => ∑ i ∈ Finset.range (K m), S m i ω) P) ∧
    Tendsto (fun m => ∫ ω, ∑ i ∈ Finset.range (K m), S m i ω ∂P) atTop
      (𝓝 (∫ p : ℝ≥0×Ω,
        if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0 ∂(μ.prod P))) := by
  dsimp only
  letI : IsProbabilityMeasure P := L.isProbability
  let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
  let S := fun m i ω => if u m i < θ ω then
    E (u m (i+1))*w (U (u m i) ω+(L.X (u m (i+1)) ω-L.X (u m i) ω)) -
    E (u m i)*w (U (u m i) ω) else 0
  let F := fun m i ω => if u m i < θ ω then E (u m i)* G (U (u m i) ω) else 0
  let Q := fun m (z : ℝ) => ∫ η, w (z+L.X (Δ m) η) ∂P
  let A := fun m i ω => if u m i < θ ω then
    E (u m (i+1))*Q m (U (u m i) ω)-E (u m i)*w (U (u m i) ω) else 0
  let KΔ := fun m => (Δ m : ℝ)
  let a := fun m i => ∫ ω, A m i ω ∂P
  let b := fun m i => KΔ m*(∫ ω, F m i ω ∂P)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hE (t : ℝ≥0) : ‖E t‖ ≤ 1 := by
    unfold E
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) t.2
  have hEM (t : ℝ≥0) (z : ℝ) (hz : ‖z‖ ≤ M) : ‖E t*z‖ ≤ M :=
    (norm_mul _ _).trans_le ((mul_le_mul (hE t) hz (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hU' (t : ℝ≥0) : Measurable (U t) := (hU t).mono (𝓕.le t) le_rfl
  have hX (t : ℝ≥0) : Measurable (L.X t) := (L.adapted t).mono (𝓕.le t) le_rfl
  have hQ (m : ℕ) : Measurable (Q m) :=
    ((hw.comp (measurable_fst.add ((hX _).comp measurable_snd))).stronglyMeasurable.integral_prod_right').measurable
  have hQb (m : ℕ) (z : ℝ) : ‖Q m z‖ ≤ M := by
    have H := norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ fun η => hM (z+L.X (Δ m) η))
    simpa only [Q,probReal_univ,mul_one] using H
  have hBasic (m i : ℕ) (B : Ω → ℝ) (hB : Measurable B) (hBm : ∀ ω, ‖B ω‖ ≤ M) :
      Integrable (fun ω => if u m i < θ ω then
        E (u m (i+1))*B ω-E (u m i)*w (U (u m i) ω) else 0) P := by
    apply Integrable.of_bound
      (((measurable_const.mul hB).sub (measurable_const.mul (hw.comp (hU' _)))).ite
        (measurableSet_lt measurable_const hθ) measurable_const).aestronglyMeasurable (M+M)
    filter_upwards with ω
    split
    · exact (norm_sub_le _ _).trans (add_le_add (hEM _ _ (hBm ω)) (hEM _ _ (hM _)))
    · simpa only [norm_zero] using add_nonneg hM0 hM0
  have hS (m i : ℕ) : Integrable (S m i) P :=
    hBasic m i _ (hw.comp ((hU' _).add ((hX _).sub (hX _)))) (fun _ => hM _)
  have hA (m i : ℕ) : Integrable (A m i) P :=
    hBasic m i _ ((hQ m).comp (hU' _)) (fun _ => hQb m _)
  obtain ⟨B,hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_bound_of_continuousOn hG
  have hF (m i : ℕ) : Integrable (F m i) P := by
    apply Integrable.of_bound
      ((measurable_const.mul (hGm.comp (hU' _))).ite
        (measurableSet_lt measurable_const hθ) measurable_const).aestronglyMeasurable (max B 0)
    filter_upwards with ω
    change ‖(if u m i < θ ω then E (u m i)*G (U (u m i) ω) else 0)‖ ≤ max B 0
    split
    · rename_i h
      rw [norm_mul]
      exact (mul_le_mul (hE _) ((hB _ (hBand _ _ h)).trans (le_max_left _ _))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simpa only [norm_zero] using le_max_right B 0
  have hMean (m i : ℕ) : (∫ ω, S m i ω ∂P) = a m i := by
    have hgap : u m (i+1)-u m i = Δ m := by rw [hWidth,add_tsub_cancel_left]
    have H' := expected_discounted_source_cell L (u m i) (u m (i+1))
      ((hu m).monotone (Nat.le_succ i)) q (U (u m i)) (hU _) {ω | u m i < θ ω}
      (hActive m i) w hw M hM
    simpa only [S,E,a,A,Q,mem_setOf_eq,hgap] using H'
  have hb (m i : ℕ) : b m i = ∫ ω, KΔ m * F m i ω ∂P :=
    (integral_const_mul _ _).symm
  have hWidthSum (m : ℕ) : (∑ i ∈ Finset.range (K m), KΔ m) ≤ (H : ℝ) := by
    have he (i : ℕ) : KΔ m = (u m (i+1) : ℝ)-(u m i : ℝ) := by
      rw [hWidth,NNReal.coe_add,add_sub_cancel_left]
    calc
      _ = ∑ i ∈ Finset.range (K m), ((u m (i+1) : ℝ)-(u m i : ℝ)) :=
        Finset.sum_congr rfl fun i _ => he i
      _ ≤ _ := by
        rw [Finset.sum_range_sub (fun i => (u m i : ℝ)), hH, hu0]
        simp
  have hLocal (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m in atTop,
      ∀ i < K m, ‖a m i-b m i‖ ≤ KΔ m*ε := by
    filter_upwards [hSmall ε hε] with m hm
    intro i hi
    rw [hb]
    have he : a m i - (∫ ω, KΔ m * F m i ω ∂P) =
        ∫ ω, A m i ω - KΔ m*F m i ω ∂P :=
      (integral_sub (hA m i) ((hF m i).const_mul _)).symm
    rw [he]
    have hDom : ∀ᵐ ω ∂P, ‖A m i ω - KΔ m*F m i ω‖ ≤ KΔ m*ε := by
      filter_upwards with ω
      by_cases hg : u m i < θ ω
      · have hExp : E (u m (i+1)) = E (u m i)*E (Δ m) := by
          unfold E
          rw [hWidth,NNReal.coe_add,mul_add,Real.exp_add]
        simp only [A,F,if_pos hg,hExp]
        rw [show E (u m i)*E (Δ m)*Q m (U (u m i) ω) -
          E (u m i)*w (U (u m i) ω) - KΔ m*(E (u m i)*G (U (u m i) ω)) =
          E (u m i)*(E (Δ m)*Q m (U (u m i) ω)-w (U (u m i) ω)-
          KΔ m*G (U (u m i) ω)) by ring]
        rw [norm_mul]
        exact (mul_le_mul (hE _) (by simpa only [E,Q,KΔ,Real.norm_eq_abs] using hm _ (hBand _ _ hg))
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      · simpa only [A,F,if_neg hg,mul_zero,sub_zero,norm_zero] using
          (show 0 ≤ KΔ m*ε by exact mul_nonneg (Δ m).2 hε.le)
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hDom
  have hError := finite_source_mesh_error_tendsto_zero K a b
    (fun m _ => KΔ m) (H : ℝ) H.2 hWidthSum hLocal
  have hBl := expected_uniform_left_source_mesh_tendsto_v2 P H θ hθ U V hU' q R hq
    G hG hGm hBand hV u Δ K hCover hH hu hu0 hWidth hΔ
  have hTotal := hError.add hBl
  refine ⟨fun m => integrable_finsetSum _ (fun i _ => hS m i),?_⟩
  apply (show Tendsto (fun m => (∑ i ∈ Finset.range (K m), a m i) -
      (∑ i ∈ Finset.range (K m), b m i) +
      (∑ i ∈ Finset.range (K m), b m i)) atTop _ from
        by simpa only [zero_add] using hTotal).congr
  intro m
  rw [sub_add_cancel]
  symm
  rw [integral_finsetSum _ (fun i _ => hS m i)]
  exact Finset.sum_congr rfl fun i _ => hMean m i
