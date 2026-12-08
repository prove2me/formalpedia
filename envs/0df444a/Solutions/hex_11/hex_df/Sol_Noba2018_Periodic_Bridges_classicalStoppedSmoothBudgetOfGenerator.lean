-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalStoppedSmoothBudgetOfGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T21:09:39.372535+00:00
-- url     : https://prove2.me/submissions/5395bdb8-c5bf-452d-8556-8af4f56370ee

import Theorems.hex_75.hex_94.Thm_Noba2018_Periodic_Bridges_classicalStoppedSmoothBudgetOfSourceMesh
import Theorems.hex_cf.hex_d1.Thm_Noba2018_Periodic_Bridges_classicalControlledSourceMeshData
import Theorems.hex_47.hex_1b.Thm_Noba2018_Periodic_Bridges_classicalFrozenPaidMonoCapV2
import Theorems.hex_06.hex_32.Thm_Noba2018_Periodic_expected_actual_stopped_source_mesh_tendsto
import Theorems.hex_aa.hex_13.Thm_Noba2018_Periodic_right_mesh_terminal_integral_tendsto
import Theorems.hex_fa.hex_07.Thm_Noba2018_Periodic_expected_periodic_paid_mesh_closed_stop_tendsto
import Definitions.hex_ba.hex_e1.Def_Noba2018_Periodic_rightMeshIndex
import Mathlib.Tactic.Linarith
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical Noba2018.Periodic Noba2018.Periodic.Bridges
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ}

/-- A bounded local test with nonpositive discounted generator on the
strictly positive shifted reserve band gives the actual smooth stopped
classical budget. This is the deterministic-clock specialization of the
verified stationary-increment mesh, not a random-duration Markov argument. -/
theorem solution
    (X : SpectrallyNegativeLevy P 𝓕) (D : ℝ≥0 → Ω → ℝ)
    (x δ R q M : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ)
    (hD : IsAdmissible X x D) [𝓕.IsRightContinuous]
    (H : ℝ≥0) (hH : 0 < H) (θ : Ω → ℝ≥0)
    (hStop : IsStoppingTime 𝓕 (fun ω => (θ ω : ℝ≥0∞)))
    (hHθ : ∀ ω, θ ω ≤ H)
    (hθ : ∀ ω, (θ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (hR : ∀ ω t, t ≤ θ ω → x + X.X t ω ≤ R)
    (w G : ℝ → ℝ) (hw : Differentiable ℝ w) (hMono : Monotone w)
    (hw' : ∀ z ∈ Icc 0 (R+δ), 1 ≤ deriv w z) (hM : ∀ z, ‖w z‖ ≤ M)
    (hG : ContinuousOn G (Icc 0 (R+δ))) (hGm : Measurable G)
    (hGneg : ∀ z ∈ Icc δ (R+δ), G z ≤ 0)
    (hSmall : ∀ ε > (0 : ℝ), ∀ᶠ h : ℝ in 𝓝[>] (0 : ℝ), ∀ z ∈ Icc 0 (R+δ),
      |Real.exp (-q*h) * (∫ η, w (z+X.X h.toNNReal η) ∂P) - w z - h*G z| ≤ h*ε) :
    let A := fun t ω => classicalFrozenPaid X D x ω (θ ω) t
    let T := fun ω => Real.exp (-q * (θ ω : ℝ)) * w (x + δ + X.X (θ ω) ω - A (θ ω) ω)
    let C := fun ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-q*t)) ∂(dividendMeasure D ω)).toReal
    Integrable T P ∧ Integrable C P ∧ (∫ ω, T ω + C ω ∂P) ≤ w (x+δ) := by
  letI : IsProbabilityMeasure P := X.isProbability
  have hθm : Measurable θ := by
    have H' := ENNReal.measurable_toNNReal.comp hStop.measurable'
    simpa only [Function.comp_def,ENNReal.toNNReal_coe] using H'
  obtain ⟨Δ,u,hΔ,hd,hu,hu0,hWidth,hFinal,hCover⟩ :=
    Noba2018.Periodic.exists_uniform_positive_horizon_mesh H hH
  let K := fun (m : ℕ) => m+1
  let hkH (m : ℕ) (ω : Ω) : θ ω ≤ u m (K m) :=
    (hHθ ω).trans_eq (hFinal m).symm
  let k := fun (m : ℕ) (ω : Ω) => Noba2018.Periodic.rightMeshIndex (u m) (θ ω) ⟨K m,hkH m ω⟩
  have hkm (m : ℕ) : Measurable (k m) := by
    apply measurable_of_Iic
    intro i
    have H' : (k m) ⁻¹' Iic i = θ ⁻¹' Iic (u m i) := by
      ext ω
      change k m ω ≤ i ↔ θ ω ≤ u m i
      exact ⟨fun h => (Noba2018.Periodic.rightMeshIndex_spec _ _ _).trans ((hu m).monotone h),
        Noba2018.Periodic.rightMeshIndex_le _ _ _⟩
    rw [H']
    exact hθm measurableSet_Iic
  have hAct (m : ℕ) (ω : Ω) (i : ℕ) (hi : i < k m ω) : u m i < θ ω :=
    Noba2018.Periodic.rightMeshIndex_min _ _ _ hi
  have hGate (t : ℝ≥0) : MeasurableSet[𝓕 t] {ω | t < θ ω} := by
    have H' := (hStop.measurableSet_le t).compl
    convert H' using 1
    ext ω
    change t < θ ω ↔ ¬ (θ ω : ℝ≥0∞) ≤ (t : ℝ≥0∞)
    rw [ENNReal.coe_le_coe,not_le]
  have hSmall' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ m in atTop, ∀ z ∈ Icc 0 (R+δ),
      |Real.exp (-q*(Δ m : ℝ)) * (∫ η, w (z+X.X (Δ m) η) ∂P) -
        w z - (Δ m : ℝ)*G z| ≤ (Δ m : ℝ)*ε := by
    have hΔ' : Tendsto (fun m => (Δ m : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨NNReal.continuous_coe.continuousAt.tendsto.comp hΔ,
        Eventually.of_forall fun m => NNReal.coe_pos.2 (hd m)⟩
    filter_upwards [hΔ'.eventually (hSmall ε hε)] with m hm
    simpa only [Real.toNNReal_coe] using hm
  let U := fun t ω => x + δ + X.X t ω - rightLimit D t ω
  let V := fun t ω => x + δ + Function.leftLim (fun s => X.X s ω) t - D t ω
  obtain ⟨hU,hUB,hV,hVB⟩ := classicalControlledSourceMeshData X D x δ (R+δ) hD θ hθ
    (fun ω t ht => by linarith [hR ω t ht])
  have hSource := Noba2018.Periodic.expected_actual_stopped_source_mesh_tendsto
    X H θ hθm U V hU q (R+δ) hq G w hG hGm hw.continuous.measurable M hM
    (fun ω s hs => ⟨hδ.trans (hUB ω s hs).1,(hUB ω s hs).2⟩) hV
    u Δ K hCover hFinal hu hu0 hWidth hΔ (fun m i => hGate (u m i)) hSmall'
  let μ := ((volume : Measure ℝ).restrict (Ioc 0 (H : ℝ))).map Real.toNNReal
  let F := fun p : ℝ≥0 × Ω => if p.1 ≤ θ p.2 then Real.exp (-q*(p.1 : ℝ))*G (V p.1 p.2) else 0
  have hμ : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ≥0) H := by
    exact (ae_map_iff (p := fun t => t ∈ Ioc (0 : ℝ≥0) H) measurable_real_toNNReal.aemeasurable
      measurableSet_Ioc).2 (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc : MeasurableSet (Ioc 0 (H : ℝ)))] with t ht
      change 0 < Real.toNNReal t ∧ Real.toNNReal t ≤ H
      refine ⟨Real.toNNReal_pos.2 ht.1, NNReal.coe_le_coe.1 ?_⟩
      rw [Real.coe_toNNReal _ ht.1.le]
      exact ht.2)
  have hc : (∫ p, F p ∂(μ.prod P)) ≤ 0 := by
    apply integral_nonpos_of_ae
    have hp : ∀ᵐ p : ℝ≥0 × Ω ∂(μ.prod P), p.1 ∈ Ioc (0 : ℝ≥0) H :=
      (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := P)).ae hμ
    filter_upwards [hp] with p hp
    dsimp only [F]
    split_ifs with h
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hGneg _ (hVB p.2 p.1 hp.1 h))
    · exact le_rfl
  refine classicalStoppedSmoothBudgetOfSourceMesh X D x δ R q M hq hδ hD θ hθm hθ hR
    w hw hMono hw' hM u k Δ hΔ hkm (fun m => (hu m).monotone) hu0
    (fun m ω => Noba2018.Periodic.rightMeshIndex_spec _ _ _) hAct (fun m i => (hWidth m i).le) ?_
  dsimp only at hSource ⊢
  let E := fun t : ℝ≥0 => Real.exp (-q*(t : ℝ))
  have hRows (m : ℕ) :
      (fun ω => ∑ i ∈ Finset.range (K m), if u m i < θ ω then
        E (u m (i+1))*w (U (u m i) ω+(X.X (u m (i+1)) ω-X.X (u m i) ω)) -
          E (u m i)*w (U (u m i) ω) else 0) =
      fun ω => ∑ i ∈ Finset.range (k m ω),
        (E (u m (i+1))*w (x+δ+X.X (u m (i+1)) ω-rightLimit D (u m i) ω) -
          E (u m i)*w (U (u m i) ω)) := by
    funext ω
    rw [Noba2018.Periodic.stopped_mesh_row_eq_ceiling_sum (u m) (hu m).monotone (K m)
      (θ ω) (hkH m ω)]
    change (∑ i ∈ Finset.range (k m ω), _) = _
    apply Finset.sum_congr rfl
    intro i hi
    have he : U (u m i) ω + (X.X (u m (i+1)) ω - X.X (u m i) ω) =
        x+δ+X.X (u m (i+1)) ω-rightLimit D (u m i) ω := by dsimp [U]; ring
    rw [he]
  refine ⟨fun m => ?_, _,hc,?_⟩
  · have H' := hSource.1 m
    change Integrable (fun ω => ∑ i ∈ Finset.range (K m), if u m i < θ ω then
      E (u m (i+1))*w (U (u m i) ω+(X.X (u m (i+1)) ω-X.X (u m i) ω)) -
        E (u m i)*w (U (u m i) ω) else 0) P at H'
    simpa only [hRows m,U,E] using H'
  · refine hSource.2.congr ?_
    intro m
    change (∫ ω, (fun ω => ∑ i ∈ Finset.range (K m), if u m i < θ ω then
      E (u m (i+1))*w (U (u m i) ω+(X.X (u m (i+1)) ω-X.X (u m i) ω)) -
        E (u m i)*w (U (u m i) ω) else 0) ω ∂P) = _
    rw [hRows]
