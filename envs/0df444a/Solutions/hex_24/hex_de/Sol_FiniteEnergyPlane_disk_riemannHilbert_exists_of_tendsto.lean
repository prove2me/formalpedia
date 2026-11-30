-- Prove2me | solution 1 for FiniteEnergyPlane.disk_riemannHilbert_exists_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T19:55:50.386807+00:00
-- url     : https://prove2.me/submissions/01a6f800-e29c-43af-8c83-90d5ce33821e

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_0a.hex_40.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_subseq_tendsto
import Theorems.hex_e9.hex_3e.Thm_FiniteEnergyPlane_disk_riemannHilbert_eLpNorm_le



/-! Closure: an approximate solution sequence with converging point values yields an exact
solution. -/
namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem rhc_eLpNorm_lt_top {w : ℂ → ℂ} (hw : ContinuousOn w (closedBall 0 1)) (p : ℝ≥0∞) :
    eLpNorm w p (volume.restrict (ball 0 1)) < ⊤ := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hw
  refine (eLpNorm_le_of_ae_bound (C := B) ((ae_restrict_iff' measurableSet_ball).2
    (Eventually.of_forall fun x hx => hB x (ball_subset_closedBall hx)))).trans_lt ?_
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne

theorem rhc_continuousOn_res {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (B : ℂ → ℂ →L[ℝ] ℂ) (hB : ContinuousOn B (closedBall 0 1)) :
    ContinuousOn (fun ζ => ds w ζ + Complex.I * dt w ζ + B ζ (w ζ)) (ball 0 1) := by
  have hD : ContinuousOn (fderiv ℝ w) (ball 0 1) :=
    (hw.mono ball_subset_closedBall).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
  have h1 : ContinuousOn (fun ζ => fderiv ℝ w ζ 1) (ball 0 1) := hD.clm_apply continuousOn_const
  have hI : ContinuousOn (fun ζ => fderiv ℝ w ζ Complex.I) (ball 0 1) :=
    hD.clm_apply continuousOn_const
  exact (h1.add (continuousOn_const.mul hI)).add
    ((hB.mono ball_subset_closedBall).clm_apply (hw.continuousOn.mono ball_subset_closedBall))

theorem rhc_main (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (c : Fin k → ℂ) (r : ℝ) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (hzc : ∀ j, Tendsto (fun n => w n (z j)) atTop (𝓝 (c j)))
    (h1 : Tendsto (fun n => w n (ccwLoop 1 0)) atTop (𝓝 (r • φ 0))) :
    ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
      (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0 := by
  set μ : Measure ℂ := volume.restrict (ball 0 1) with hμ
  set q : ℝ≥0∞ := ENNReal.ofReal p with hq
  have hq1 : 1 ≤ q := by rw [hq]; exact ENNReal.one_le_ofReal.2 (by linarith)
  obtain ⟨C, hC⟩ := disk_riemannHilbert_eLpNorm_le A hA φ hφ k hk z hz hzD p hp
  -- eventual bounds on the data
  have ev1 : ∀ᶠ n in atTop, eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) q μ < 1 :=
    hres.eventually (gt_mem_nhds zero_lt_one)
  have ev2 : ∀ᶠ n in atTop, ∀ j, ‖w n (z j)‖ₑ < ‖c j‖ₑ + 1 :=
    Filter.eventually_all.2 fun j => ((continuous_enorm.tendsto _).comp (hzc j)).eventually
      (gt_mem_nhds (ENNReal.lt_add_right enorm_ne_top one_ne_zero))
  have ev3 : ∀ᶠ n in atTop, ‖w n (ccwLoop 1 0)‖ₑ < ‖r • φ 0‖ₑ + 1 :=
    ((continuous_enorm.tendsto _).comp h1).eventually
      (gt_mem_nhds (ENNReal.lt_add_right enorm_ne_top one_ne_zero))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and (ev2.and ev3))
  set W : ℕ → ℂ → ℂ := fun i => w (i + N) with hW
  set F : ℝ≥0∞ := eLpNorm f q μ with hF
  have hFtop : F ≠ ⊤ := (rhc_eLpNorm_lt_top hf.continuousOn q).ne
  have hfm : AEStronglyMeasurable f μ :=
    (hf.continuousOn.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball
  set M : ℝ≥0∞ := C * ((1 + F) + ∑ j, (‖c j‖ₑ + 1) + (‖r • φ 0‖ₑ + 1)) with hM
  have hMtop : M ≠ ⊤ := by
    refine ENNReal.mul_ne_top ENNReal.coe_ne_top ?_
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, hFtop⟩, ?_⟩, ENNReal.add_ne_top.2 ⟨enorm_ne_top, ENNReal.one_ne_top⟩⟩
    exact ENNReal.sum_ne_top.2 fun j _ => ENNReal.add_ne_top.2 ⟨enorm_ne_top, ENNReal.one_ne_top⟩
  have hBd : ∀ i, eLpNorm (W i) q μ ≤ M := by
    intro i
    obtain ⟨hr1, hr2, hr3⟩ := hN (i + N) (Nat.le_add_left N i)
    have hE := hC 1 ⟨zero_le_one, le_rfl⟩ (W i) (hw _) (hbd _)
    simp only [one_smul] at hE
    refine hE.trans (mul_le_mul_right ?_ _)
    have hgm : AEStronglyMeasurable
        (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ + A ζ (W i ζ) - f ζ) μ :=
      ((rhc_continuousOn_res (hw (i + N)) A hA.continuousOn).sub
        (hf.continuousOn.mono ball_subset_closedBall)).aestronglyMeasurable measurableSet_ball
    have hsplit : (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ + A ζ (W i ζ)) =
        (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ + A ζ (W i ζ) - f ζ) + f := by
      funext ζ; simp
    have hg : eLpNorm (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ + A ζ (W i ζ)) q μ ≤ 1 + F := by
      rw [hsplit]
      exact (eLpNorm_add_le hgm hfm hq1).trans (add_le_add hr1.le le_rfl)
    refine add_le_add (add_le_add hg (Finset.sum_le_sum fun j _ => (hr2 j).le)) hr3.le
  have hresW : Tendsto (fun i => eLpNorm
      (fun ζ => ds (W i) ζ + Complex.I * dt (W i) ζ + A ζ (W i ζ) - f ζ) q μ) atTop (𝓝 0) :=
    hres.comp (tendsto_add_atTop_nat N)
  obtain ⟨ψ, hψ, v, hv, hveq, hvbd, hunif, -⟩ := disk_riemannHilbert_exists_subseq_tendsto
    A hA φ hφ k hk p hp f hf W (fun i => hw _) (fun i => hbd _)
    ⟨M.toNNReal, fun i => by rw [ENNReal.coe_toNNReal hMtop]; exact hBd i⟩ hresW
  have hsub : Tendsto (fun i => ψ i + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
  refine ⟨v, hv, hveq, hvbd, fun j => ?_, ?_⟩
  · exact tendsto_nhds_unique (hunif.tendsto_at (ball_subset_closedBall (hzD j)))
      ((hzc j).comp hsub)
  · have h1mem : ccwLoop 1 0 ∈ closedBall (0 : ℂ) 1 :=
      sphere_subset_closedBall (by simp [ccwLoop])
    exact tendsto_nhds_unique (hunif.tendsto_at h1mem) (h1.comp hsub)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (c : Fin k → ℂ) (r : ℝ) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (hzc : ∀ j, Tendsto (fun n => w n (z j)) atTop (𝓝 (c j)))
    (h1 : Tendsto (fun n => w n (ccwLoop 1 0)) atTop (𝓝 (r • φ 0))) :
    ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
      (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0 :=
  rhc_main A hA φ hφ k hk z hz hzD p hp f hf c r w hw hbd hres hzc h1
