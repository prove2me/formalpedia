-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.I.fx_exists_ball_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:33:05.169835+00:00
-- url     : https://prove2.me/submissions/d72c2d43-279a-40cd-8a5a-46ff45f09d0c

import Definitions.hex_2a.hex_47.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedA
import Definitions.hex_8d.hex_00.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_FixedB
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_dd.hex_f1.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_continuous_ev
import Theorems.hex_68.hex_49.Thm_ReciprocityTheory_L2DbarEstimates_I_fx_ev_eq_zero
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.I
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.I
theorem _root_.solution {M : Type*} [TopologicalSpace M] (n : ℕ) (z : M → V n)
    (hz : IsLocalHomeomorph z) (g : Fin n → M → ℂ) (hg : ∀ i, Holo n z (g i)) (ph ph2 : M → ℝ)
    (hph : SmoothR n z ph) (hph2 : SmoothR n z ph2) (r : ℝ) (hr : 0 < r) (j : ℕ) (ε : ℝ)
    (hε : 0 < ε) (p : M) (hp : p ∈ zeroSet n g) (U : Set M) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ e : OpenPartialHomeomorph M (V n), IsChart n z e ∧ p ∈ e.source ∧
      ∃ ρ > 0, ∃ C1 > 0, ∃ A : ℝ, ball (z p) ρ ⊆ e.target ∧ ∀ y ∈ ball (z p) ρ,
        e.symm y ∈ U ∧ ev n g ph r (e.symm y) ≤ ε ^ 2 / 2 ∧
        ev n g ph r (e.symm y) ≤ C1 * ‖y - z p‖ ^ 2 ∧
        ph2 (e.symm y) + ((n : ℝ) + j) * ph (e.symm y) ≤ A := by
  obtain ⟨e, he, hpe⟩ := exists_chart n z hz p
  have hzp : z p ∈ e.target := by rw [he hpe]; exact e.map_source hpe
  have hsp : e.symm (z p) = p := by rw [he hpe]; exact e.left_inv hpe
  have hcs : ContinuousAt e.symm (z p) := e.continuousAt_symm hzp
  have hre : ∀ f : M → ℝ, SmoothR n z f → Continuous f := fun f hf =>
    (Complex.continuous_re.comp (Smooth.continuous n z hz _ hf)).congr fun x => by simp
  have hev0 : ev n g ph r p = 0 := fx_ev_eq_zero n g ph r p hp

  have hlip : ∀ i, ∃ c : ℝ, ∀ᶠ y in 𝓝 (z p), ‖g i (e.symm y)‖ ≤ c * ‖y - z p‖ := by
    intro i
    have hd : DifferentiableAt ℂ (fun y => g i (e.symm y)) (z p) :=
      (hg i e he).differentiableAt (e.open_target.mem_nhds hzp)
    obtain ⟨c, hc⟩ := hd.hasFDerivAt.isBigO_sub.bound
    refine ⟨c, hc.mono fun y hy => ?_⟩
    have h0 : g i (e.symm (z p)) = 0 := by rw [hsp]; exact hp i
    simpa [h0] using hy
  choose c hc using hlip
  have h1 : ∀ᶠ y in 𝓝 (z p), y ∈ e.target := e.open_target.mem_nhds hzp
  have h2 : ∀ᶠ y in 𝓝 (z p), e.symm y ∈ U := hcs.preimage_mem_nhds (by rw [hsp]; exact hU.mem_nhds hpU)
  have hevc : ContinuousAt (fun y => ev n g ph r (e.symm y)) (z p) :=
    (fx_continuous_ev n z hz g hg ph hph r).continuousAt.comp hcs
  have h3 : ∀ᶠ y in 𝓝 (z p), ev n g ph r (e.symm y) < ε ^ 2 / 2 := by
    refine hevc.eventually (gt_mem_nhds ?_)
    show ev n g ph r (e.symm (z p)) < _
    rw [hsp, hev0]; positivity
  have hψc : ContinuousAt (fun y => ph2 (e.symm y) + ((n : ℝ) + j) * ph (e.symm y)) (z p) :=
    (((hre _ hph2).add (continuous_const.mul (hre _ hph))).continuousAt).comp hcs
  have h4 : ∀ᶠ y in 𝓝 (z p), ph2 (e.symm y) + ((n : ℝ) + j) * ph (e.symm y) <
      ph2 p + ((n : ℝ) + j) * ph p + 1 := by
    refine hψc.eventually (gt_mem_nhds ?_)
    simp only [hsp]; linarith
  have hxc : ContinuousAt (fun y => Real.exp (-ph (e.symm y))) (z p) :=
    ((Real.continuous_exp.comp (hre _ hph).neg).continuousAt).comp hcs
  have h5 : ∀ᶠ y in 𝓝 (z p), Real.exp (-ph (e.symm y)) < Real.exp (-ph p) + 1 := by
    refine hxc.eventually (gt_mem_nhds ?_)
    simp only [hsp]; linarith
  have h6 : ∀ᶠ y in 𝓝 (z p), ∀ i, ‖g i (e.symm y)‖ ≤ c i * ‖y - z p‖ :=
    Filter.eventually_all.2 hc
  obtain ⟨ρ, hρ, hall⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (h2.and (h3.and (h4.and (h5.and h6)))))
  set C1 : ℝ := (∑ i, c i ^ 2) * (Real.exp (-ph p) + 1) / r ^ 2 + 1 with hC1
  have hC1pos : 0 < C1 := by positivity
  refine ⟨e, he, hpe, ρ, hρ, C1, hC1pos, ph2 p + ((n : ℝ) + j) * ph p + 1,
    fun y hy => (hall y hy).1, fun y hy => ?_⟩
  obtain ⟨-, hU', h3', h4', h5', h6'⟩ := hall y hy
  refine ⟨hU', h3'.le, ?_, h4'.le⟩
  have hs : ∑ i, ‖g i (e.symm y)‖ ^ 2 ≤ (∑ i, c i ^ 2) * ‖y - z p‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h6' i) 2
  have hr2 : 0 < r ^ 2 := by positivity
  unfold ev
  rw [div_le_iff₀ hr2]
  have hsum0 : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  calc (∑ i, ‖g i (e.symm y)‖ ^ 2) * Real.exp (-ph (e.symm y))
      ≤ ((∑ i, c i ^ 2) * ‖y - z p‖ ^ 2) * (Real.exp (-ph p) + 1) :=
        mul_le_mul hs h5'.le (Real.exp_pos _).le (by positivity)
    _ ≤ C1 * ‖y - z p‖ ^ 2 * r ^ 2 := by
        rw [hC1, add_mul, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hr2.ne']
        nlinarith [sq_nonneg ‖y - z p‖, sq_nonneg r, mul_nonneg hsum0 (sq_nonneg ‖y - z p‖)]
end ReciprocityTheory.L2DbarEstimates.I
