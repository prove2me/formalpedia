-- Prove2me | solution 1 for DeepBisimulationControl.optValue_lipschitz_piBisimMetric
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:49:29.854408+00:00
-- url     : https://prove2.me/submissions/8ec89c26-bbe0-44b8-be80-70ce7195acb3

import Mathlib
import Definitions.hex_85.hex_1e.Def_DeepBisimulationControl_Basic

open Filter Topology

namespace DeepBisimulationControl

theorem _root_.solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty A]
    (P : S → A → S → ℝ) (hP : IsKernel P) (R : S → A → ℝ) (gamma c : ℝ)
    (hg0 : 0 ≤ gamma) (hg1 : gamma < 1) (hc1 : c < 1) (hgc : gamma ≤ c)
    (pi : S → A → ℝ) (hpi : IsOptimalPolicy P R gamma pi) (s t : S) :
    |optValue P R gamma s - optValue P R gamma t| ≤ 1 / (1 - c) * piBisimMetric P R c pi s t := by
  let K : S → S → ℝ := policyKernel P pi
  let r : S → ℝ := policyReward R pi
  let d : ℕ → S → S → ℝ := fun n => (piBisimOperator P R c pi)^[n] 0
  let M : Matrix S S ℝ := Matrix.of K
  let u : ℕ → S → ℝ := fun n x => gamma ^ n * ((M ^ n).mulVec r) x
  let V : ℕ → S → ℝ := fun N x => ∑ n ∈ Finset.range N, u n x
  let Br : ℝ := ∑ x : S, |r x|
  let B : ℝ := 2 * Br
  have hc0 : 0 ≤ c := le_trans hg0 hgc
  have hc_sub : 0 < 1 - c := sub_pos.mpr hc1
  have hc_sub_nn : 0 ≤ 1 - c := le_of_lt hc_sub
  have hK_nonneg : ∀ x y, 0 ≤ K x y := by
    intro x y
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hpi.1.1 x a) (hP.1 x a y)
  have hK_sum : ∀ x, ∑ y, K x y = 1 := by
    intro x
    change ∑ y, ∑ a, pi x a * P x a y = 1
    rw [Finset.sum_comm]
    have h1 : ∀ a, ∑ y, pi x a * P x a y = pi x a := by
      intro a
      rw [← Finset.mul_sum, hP.2 x a, mul_one]
    rw [Finset.sum_congr rfl fun a _ => h1 a]
    exact hpi.1.2 x
  have hg0_coupling : ∀ x y, IsCoupling (K x) (K y) (fun x' y' => K x x' * K y y') := by
    intro x y
    refine ⟨fun x' y' => mul_nonneg (hK_nonneg x x') (hK_nonneg y y'), fun x' => ?_, fun y' => ?_⟩
    · rw [← Finset.mul_sum, hK_sum y, mul_one]
    · rw [← Finset.sum_mul, hK_sum x, one_mul]
  have hBr_nonneg : 0 ≤ Br := Finset.sum_nonneg fun x _ => abs_nonneg (r x)
  have hB_nonneg : 0 ≤ B := by linarith
  have hr_le : ∀ x, |r x| ≤ Br := fun x =>
    Finset.single_le_sum (fun y _ => abs_nonneg (r y)) (Finset.mem_univ x)
  have hr_diff_le : ∀ x y, |r x - r y| ≤ B := by
    intro x y
    have h1 : |r x - r y| ≤ |r x| + |r y| := abs_sub (r x) (r y)
    have h2 := hr_le x
    have h3 := hr_le y
    linarith
  have hd_zero : ∀ x y, d 0 x y = 0 := fun _ _ => rfl
  have hd_succ : ∀ n x y, d (n + 1) x y =
      (1 - c) * |r x - r y| + c * wasserstein1 (d n) (K x) (K y) := by
    intro n x y
    change ((piBisimOperator P R c pi)^[n + 1] 0) x y = _
    rw [Function.iterate_succ_apply']
    rfl
  have hd_bounds : ∀ n, (∀ x y, 0 ≤ d n x y) ∧ (∀ x y, d n x y ≤ B) := by
    intro n
    induction n with
    | zero =>
       exact ⟨fun x y => le_refl 0, fun x y => hB_nonneg⟩
    | succ n ih =>
      refine ⟨fun x y => ?_, fun x y => ?_⟩
      · rw [hd_succ]
        have hW_nn : 0 ≤ wasserstein1 (d n) (K x) (K y) := by
          unfold wasserstein1
          apply le_csInf
          · exact ⟨_, ⟨fun x' y' => K x x' * K y y', hg0_coupling x y, rfl⟩⟩
          rintro _ ⟨g, hg, rfl⟩
          exact Finset.sum_nonneg fun x' _ =>
            Finset.sum_nonneg fun y' _ => mul_nonneg (hg.1 x' y') (ih.1 x' y')
        positivity
      · rw [hd_succ]
        have h_bdd : BddBelow ((fun g : S → S → ℝ => ∑ x', ∑ y', g x' y' * d n x' y') ''
            {g | IsCoupling (K x) (K y) g}) := by
          refine ⟨0, ?_⟩
          rintro _ ⟨g, hg, rfl⟩
          exact Finset.sum_nonneg fun x' _ =>
            Finset.sum_nonneg fun y' _ => mul_nonneg (hg.1 x' y') (ih.1 x' y')
        have hW_le : wasserstein1 (d n) (K x) (K y) ≤ B := by
          calc wasserstein1 (d n) (K x) (K y)
              ≤ ∑ x', ∑ y', (K x x' * K y y') * d n x' y' :=
                csInf_le h_bdd ⟨fun x' y' => K x x' * K y y', hg0_coupling x y, rfl⟩
            _ ≤ ∑ x', ∑ y', (K x x' * K y y') * B :=
                Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ =>
                  mul_le_mul_of_nonneg_left (ih.2 x' y') (mul_nonneg (hK_nonneg x x') (hK_nonneg y y'))
            _ = B := by
                have hsum : ∀ x', ∑ y', (K x x' * K y y') * B = K x x' * B := by
                  intro x'
                  rw [← Finset.sum_mul, ← Finset.mul_sum, hK_sum y, mul_one]
                rw [Finset.sum_congr rfl fun x' _ => hsum x', ← Finset.sum_mul, hK_sum x, one_mul]
        have hr_b := hr_diff_le x y
        nlinarith
  have hd_le_metric : ∀ n x y, d n x y ≤ piBisimMetric P R c pi x y := by
    intro n x y
    have h_bdd : BddAbove (Set.range (fun m => d m x y)) := by
      refine ⟨B, ?_⟩
      rintro _ ⟨m, rfl⟩
      exact (hd_bounds m).2 x y
    exact le_ciSup h_bdd n
  have hu_zero : ∀ x, u 0 x = r x := by
    intro x
    change gamma ^ 0 * (((M ^ 0).mulVec r) x) = r x
    rw [pow_zero, pow_zero, one_mul, Matrix.one_mulVec]
  have hu_succ : ∀ n x, u (n + 1) x = gamma * ∑ x', K x x' * u n x' := by
    intro n x
    have hM : ((M ^ (n + 1)).mulVec r) x = ∑ x', K x x' * ((M ^ n).mulVec r) x' := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    change gamma ^ (n + 1) * (((M ^ (n + 1)).mulVec r) x) = _
    rw [hM, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    change gamma ^ (n + 1) * (K x x' * ((M ^ n).mulVec r) x') =
      gamma * (K x x' * (gamma ^ n * ((M ^ n).mulVec r) x'))
    ring
  have hV_zero : ∀ x, V 0 x = 0 := fun _ => rfl
  have hV_succ : ∀ N x, V (N + 1) x = r x + gamma * ∑ x', K x x' * V N x' := by
    intro N x
    change ∑ n ∈ Finset.range (N + 1), u n x = _
    rw [Finset.sum_range_succ', hu_zero x, add_comm]
    congr 1
    calc ∑ n ∈ Finset.range N, u (n + 1) x
        = ∑ n ∈ Finset.range N, gamma * ∑ x', K x x' * u n x' :=
          Finset.sum_congr rfl fun n _ => hu_succ n x
      _ = gamma * ∑ n ∈ Finset.range N, ∑ x', K x x' * u n x' := by
          rw [← Finset.mul_sum]
      _ = gamma * ∑ x', ∑ n ∈ Finset.range N, K x x' * u n x' := by
          rw [Finset.sum_comm]
      _ = gamma * ∑ x', K x x' * V N x' := by
          congr 1
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [← Finset.mul_sum]
  have hV_lip : ∀ n x y, (1 - c) * |V n x - V n y| ≤ d n x y := by
    intro n
    induction n with
    | zero =>
      intro x y
      simp [hV_zero, hd_zero]
    | succ n ih =>
      intro x y
      let D : ℝ := |∑ x', K x x' * V n x' - ∑ y', K y y' * V n y'|
      have hD_nonneg : 0 ≤ D := abs_nonneg _
      have hD_le : (1 - c) * D ≤ wasserstein1 (d n) (K x) (K y) := by
        unfold wasserstein1
        apply le_csInf
        · exact ⟨_, ⟨fun x' y' => K x x' * K y y', hg0_coupling x y, rfl⟩⟩
        rintro _ ⟨g, hg, rfl⟩
        have h_diff : ∑ x', K x x' * V n x' - ∑ y', K y y' * V n y' =
            ∑ x', ∑ y', g x' y' * (V n x' - V n y') := by
          have h1 : ∑ x', K x x' * V n x' = ∑ x', ∑ y', g x' y' * V n x' := by
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [← hg.2.1 x', Finset.sum_mul]
          have h2 : ∑ y', K y y' * V n y' = ∑ x', ∑ y', g x' y' * V n y' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y' _ => ?_
            rw [← hg.2.2 y', Finset.sum_mul]
          rw [h1, h2, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [← mul_sub]
        have h_abs : D ≤ ∑ x', ∑ y', g x' y' * |V n x' - V n y'| := by
          change |∑ x', K x x' * V n x' - ∑ y', K y y' * V n y'| ≤ _
          rw [h_diff]
          calc |∑ x', ∑ y', g x' y' * (V n x' - V n y')|
              ≤ ∑ x', |∑ y', g x' y' * (V n x' - V n y')| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ x', ∑ y', |g x' y' * (V n x' - V n y')| :=
                Finset.sum_le_sum fun x' _ => Finset.abs_sum_le_sum_abs _ _
            _ = ∑ x', ∑ y', g x' y' * |V n x' - V n y'| := by
                refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
                rw [abs_mul, abs_of_nonneg (hg.1 x' y')]
        calc (1 - c) * D
            ≤ (1 - c) * ∑ x', ∑ y', g x' y' * |V n x' - V n y'| :=
              mul_le_mul_of_nonneg_left h_abs hc_sub_nn
          _ = ∑ x', ∑ y', g x' y' * ((1 - c) * |V n x' - V n y'|) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y' _ => ?_
              ring
          _ ≤ ∑ x', ∑ y', g x' y' * d n x' y' :=
              Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ =>
                mul_le_mul_of_nonneg_left (ih x' y') (hg.1 x' y')
      have hV_diff : V (n + 1) x - V (n + 1) y =
          (r x - r y) + gamma * (∑ x', K x x' * V n x' - ∑ y', K y y' * V n y') := by
        rw [hV_succ n x, hV_succ n y]
        ring
      have hV_abs : |V (n + 1) x - V (n + 1) y| ≤ |r x - r y| + gamma * D := by
        rw [hV_diff]
        calc |(r x - r y) + gamma * (∑ x', K x x' * V n x' - ∑ y', K y y' * V n y')|
            ≤ |r x - r y| + |gamma * (∑ x', K x x' * V n x' - ∑ y', K y y' * V n y')| :=
              abs_add_le _ _
          _ = |r x - r y| + gamma * D := by
              rw [abs_mul, abs_of_nonneg hg0]
      rw [hd_succ]
      calc (1 - c) * |V (n + 1) x - V (n + 1) y|
          ≤ (1 - c) * (|r x - r y| + gamma * D) :=
            mul_le_mul_of_nonneg_left hV_abs hc_sub_nn
        _ = (1 - c) * |r x - r y| + gamma * ((1 - c) * D) := by ring
        _ ≤ (1 - c) * |r x - r y| + c * ((1 - c) * D) := by
            have h1 : gamma * ((1 - c) * D) ≤ c * ((1 - c) * D) :=
              mul_le_mul_of_nonneg_right hgc (mul_nonneg hc_sub_nn hD_nonneg)
            linarith
        _ ≤ (1 - c) * |r x - r y| + c * wasserstein1 (d n) (K x) (K y) := by
            have h2 : c * ((1 - c) * D) ≤ c * wasserstein1 (d n) (K x) (K y) :=
              mul_le_mul_of_nonneg_left hD_le hc0
            linarith
  have hM_bound : ∀ n x, |((M ^ n).mulVec r) x| ≤ Br := by
    intro n
    induction n with
    | zero =>
      intro x
      have h0 : ((M ^ 0).mulVec r) x = r x := by
        rw [pow_zero, Matrix.one_mulVec]
      rw [h0]
      exact hr_le x
    | succ n ih =>
      intro x
      have hM : ((M ^ (n + 1)).mulVec r) x = ∑ x', K x x' * ((M ^ n).mulVec r) x' := by
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        rfl
      rw [hM]
      calc |∑ x', K x x' * ((M ^ n).mulVec r) x'|
          ≤ ∑ x', |K x x' * ((M ^ n).mulVec r) x'| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ x', K x x' * |((M ^ n).mulVec r) x'| := by
            refine Finset.sum_congr rfl fun x' _ => ?_
            rw [abs_mul, abs_of_nonneg (hK_nonneg x x')]
        _ ≤ ∑ x', K x x' * Br :=
            Finset.sum_le_sum fun x' _ => mul_le_mul_of_nonneg_left (ih x') (hK_nonneg x x')
        _ = Br := by
            rw [← Finset.sum_mul, hK_sum x, one_mul]
  have hu_bound : ∀ x n, ‖u n x‖ ≤ gamma ^ n * Br := by
    intro x n
    rw [Real.norm_eq_abs]
    change |gamma ^ n * ((M ^ n).mulVec r) x| ≤ gamma ^ n * Br
    rw [abs_mul, abs_of_nonneg (pow_nonneg hg0 n)]
    exact mul_le_mul_of_nonneg_left (hM_bound n x) (pow_nonneg hg0 n)
  have hu_summable : ∀ x, Summable (fun n => u n x) := by
    intro x
    have h1 : Summable (fun n : ℕ => gamma ^ n * Br) :=
      (summable_geometric_of_lt_one hg0 hg1).mul_right Br
    have h2 : Summable (fun n : ℕ => ‖u n x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hu_bound x) h1
    exact h2.of_norm
  have hV_tendsto : ∀ x, Tendsto (fun N => V N x) atTop (𝓝 (policyValue P R gamma pi x)) := by
    intro x
    exact ((hu_summable x).hasSum).tendsto_sum_nat
  have h_tendsto : Tendsto (fun N => (1 - c) * |V N s - V N t|) atTop
      (𝓝 ((1 - c) * |policyValue P R gamma pi s - policyValue P R gamma pi t|)) :=
    (((hV_tendsto s).sub (hV_tendsto t)).abs).const_mul (1 - c)
  have h_lim_le : (1 - c) * |policyValue P R gamma pi s - policyValue P R gamma pi t| ≤
      piBisimMetric P R c pi s t :=
    le_of_tendsto h_tendsto (Filter.Eventually.of_forall fun N =>
      le_trans (hV_lip N s t) (hd_le_metric N s t))
  have h_opt : (1 - c) * |optValue P R gamma s - optValue P R gamma t| ≤
      piBisimMetric P R c pi s t := by
    rw [← hpi.2 s, ← hpi.2 t]
    exact h_lim_le
  calc |optValue P R gamma s - optValue P R gamma t|
      = 1 / (1 - c) * ((1 - c) * |optValue P R gamma s - optValue P R gamma t|) := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hc_sub), one_mul]
    _ ≤ 1 / (1 - c) * piBisimMetric P R c pi s t :=
        mul_le_mul_of_nonneg_left h_opt (by positivity)

end DeepBisimulationControl
