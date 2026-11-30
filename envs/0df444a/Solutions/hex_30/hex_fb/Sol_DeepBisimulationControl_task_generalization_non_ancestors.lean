-- Prove2me | solution 1 for DeepBisimulationControl.task_generalization_non_ancestors
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:50:34.247976+00:00
-- url     : https://prove2.me/submissions/e08515ef-aa9f-4539-8085-9762317ccd43

import Mathlib
import Definitions.hex_85.hex_1e.Def_DeepBisimulationControl_Basic

open Filter Topology

namespace DeepBisimulationControl

theorem _root_.solution {I A : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [Fintype A] [Nonempty A]
    (T : ∀ i, (∀ j, X j) → A → X i → ℝ)
    (hT0 : ∀ i s a x, 0 ≤ T i s a x) (hT1 : ∀ i s a, ∑ x, T i s a x = 1)
    (pa : I → Set I) (hpa : ∀ i a x, DependsOnlyOn (fun s => T i s a x) (pa i))
    (R : (∀ j, X j) → A → ℝ) (paR : Set I) (hR : ∀ a, DependsOnlyOn (fun s => R s a) paR)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (s s' : ∀ j, X j) (hss' : ∀ j ∈ causalAncestors pa paR, s j = s' j) :
    bisimMetric (factoredKernel T) R c s s' = 0 ∧
    ∀ (m : ℕ) (phi : (∀ j, X j) → Fin m → ℝ),
      (∀ u v, l1Dist (phi u) (phi v) = bisimMetric (factoredKernel T) R c u v) → phi s = phi s' := by
  classical
  let P := factoredKernel T
  let AN := causalAncestors pa paR
  have h_prod_sum : ∀ (F : ∀ i, X i → ℝ),
      (∑ p : ∀ i, X i, ∏ i, F i (p i)) = ∏ i, ∑ x : X i, F i x := by
    intro F
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have hP_nonneg : ∀ u a x, 0 ≤ P u a x := by
    intro u a x
    exact Finset.prod_nonneg fun i _ => hT0 i u a (x i)
  have hP_sum : ∀ u a, ∑ x, P u a x = 1 := by
    intro u a
    change (∑ x : ∀ j, X j, ∏ i, T i u a (x i)) = 1
    rw [h_prod_sum]
    exact Finset.prod_eq_one fun i _ => hT1 i u a
  have hAN_paR : ∀ j ∈ paR, j ∈ AN := by
    intro j hj
    exact ⟨j, hj, Relation.ReflTransGen.refl⟩
  have hAN_pa : ∀ i ∈ AN, ∀ j ∈ pa i, j ∈ AN := by
    rintro i ⟨k, hk, hik⟩ j hj
    exact ⟨k, hk, Relation.ReflTransGen.head hj hik⟩
  have h_iter : ∀ n : ℕ,
      (∀ u v, 0 ≤ ((bisimOperator P R c)^[n] 0) u v) ∧
      (∀ u v, (∀ j ∈ AN, u j = v j) → ((bisimOperator P R c)^[n] 0) u v = 0) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ _ => le_rfl, fun _ _ _ => rfl⟩
    | succ n ih =>
      rcases ih with ⟨hd_nonneg, hd_zero⟩
      set d := (bisimOperator P R c)^[n] 0
      have h_step : ((bisimOperator P R c)^[n + 1] 0) = bisimOperator P R c d :=
        Function.iterate_succ_apply' (bisimOperator P R c) n 0
      rw [h_step]
      have hW_lb : ∀ u v a, ∀ b ∈ (fun g : (∀ j, X j) → (∀ j, X j) → ℝ =>
          ∑ x, ∑ y, g x y * d x y) '' {g | IsCoupling (P u a) (P v a) g}, 0 ≤ b := by
        rintro u v a _ ⟨g, ⟨hg0, _, _⟩, rfl⟩
        exact Finset.sum_nonneg fun x _ =>
          Finset.sum_nonneg fun y _ => mul_nonneg (hg0 x y) (hd_nonneg x y)
      have hW_nonneg : ∀ u v a, 0 ≤ wasserstein1 d (P u a) (P v a) := by
        intro u v a
        apply le_csInf
        · refine ⟨_, ⟨fun x y => P u a x * P v a y, ?_, rfl⟩⟩
          refine ⟨fun x y => mul_nonneg (hP_nonneg u a x) (hP_nonneg v a y),
            fun x => by rw [← Finset.mul_sum, hP_sum v a, mul_one],
            fun y => by rw [← Finset.sum_mul, hP_sum u a, one_mul]⟩
        · exact hW_lb u v a
      refine ⟨?_, ?_⟩
      · intro u v
        obtain ⟨a0⟩ := ‹Nonempty A›
        have h_term_nonneg : ∀ a, 0 ≤ (1 - c) * |R u a - R v a| + c * wasserstein1 d (P u a) (P v a) := by
          intro a
          exact add_nonneg
            (mul_nonneg (sub_nonneg.mpr (le_of_lt hc1)) (abs_nonneg _))
            (mul_nonneg hc0 (hW_nonneg u v a))
        unfold bisimOperator
        exact le_trans (h_term_nonneg a0)
          (le_ciSup (f := fun a => (1 - c) * |R u a - R v a| + c * wasserstein1 d (P u a) (P v a)) (Set.finite_range _).bddAbove a0)
      · intro u v huv
        have h_term_zero : ∀ a, (1 - c) * |R u a - R v a| + c * wasserstein1 d (P u a) (P v a) = 0 := by
          intro a
          have hRua : R u a = R v a := hR a u v (fun j hj => huv j (hAN_paR j hj))
          have hW0 : wasserstein1 d (P u a) (P v a) = 0 := by
            apply le_antisymm _ (hW_nonneg u v a)
            apply csInf_le ⟨0, hW_lb u v a⟩
            let g_coord (i : I) (x_i y_i : X i) : ℝ :=
              if i ∈ AN then (if x_i = y_i then T i u a x_i else 0)
              else T i u a x_i * T i v a y_i
            let g (x y : ∀ i, X i) : ℝ := ∏ i, g_coord i (x i) (y i)
            refine ⟨g, ⟨?_, ?_, ?_⟩, ?_⟩
            · intro x y
              apply Finset.prod_nonneg
              intro i _
              dsimp only [g_coord]
              split_ifs
              · exact hT0 i u a (x i)
              · exact le_rfl
              · exact mul_nonneg (hT0 i u a (x i)) (hT0 i v a (y i))
            · intro x
              change (∑ y : ∀ j, X j, ∏ i, g_coord i (x i) (y i)) = ∏ i, T i u a (x i)
              rw [h_prod_sum]
              apply Finset.prod_congr rfl
              intro i _
              by_cases hi : i ∈ AN
              · simp only [g_coord, if_pos hi]
                rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ (x i))]
              · simp only [g_coord, if_neg hi]
                rw [← Finset.mul_sum, hT1 i v a, mul_one]
            · intro y
              change (∑ x : ∀ j, X j, ∏ i, g_coord i (x i) (y i)) = ∏ i, T i v a (y i)
              rw [h_prod_sum (fun i z => g_coord i z (y i))]
              apply Finset.prod_congr rfl
              intro i _
              by_cases hi : i ∈ AN
              · simp only [g_coord, if_pos hi]
                rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ (y i))]
                exact hpa i a (y i) u v (fun j hj => huv j (hAN_pa i hi j hj))
              · simp only [g_coord, if_neg hi]
                rw [← Finset.sum_mul, hT1 i u a, one_mul]
            · apply Finset.sum_eq_zero
              intro x _
              apply Finset.sum_eq_zero
              intro y _
              by_cases hxy : ∀ j ∈ AN, x j = y j
              · rw [hd_zero x y hxy, mul_zero]
              · push_neg at hxy
                rcases hxy with ⟨j, hjAN, hjne⟩
                have hg0 : g x y = 0 := by
                  apply Finset.prod_eq_zero (Finset.mem_univ j)
                  simp only [g_coord, if_pos hjAN, if_neg hjne]
                rw [hg0, zero_mul]
          rw [hRua, sub_self, abs_zero, mul_zero, hW0, mul_zero, add_zero]
        unfold bisimOperator
        simp_rw [h_term_zero]
        exact ciSup_const
  have h_bisim_zero : bisimMetric P R c s s' = 0 := by
    unfold bisimMetric
    simp_rw [fun n => (h_iter n).2 s s' hss']
    exact ciSup_const
  refine ⟨h_bisim_zero, ?_⟩
  intro m phi hphi
  have hl1 : l1Dist (phi s) (phi s') = 0 := by
    rw [hphi s s', h_bisim_zero]
  unfold l1Dist at hl1
  have h_coord := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (phi s i - phi s' i))).mp hl1
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp (h_coord i (Finset.mem_univ i)))

end DeepBisimulationControl
