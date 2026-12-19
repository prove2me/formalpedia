-- Prove2me | solution 1 for InventoryExperimentBias.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:55:27.147621+00:00
-- url     : https://prove2.me/submissions/cb163252-d1ee-4f87-b745-ea2589e1ba49

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

open InventoryExperimentBias MeasureTheory Filter Topology

universe u

private lemma total_pos {N T : ℕ} (M : System N T) (n : Fin N) : 0 < M.totalMargin n :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr (M.price_gt_cost n)) (M.holdingCost_nonneg n)

theorem solution {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S) :
    ∃ threshold : Fin T → ℝ, ∃ common : ℝ,
      (∀ t, threshold t < 0) ∧ IsCommonLower threshold common ∧ common < 0 ∧
      ∀ t Delta, common < Delta → Delta ≤ 0 → StructuralCase S Delta t := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  let b (p : Fin T × Fin N) := 2 * M.inverseTotalMargin p.2 * S.multiplierAt 0 p.1 -
    2 * M.criticalRatio p.2
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  have hneg : b p < 0 := by
    have hm : S.multiplierAt 0 p.1 < M.margin p.2 := hA2 _ _
    have hi := inv_pos.mpr (total_pos M p.2)
    simp only [b, System.inverseTotalMargin, System.criticalRatio, div_eq_mul_inv]
    linarith only [mul_lt_mul_of_pos_right hm hi]
  refine ⟨fun _ => b p, b p, fun _ => hneg, ⟨fun _ => le_rfl, ⟨⟨0,hT⟩, rfl⟩⟩, hneg, ?_⟩
  intro t x hx hx0
  rcases (S.multiplierAt_nonneg x t).eq_or_lt with hz|hz
  · exact Or.inl ⟨hz.symm, S.stockAt_capacity _ _⟩
  have hle : S.multiplierAt x t ≤ S.multiplierAt 0 t := by
    by_contra! h
    have hc := (mul_eq_zero.mp (S.stockAt_complementary x t)).resolve_left hz.ne'
    have hlt : (∑ n, S.stockAt x n t) < ∑ n, S.stockAt 0 n t := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro n _
      rw [S.stockAt_affine, S.stockAt_affine]
      apply add_lt_add_right
      apply mul_lt_mul_of_pos_left _ (S.uniform.range_pos n t)
      have hi : 0 < M.inverseTotalMargin n := inv_pos.mpr (total_pos M n)
      linarith only [hx0, mul_lt_mul_of_pos_left h hi]
    linarith only [hc, hlt, S.stockAt_capacity 0 t]
  refine Or.inr ⟨hz, fun n => hle.trans_lt (hA2 t n), ?_⟩
  intro n
  have hb := (hp (t,n) (Finset.mem_univ _)).trans_lt hx
  change 2 * M.inverseTotalMargin n * S.multiplierAt 0 t - 2 * M.criticalRatio n < x at hb
  have hi : 0 < M.inverseTotalMargin n := inv_pos.mpr (total_pos M n)
  rw [S.stockAt_affine]
  have hstep : -1 < x + 2 * M.criticalRatio n - 1 -
      2 * M.inverseTotalMargin n * S.multiplierAt x t := by
    linarith only [hb, mul_le_mul_of_nonneg_left hle hi.le]
  linarith only [mul_lt_mul_of_pos_left hstep (S.uniform.range_pos n t)]
