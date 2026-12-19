-- Prove2me | solution 1 for ChoresWMMS.a2_paper_lp_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:23:41.980053+00:00
-- url     : https://prove2.me/submissions/8acefdb4-ccf3-484a-8cea-e0a97c3802cb

import Theorems.hex_95.hex_20.Thm_ChoresWMMS_lp_round_two
import Theorems.hex_d6.hex_63.Thm_ChoresWMMS_lp_solution_fractional

open ChoresWMMS Finset

theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m)) (hI : I.Valid)
    (α ε : ℝ) (hα : 1 ≤ α) (hε : 0 < ε) (μ : Fin n → ℝ)
    (hμ : ∀ i, μ i ≤ (1 + ε / (2 * α)) * WMMS I i)
    (x : Fin n → Fin m → ℝ) (hx0 : ∀ i j, 0 ≤ x i j)
    (hload : ∀ i, ∑ j, I.v i j * x i j ≤ α * μ i)
    (hcov : ∀ j, ∑ i ∈ univ.filter (fun i => I.v i j ≤ μ i), x i j = 1) :
    ∃ A : Fin m → Fin n, IsApproxWMMS I (2 * α + ε) A := by
  obtain ⟨X, helig, -, hcost⟩ := lp_solution_fractional I hI μ α x hx0 hload hcov
  obtain ⟨A, hA⟩ := lp_round_two I hI (fun i => α * μ i) X.f X.nonneg X.sum_one
    (fun i j hpos => by
      have h1 := helig i j hpos.ne'
      have h0 : 0 ≤ μ i := le_trans (hI.2 i j) h1
      nlinarith)
    (fun i => hcost i)
  refine ⟨A, fun i => le_trans (hA i) ?_⟩
  have hαpos : 0 < α := by linarith
  calc 2 * (α * μ i) ≤ 2 * (α * ((1 + ε / (2 * α)) * WMMS I i)) := by
        have := hμ i; nlinarith
    _ = (2 * α + ε) * WMMS I i := by field_simp
