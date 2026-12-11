-- Prove2me | solution 1 for Helfgott.sum_arcs_le_integral_majorArcs_book_v5
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-11T02:29:39.435889+00:00
-- url     : https://prove2.me/submissions/a93abb60-bf05-43b0-8a47-106c43e7d6a2

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
import Definitions.hex_5a.hex_2f.Def_Helfgott_ArcsLib2_v4
open MeasureTheory Set
open TernaryGoldbach (e expTsum)
open TernaryGoldbach.Helfgott (etaPlus S)
open scoped BigOperators Classical ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MajorArcs
noncomputable def cP_book_v4 (x : ℝ) (n : ℕ) : ℂ := ((Λ n * etaPlus (n / x) : ℝ) : ℂ)
end TernaryGoldbach.MajorArcs

namespace Helfgott

theorem e_nat_book_v4 (n : ℕ) : TernaryGoldbach.e n = 1 := by
  unfold TernaryGoldbach.e
  have h := Complex.exp_int_mul_two_pi_mul_I (n : ℤ)
  convert h using 1 <;> push_cast <;> ring

theorem expTsum_periodic_book_v4 (a : ℕ → ℂ) : Function.Periodic (expTsum a) 1 := by
  intro α
  unfold expTsum
  refine tsum_congr fun n => ?_
  rw [mul_add, mul_one, TernaryGoldbach.e_add]
  rw [e_nat_book_v4 n, mul_one]

theorem continuous_norm_sq_S_book_v4 {x : ℝ} (hx : 0 < x) :
    Continuous fun y => ‖S etaPlus x y‖ ^ 2 := by
  have hcP : Summable fun n => ‖TernaryGoldbach.MajorArcs.cP_book_v4 x n‖ := by
    dsimp [TernaryGoldbach.MajorArcs.cP_book_v4]
    simpa using (TernaryGoldbach.Helfgott.summable_etaPlus hx)
  have hS : S etaPlus x = expTsum (TernaryGoldbach.MajorArcs.cP_book_v4 x) := by
    funext y
    rfl
  rw [hS]
  exact (TernaryGoldbach.continuous_expTsum hcP).norm.pow 2

end Helfgott

theorem solution {x : ℝ} (hx : (49 : ℝ) * 10 ^ 25 ≤ x) :
    (∑ q ∈ Helfgott.Qset (150000 : ℝ), ∑ b ∈ Helfgott.Bset q,
        ∫ y in Helfgott.arc 8 150000 x q b,
          ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y‖ ^ 2) ≤
      ∫ alpha in Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x,
        ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x alpha‖ ^ 2 := by
  have hx0 : 0 < x := by positivity
  set g : ℝ → ℝ := fun α =>
    ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x α‖ ^ 2 with hg
  have hgc : Continuous g := by
    dsimp [g]
    exact Helfgott.continuous_norm_sq_S_book_v4 hx0
  have hper : Function.Periodic g 1 := by
    intro α
    dsimp [g]
    change ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x (α + 1)‖ ^ 2 =
      ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x α‖ ^ 2
    have hS : TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x =
        expTsum (TernaryGoldbach.MajorArcs.cP_book_v4 x) := by funext y; rfl
    rw [hS]
    rw [Helfgott.expTsum_periodic_book_v4]
  have hg0 : ∀ α, 0 ≤ g α := fun α => by dsimp [g]; positivity
  have hQx : (8 : ℝ) * (150000 : ℝ) ^ 2 ≤ x / 2 := by norm_num at hx ⊢; linarith
  have hw : (8 : ℝ) * 150000 ≤ x := by nlinarith [hQx]
  exact TernaryGoldbach.MinorArcs.sum_arcs_le_integral_majorArcs hgc hper hg0 hx0
    (δ₀ := 8) (Q := 150000) (by norm_num) (by norm_num) hQx hw
