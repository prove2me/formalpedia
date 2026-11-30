-- Prove2me | solution 1 for Montgomery.cliqueBound_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:20.572089+00:00
-- url     : https://prove2.me/submissions/d570eea8-4739-471f-9c0d-39235dc7f428

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main

set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} (hk : (0 : ℝ) < k G part univ) (K K' : Finset V) :
    cliqueBound G part n K K' ≤
      (10 ^ 3 * n ^ 2 * r ^ 2 + 10 ^ 4 * n ^ 3 * r * (#(K' ∩ K) : ℝ) +
        10 ^ 4 * n ^ 4 * ((#(K' ∩ K)).choose 2 : ℝ)) / k G part univ := by
  have hm0 : (0 : ℝ) ≤ #(K' ∩ K) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ ((#(K' ∩ K)).choose 2 : ℝ) := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have t1 : (0 : ℝ) ≤ 10 ^ 3 * n ^ 2 * r ^ 2 := by positivity
  have t2 : (0 : ℝ) ≤ 10 ^ 4 * n ^ 3 * r * (#(K' ∩ K) : ℝ) := by positivity
  have t3 : (0 : ℝ) ≤ 10 ^ 4 * n ^ 4 * ((#(K' ∩ K)).choose 2 : ℝ) := by positivity
  unfold cliqueBound
  split_ifs with h0 h1
  · exact div_le_div_of_nonneg_right (by linarith) hk.le
  · apply div_le_div_of_nonneg_right _ hk.le
    rw [h1, Nat.choose_eq_zero_of_lt (by norm_num)]
    push_cast
    linarith
  · rw [div_le_div_iff₀ (by positivity) hk]
    have hm2 : (2 : ℝ) ≤ #(K' ∩ K) := by
      have : 2 ≤ #(K' ∩ K) := by omega
      exact_mod_cast this
    rw [Nat.cast_choose_two]
    have key : 10 ^ 4 * (n : ℝ) ^ 4 * (#(K' ∩ K) : ℝ) ^ 2 ≤
        4 * (10 ^ 3 * n ^ 2 * r ^ 2 + 10 ^ 4 * n ^ 3 * r * (#(K' ∩ K) : ℝ) +
          10 ^ 4 * n ^ 4 * ((#(K' ∩ K) : ℝ) * ((#(K' ∩ K) : ℝ) - 1) / 2)) := by
      nlinarith [mul_nonneg (pow_nonneg hn0 4) (mul_nonneg hm0 (by linarith : (0 : ℝ) ≤
        (#(K' ∩ K) : ℝ) - 2))]
    nlinarith [mul_le_mul_of_nonneg_right key hk.le]
end Montgomery
