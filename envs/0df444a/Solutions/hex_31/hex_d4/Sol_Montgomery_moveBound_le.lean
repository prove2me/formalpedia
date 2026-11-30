-- Prove2me | solution 1 for Montgomery.moveBound_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:31:49.680535+00:00
-- url     : https://prove2.me/submissions/a924fea5-3e8b-49e4-8278-badb03a25af2

module
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Theorems.hex_5c.hex_45.Thm_Montgomery_ind_nonneg
public import Theorems.hex_05.hex_5b.Thm_Montgomery_ind_pos


set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
namespace Montgomery
theorem _root_.solution {n : ℕ} {w : V} {zw : V → ℝ} {Ww K : Finset V} {Cmax : ℝ}
    (hC : n * ∑ u ∈ K with G.Adj w u, |zw u| + 2 * ∑ u ∈ G.neighborFinset w, |zw u| ≤ Cmax) :
    moveBound G part n w zw Ww K ≤ ind (w ∈ K) * (2 * n * Cmax / k G part univ) +
      ind ((K ∩ Ww).Nonempty) * (4 * n * Cmax / (#Ww * k G part univ)) := by
  have hC0 : 0 ≤ n * ∑ u ∈ K with G.Adj w u, |zw u| + 2 * ∑ u ∈ G.neighborFinset w, |zw u| :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => abs_nonneg _))
  have hCm : 0 ≤ Cmax := hC0.trans hC
  have t1 : 0 ≤ ind (w ∈ K) * (2 * n * Cmax / k G part univ) :=
    mul_nonneg (ind_nonneg _) (by positivity)
  have t2 : 0 ≤ ind ((K ∩ Ww).Nonempty) * (4 * n * Cmax / (#Ww * k G part univ)) :=
    mul_nonneg (ind_nonneg _) (by positivity)
  simp only [moveBound]
  split_ifs with h1 h2
  · rw [ind_pos h1, one_mul]
    refine le_trans ?_ (le_add_of_nonneg_right t2)
    gcongr
  · rw [ind_pos h2, one_mul]
    refine le_trans ?_ (le_add_of_nonneg_left t1)
    gcongr
  · exact add_nonneg t1 t2
end Montgomery
