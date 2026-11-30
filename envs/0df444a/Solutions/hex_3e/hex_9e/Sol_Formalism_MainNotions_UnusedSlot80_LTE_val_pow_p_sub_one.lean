-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LTE.val_pow_p_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:34:08.792477+00:00
-- url     : https://prove2.me/submissions/daccf180-1818-4671-bc3d-bcabedcf5477

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
import Theorems.hex_d3.hex_e5.Thm_Formalism_MainNotions_UnusedSlot80_LTE_natCast_nonneg
import Theorems.hex_d2.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_LTE_geom_nonneg
import Theorems.hex_fe.hex_26.Thm_Formalism_MainNotions_UnusedSlot80_LTE_v_x_zero
import Theorems.hex_c7.hex_0e.Thm_Formalism_MainNotions_UnusedSlot80_LTE_geom_expand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
private theorem withTop_zero_lt_one : (0 : WithTop ℚ) < 1 := by
  exact_mod_cast (zero_lt_one : (0 : ℚ) < 1)
private theorem v_finset_sum_nonneg_of_forall {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, 0 ≤ v (f i)) : 0 ≤ v (∑ i ∈ s, f i) :=
  Finset.sum_induction f (fun y => 0 ≤ v y)
    (fun a b ha hb => le_trans (le_min ha hb) (v.map_add a b))
    (by rw [AddValuation.map_zero]; exact le_top) h
private theorem v_add_eq_left_of_v_lt {a b : K} (h : v a < v b) : v (a + b) = v a := by
  apply le_antisymm
  · have h1 := v.map_add (a + b) (-b)
    rw [AddValuation.map_neg, add_neg_cancel_right] at h1
    rcases min_le_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 h)
  · exact le_trans (le_min le_rfl h.le) (v.map_add a b)
private theorem withTop_one_lt_one_add_one : (1 : WithTop ℚ) < 1 + 1 := by
  exact_mod_cast (by norm_num : (1 : ℚ) < 1 + 1)
private theorem one_le_v_natCast_of_dvd {p : ℕ} (hv : v (p : K) = 1) {n : ℕ} (h : p ∣ n) :
    1 ≤ v (n : K) := by
  obtain ⟨c, rfl⟩ := h
  rw [Nat.cast_mul, AddValuation.map_mul, hv]
  exact le_add_of_nonneg_right (natCast_nonneg v c)
end Formalism.MainNotions.UnusedSlot80.LTE
end

set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
namespace Formalism.MainNotions.UnusedSlot80.LTE
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hv : v (p : K) = 1) {x : K}
    (hy : 1 ≤ v (x - 1)) : v (x ^ p - 1) = v (x - 1) + 1 := by
  have hx : 0 ≤ v x := (v_x_zero v (lt_of_lt_of_le withTop_zero_lt_one hy)).ge
  have hid : ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, x ^ i =
      (∑ j ∈ Finset.range p, (j : K)) + (x - 1) *
        ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, ∑ l ∈ Finset.range i, x ^ l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => geom_expand x j)
  have hN : 1 ≤ v (∑ j ∈ Finset.range p, (j : K)) := by
    rw [show (∑ j ∈ Finset.range p, (j : K)) = ((∑ j ∈ Finset.range p, j : ℕ) : K) by
      rw [Nat.cast_sum]]
    apply one_le_v_natCast_of_dvd v hv
    have hd : p ∣ (∑ i ∈ Finset.range p, i) * 2 := by
      rw [Finset.sum_range_id_mul_two]
      exact dvd_mul_right p (p - 1)
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h) hp2
  have hT : 0 ≤ v (∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, ∑ l ∈ Finset.range i, x ^ l) :=
    v_finset_sum_nonneg_of_forall v _ _
      (fun j _ => v_finset_sum_nonneg_of_forall v _ _ (fun i _ => geom_nonneg v hx i))
  have hinner : 1 ≤ v ((∑ j ∈ Finset.range p, (j : K)) + (x - 1) *
      ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, ∑ l ∈ Finset.range i, x ^ l) := by
    refine le_trans (le_min hN ?_) (v.map_add _ _)
    rw [AddValuation.map_mul]
    exact le_trans hy (le_add_of_nonneg_right hT)
  have hlt : v (p : K) < v ((x - 1) * ((∑ j ∈ Finset.range p, (j : K)) + (x - 1) *
      ∑ j ∈ Finset.range p, ∑ i ∈ Finset.range j, ∑ l ∈ Finset.range i, x ^ l)) := by
    rw [hv, AddValuation.map_mul]
    exact lt_of_lt_of_le withTop_one_lt_one_add_one (add_le_add hy hinner)
  have hsum : v (∑ j ∈ Finset.range p, x ^ j) = 1 := by
    rw [geom_expand, hid, v_add_eq_left_of_v_lt v hlt, hv]
  rw [← geom_sum_mul x p, AddValuation.map_mul, hsum, add_comm]
end Formalism.MainNotions.UnusedSlot80.LTE
