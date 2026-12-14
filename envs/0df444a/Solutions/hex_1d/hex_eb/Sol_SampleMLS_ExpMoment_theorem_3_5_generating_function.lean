-- Prove2me | solution 1 for SampleMLS.ExpMoment.theorem_3_5_generating_function
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:34.164193+00:00
-- url     : https://prove2.me/submissions/82a5524a-f2a8-4956-97d7-7b618c3d7a5b

import Mathlib
import Definitions.hex_2e.hex_50.Def_PDSEquiv_Machine
import Definitions.hex_23.hex_d9.Def_SampleMLS_ExpMoment_Model
import Definitions.hex_c3.hex_a4.Def_SampleMLS_ExpMoment_SetSystem
import Definitions.hex_f2.hex_9d.Def_SampleMLS_ExpMoment_MLS

set_option autoImplicit false

open SampleMLS.ExpMoment

theorem solution (U S : Finset ℕ) (hS : S ⊆ U) (gk : Finset ℕ → ℝ)
    (ψ Γ y : ℝ) (hy : 0 ≤ y) :
    W gk S y ≤ maxMoment gk U S * (1 + y) ^ U.card ∧
    ((1 + y) ^ U.card * (2 : ℝ) ^ (-(ψ * (U.card : ℝ))) / Γ ≤ W gk S y →
      Star gk U S ψ Γ) := by
  have hcard := Finset.card_le_card hS
  have hratio (t : ℕ) (ht : t ∈ Finset.range (S.card + 1)) :
      mu gk S t / (U.card.choose t : ℝ) ≤ maxMoment gk U S :=
    Finset.le_sup' (fun i => mu gk S i / (U.card.choose i : ℝ)) ht
  have hmax : 0 ≤ maxMoment gk U S := by
    refine le_trans ?_ (hratio 0 (by simp))
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    exact Finset.sum_nonneg fun X _ => Real.rpow_nonneg (by norm_num) _
  have hW : W gk S y ≤ maxMoment gk U S * (1 + y) ^ U.card := by
    rw [W, add_comm 1 y, add_pow, Finset.mul_sum]
    simp only [one_pow, mul_one]
    calc
      _ ≤ ∑ t ∈ Finset.range (S.card + 1),
          maxMoment gk U S * (y ^ t * (U.card.choose t : ℝ)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htS : t ≤ S.card := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
        have hc : 0 < (U.card.choose t : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (htS.trans hcard))
        rw [mul_comm (y ^ t), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp (hratio t ht)) (pow_nonneg hy t)
      _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hcard)) ?_
        exact fun t _ _ => mul_nonneg hmax (mul_nonneg (pow_nonneg hy t) (Nat.cast_nonneg _))
  refine ⟨hW, fun hlower => ?_⟩
  unfold SampleMLS.ExpMoment.Star
  apply le_of_mul_le_mul_left _ (show 0 < (1 + y) ^ U.card by positivity)
  rw [← mul_div_assoc, mul_comm _ (maxMoment gk U S)]
  exact hlower.trans hW
