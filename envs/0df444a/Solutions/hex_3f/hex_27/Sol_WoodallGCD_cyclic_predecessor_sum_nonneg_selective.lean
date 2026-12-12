-- Prove2me | solution 1 for WoodallGCD.cyclic_predecessor_sum_nonneg_selective
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:54:28.680753+00:00
-- url     : https://prove2.me/submissions/2bc73b05-0ba3-49de-9990-6b79bd8d92d5

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_09.hex_c6.Thm_WoodallGCD_ite_eq_left_dec
import Theorems.hex_6a.hex_8b.Thm_WoodallGCD_ite_eq_right_dec
import Theorems.hex_91.hex_8d.Thm_WoodallGCD_predecessor_dominance
import Theorems.hex_b2.hex_74.Thm_WoodallGCD_sumFin_add
import Theorems.hex_b6.hex_02.Thm_WoodallGCD_sumFin_congr
import Theorems.hex_c6.hex_a4.Thm_WoodallGCD_sumFin_nonneg
import Theorems.hex_1c.hex_66.Thm_WoodallGCD_sumFin_pred_eq

open WoodallGCD

theorem solution (τ : Nat) (hτ : τ ≥ 3) (t : Nat → Int)
    (hrec : ∀ i, i < τ →
      t i ≥ 0 ∨ ((τ - 1 : Nat) : Int) * t i + t ((i + τ - 1) % τ) ≥ -((τ - 2 : Nat) : Int)) :
    sumFin τ t ≥ 0 := by
  have hsum_split : sumFin τ t =
      sumFin τ (fun i => negPart (t i)) + sumFin τ (fun i => posPart (t i)) := by
    rw [← sumFin_add]
    apply sumFin_congr
    intro i _
    unfold negPart posPart
    cases (inferInstance : Decidable (t i < 0)) with
    | isTrue h => rw [ite_eq_left_dec h, ite_eq_left_dec h]; omega
    | isFalse h => rw [ite_eq_right_dec h, ite_eq_right_dec h]; omega
  have hshift : sumFin τ (fun i => posPart (t i)) =
                sumFin τ (fun i => posPart (t ((i + τ - 1) % τ))) :=
    (sumFin_pred_eq τ (by omega) (fun i => posPart (t i))).symm
  rw [hsum_split, hshift, ← sumFin_add]
  apply sumFin_nonneg
  intro i hi
  unfold negPart posPart
  cases (inferInstance : Decidable (t i < 0)) with
  | isTrue hneg =>
    rw [ite_eq_left_dec hneg]
    rcases hrec i hi with hge0 | hbound
    · omega
    · have hdom := predecessor_dominance τ hτ (t i) (t ((i + τ - 1) % τ)) hbound (by omega)
      have hp : ¬ (t ((i + τ - 1) % τ) < 0) := by omega
      rw [ite_eq_right_dec hp]
      omega
  | isFalse hneg =>
    rw [ite_eq_right_dec hneg]
    cases (inferInstance : Decidable (t ((i + τ - 1) % τ) < 0)) with
    | isTrue hp => rw [ite_eq_left_dec hp]; omega
    | isFalse hp => rw [ite_eq_right_dec hp]; omega
