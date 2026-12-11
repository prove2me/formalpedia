-- Prove2me | solution 1 for DiamondRigidity.gridLt_implies_sum_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:43:52.780517+00:00
-- url     : https://prove2.me/submissions/32658c85-c733-48cc-8a61-4b744b417ab8

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T
import Theorems.hex_3d.hex_60.Thm_DiamondRigidity_sumFin_lt_of_le_of_lt

open DiamondRigidity DiamondRigidity.Poset

theorem solution {n : Nat} {x y : GridPt n}
    (hlt : (gridPoset n).lt x y) : sumFin n x < sumFin n y := by
  have hle := hlt.1
  suffices h : ∃ i, x i < y i from sumFin_lt_of_le_of_lt hle h
  let rec findDiff : (k : Nat) → (hk : k ≤ n) →
      (∀ i : Fin n, i.val < k → x i = y i) ∨ (∃ i : Fin n, x i < y i)
    | 0, _ => Or.inl (fun _ h => absurd h (Nat.not_lt_zero _))
    | k + 1, hk =>
      match findDiff k (Nat.le_of_succ_le hk) with
      | Or.inr hex => Or.inr hex
      | Or.inl hall =>
        let idx : Fin n := ⟨k, hk⟩
        if heq : x idx = y idx then
          Or.inl fun i hi => by
            by_cases hik : i.val < k
            · exact hall i hik
            · have : i = idx := Fin.ext (by show i.val = k; omega)
              rw [this]; exact heq
        else
          Or.inr ⟨idx, Nat.lt_of_le_of_ne (hle idx) heq⟩
  match findDiff n (Nat.le_refl n) with
  | Or.inr hex => exact hex
  | Or.inl hall =>
    exfalso
    exact hlt.2 (funext fun i => hall i i.isLt)
