-- Prove2me | Definitions.hex_98.hex_e8.Def_NetworkEquilibriumCLS_LinearNash_DissK1YZb
-- name    : NetworkEquilibriumCLS_LinearNash_DissK1YZb
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:29:18.584256+00:00
-- url     : https://prove2.me/theorems/98e8c873-7ff4-4d4d-8e93-2e00cbf19c98
-- title:
--   Neighbourhoods of the inner $y$/$z$ nodes of $G_C$
-- statement:
--   Explicit core neighbourhoods of the inner chain nodes $y^\kappa_{2i}$, $y^\kappa_{2i+1}$, $z^\kappa_{2i}$, $z^\kappa_{2i+1}$ ($1\le i\le N$, resp. $i+1\le N$ for $y_{2i+1}$) of the network $G_C$ (`dissNet D`) from the proof of Theorem 4.4.2 of Tscheuschner's dissertation, for both copies $\kappa\in\{0,1\}$.
--
--   Each neighbourhood is a fixed list of neighbours (the adjacent chain nodes, the reference nodes and the gate output read by the chain) with relative weights from $\{2^2,2^3,2^4\}$, multiplied by the scale $s_{34}$. They drive the propagation argument of Lemmas 4.4.6-4.4.8.
--
--   **Formalization Note** Helper lemmas in namespace `K1C`, importing the definition library `DissK1Core`.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2, pp. 106-118 (Lemmas 4.4.3-4.4.8: neighbourhoods of the nodes of $G_C$)

import Definitions.hex_1c.hex_cd.Def_NetworkEquilibriumCLS_LinearNash_DissK1Core
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss
namespace K1C
set_option maxHeartbeats 8000000 in
theorem nb_Yeven (D : NorCkt) (hW : D.WF) (κ : ℕ) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) (hκ : κ < 2) :
    (dissNet D).coreNbr (vy D κ (2 * i)) = ([] ++ [(vg D κ i 8, 2 ^ (12 * i)), (vz D κ (2 * i + 1), 2 ^ (4 * i + 4)), (0, 2 ^ (12 * i) + 2 ^ (4 * i + 3)), (vz D κ (2 * i), 2 ^ (4 * i + 3))] : List (ℕ × ℕ)).map (fun (p : ℕ × ℕ) => (p.1, s34 D * p.2)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rw [coreNbr_YZ D hW κ _ hκ (by unfold inYZ; simp only [vy, vz]; omega)]
  rw [range_fm_window D.N (i - 1) 1 _ (by omega) (by
    intro t ht ho
    apply cf_nil
    intro e he
    simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)]
  congr 1
  try simp only [List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  rw [show i - 1 + 1 = i by omega]
  simp only [e4b, e4]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  all_goals
    (try (simp only [List.filterMap_append]; congr 1)
     all_goals
      repeat (first
        | (rw [List.filterMap_cons_none]; swap; (apply cf_none <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega))
        | (rw [List.filterMap_cons_some]; swap; (apply cf_fst; first | rfl | (simp only [vy, vz, vg, vd, base, blkSize]; omega)))
        | (rw [List.filterMap_cons_some]; swap; (apply cf_snd <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)))
      try rw [List.filterMap_nil])
  all_goals rfl

set_option maxHeartbeats 8000000 in
theorem nb_Yodd (D : NorCkt) (hW : D.WF) (κ : ℕ) (i : ℕ) (hi : 1 ≤ i) (hiN : i + 1 ≤ D.N) (hκ : κ < 2) :
    (dissNet D).coreNbr (vy D κ (2 * i + 1)) = ([] ++ ([(0, 2 ^ (4 * i + 5)), (vz D κ (2 * i + 1), 2 ^ (4 * i + 5))] ++ [(vz D κ (2 * (i + 1)), 2 ^ (4 * (i + 1) + 2))]) : List (ℕ × ℕ)).map (fun (p : ℕ × ℕ) => (p.1, s34 D * p.2)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rw [coreNbr_YZ D hW κ _ hκ (by unfold inYZ; simp only [vy, vz]; omega)]
  rw [range_fm_window D.N (i - 1) 2 _ (by omega) (by
    intro t ht ho
    apply cf_nil
    intro e he
    simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)]
  congr 1
  try simp only [List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  rw [show i - 1 + 1 = i by omega]
  simp only [e4b, e4]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  all_goals
    (try (simp only [List.filterMap_append]; congr 1)
     all_goals
      repeat (first
        | (rw [List.filterMap_cons_none]; swap; (apply cf_none <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega))
        | (rw [List.filterMap_cons_some]; swap; (apply cf_fst; first | rfl | (simp only [vy, vz, vg, vd, base, blkSize]; omega)))
        | (rw [List.filterMap_cons_some]; swap; (apply cf_snd <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)))
      try rw [List.filterMap_nil])
  all_goals rfl

set_option maxHeartbeats 8000000 in
theorem nb_Zeven (D : NorCkt) (hW : D.WF) (κ : ℕ) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) (hκ : κ < 2) :
    (dissNet D).coreNbr (vz D κ (2 * i)) = ([] ++ [(vg D κ i 7, 2 ^ (12 * i - 2)), (vy D κ (2 * i), 2 ^ (4 * i + 3)), (1, 2 ^ (12 * i - 2) + 2 ^ (4 * i + 2)), (vy D κ (2 * i - 1), 2 ^ (4 * i + 2))] : List (ℕ × ℕ)).map (fun (p : ℕ × ℕ) => (p.1, s34 D * p.2)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rw [coreNbr_YZ D hW κ _ hκ (by unfold inYZ; simp only [vy, vz]; omega)]
  rw [range_fm_window D.N (i - 1) 1 _ (by omega) (by
    intro t ht ho
    apply cf_nil
    intro e he
    simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)]
  congr 1
  try simp only [List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  rw [show i - 1 + 1 = i by omega]
  simp only [e4b, e4]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  all_goals
    (try (simp only [List.filterMap_append]; congr 1)
     all_goals
      repeat (first
        | (rw [List.filterMap_cons_none]; swap; (apply cf_none <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega))
        | (rw [List.filterMap_cons_some]; swap; (apply cf_fst; first | rfl | (simp only [vy, vz, vg, vd, base, blkSize]; omega)))
        | (rw [List.filterMap_cons_some]; swap; (apply cf_snd <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)))
      try rw [List.filterMap_nil])
  all_goals rfl

set_option maxHeartbeats 8000000 in
theorem nb_Zodd (D : NorCkt) (hW : D.WF) (κ : ℕ) (i : ℕ) (hi : 1 ≤ i) (hiN : i ≤ D.N) (hκ : κ < 2) :
    (dissNet D).coreNbr (vz D κ (2 * i + 1)) = ([] ++ [(vg D κ i 6, 2 ^ (12 * i + 6)), (vy D κ (2 * i + 1), 2 ^ (4 * i + 5)), (1, 2 ^ (12 * i + 6) + 2 ^ (4 * i + 4)), (vy D κ (2 * i), 2 ^ (4 * i + 4))] : List (ℕ × ℕ)).map (fun (p : ℕ × ℕ) => (p.1, s34 D * p.2)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rw [coreNbr_YZ D hW κ _ hκ (by unfold inYZ; simp only [vy, vz]; omega)]
  rw [range_fm_window D.N (i - 1) 1 _ (by omega) (by
    intro t ht ho
    apply cf_nil
    intro e he
    simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)]
  congr 1
  try simp only [List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  rw [show i - 1 + 1 = i by omega]
  simp only [e4b, e4]
  rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
  all_goals
    (try (simp only [List.filterMap_append]; congr 1)
     all_goals
      repeat (first
        | (rw [List.filterMap_cons_none]; swap; (apply cf_none <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega))
        | (rw [List.filterMap_cons_some]; swap; (apply cf_fst; first | rfl | (simp only [vy, vz, vg, vd, base, blkSize]; omega)))
        | (rw [List.filterMap_cons_some]; swap; (apply cf_snd <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)))
      try rw [List.filterMap_nil])
  all_goals rfl

end K1C


