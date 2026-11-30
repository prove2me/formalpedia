-- Prove2me | Definitions.hex_f1.hex_49.Def_NetworkEquilibriumCLS_LinearNash_DissK1YZa
-- name    : NetworkEquilibriumCLS_LinearNash_DissK1YZa
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:29:10.644202+00:00
-- url     : https://prove2.me/theorems/f149655f-8e96-4538-b762-f1af57baed1c
-- title:
--   Neighbourhoods of the first $y$/$z$ nodes of $G_C$
-- statement:
--   Explicit core neighbourhoods of the nodes $y^\kappa_0$, $z^\kappa_0$, $z^\kappa_1$ and $y^\kappa_1$ of the network $G_C$ (`dissNet D`) from the proof of Theorem 4.4.2 of Tscheuschner's dissertation, for both copies $\kappa\in\{0,1\}$.
--
--   Each neighbourhood is given as a fixed list of neighbours with relative weights from $\{2^2,2^3,2^4\}$, all multiplied by the scale $s_{34}$ of the edge family $E_3\cup E_4$. These lists are the starting point of the propagation argument of Lemmas 4.4.6-4.4.8 along the chain $y_0,z_1,y_1,z_2,\dots$.
--
--   **Formalization Note** Helper lemmas in namespace `K1C`, importing the definition library `DissK1Core`.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2, pp. 106-118 (Lemmas 4.4.3-4.4.8: neighbourhoods of the nodes of $G_C$)

import Definitions.hex_1c.hex_cd.Def_NetworkEquilibriumCLS_LinearNash_DissK1Core
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss
namespace K1C
set_option maxHeartbeats 8000000 in
theorem nb_Y0 (D : NorCkt) (hW : D.WF) (κ : ℕ)  (hκ : κ < 2) :
    (dissNet D).coreNbr (vy D κ 0) = ([(vz D κ 1, 2 ^ 4), (0, 2 ^ 2), (vz D κ 0, 2 ^ 2), (vd κ, 2 ^ 3)] : List (ℕ × ℕ)).map (fun (p : ℕ × ℕ) => (p.1, s34 D * p.2)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rw [coreNbr_YZ D hW κ _ hκ (by unfold inYZ; simp only [vy, vz]; omega)]
  rw [range_fm_window D.N (0) 0 _ (by omega) (by
    intro t ht ho
    apply cf_nil
    intro e he
    simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)]
  congr 1
  try simp only [List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  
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
theorem nb_Z0 (D : NorCkt) (hW : D.WF) (κ : ℕ)  (hκ : κ < 2) :
    (dissNet D).coreNbr (vz D κ 0) = ([(vy D κ 0, 2 ^ 2), (1, 1), (1, 1), (vd (1 - κ), 2)] : List (ℕ × ℕ)).map (fun (p : ℕ × ℕ) => (p.1, s34 D * p.2)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rw [coreNbr_YZ D hW κ _ hκ (by unfold inYZ; simp only [vy, vz]; omega)]
  rw [range_fm_window D.N (0) 0 _ (by omega) (by
    intro t ht ho
    apply cf_nil
    intro e he
    simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)]
  congr 1
  try simp only [List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  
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
theorem nb_Z1 (D : NorCkt) (hW : D.WF) (κ : ℕ)  (hκ : κ < 2) :
    (dissNet D).coreNbr (vz D κ 1) = ([(vy D κ 1, 2 ^ 5), (1, 2 ^ 4), (vy D κ 0, 2 ^ 4)] : List (ℕ × ℕ)).map (fun (p : ℕ × ℕ) => (p.1, s34 D * p.2)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rw [coreNbr_YZ D hW κ _ hκ (by unfold inYZ; simp only [vy, vz]; omega)]
  rw [range_fm_window D.N (0) 0 _ (by omega) (by
    intro t ht ho
    apply cf_nil
    intro e he
    simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)]
  congr 1
  try simp only [List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  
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
theorem nb_Y1 (D : NorCkt) (hW : D.WF) (κ : ℕ) (hN1 : 1 ≤ D.N) (hκ : κ < 2) :
    (dissNet D).coreNbr (vy D κ 1) = ([(0, 2 ^ 5), (vz D κ 1, 2 ^ 5)] ++ [(vz D κ (2 * (0 + 1)), 2 ^ (4 * (0 + 1) + 2))] : List (ℕ × ℕ)).map (fun (p : ℕ × ℕ) => (p.1, s34 D * p.2)) := by
  have hN : 2 * D.m + 3 * D.n ≤ D.N := hW.1
  rw [coreNbr_YZ D hW κ _ hκ (by unfold inYZ; simp only [vy, vz]; omega)]
  rw [range_fm_window D.N (0) 1 _ (by omega) (by
    intro t ht ho
    apply cf_nil
    intro e he
    simp only [e4, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl <;> rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vy, vz, vg, vd, base, blkSize] <;> omega)]
  congr 1
  try simp only [List.range', List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append]
  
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


