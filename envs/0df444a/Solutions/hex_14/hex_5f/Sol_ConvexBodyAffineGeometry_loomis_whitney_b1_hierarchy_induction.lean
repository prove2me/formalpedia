-- Prove2me | solution 1 for ConvexBodyAffineGeometry.loomis_whitney_b1_hierarchy_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:51:51.179369+00:00
-- url     : https://prove2.me/submissions/46607303-a320-486b-a9bb-5c38bb97d106

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_6b.hex_a8.Thm_ConvexBodyAffineGeometry_fact_lt_pow
import Theorems.hex_15.hex_35.Thm_ConvexBodyAffineGeometry_fact_pos

open ConvexBodyAffineGeometry

theorem solution (k : Nat) (hk : 1 ≤ k) :
    (fact k) ^ (k + 1) < (fact (k + 1)) ^ k := by
  have hlt : fact k < (k + 1) ^ k := fact_lt_pow k hk
  have hpos : 0 < (fact k) ^ k := Nat.pow_pos (fact_pos k)
  have hmul : fact k * (fact k) ^ k < (k + 1) ^ k * (fact k) ^ k :=
    Nat.mul_lt_mul_of_pos_right hlt hpos
  have hlhs : (fact k) ^ (k + 1) = fact k * (fact k) ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have hrhs : (fact (k + 1)) ^ k = (k + 1) ^ k * (fact k) ^ k := by
    change ((k + 1) * fact k) ^ k = (k + 1) ^ k * (fact k) ^ k
    exact Nat.mul_pow (k + 1) (fact k) k
  omega
