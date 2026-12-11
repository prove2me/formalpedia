-- Prove2me | solution 1 for WeightedUnionClosed.l_level_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:40:49.55259+00:00
-- url     : https://prove2.me/submissions/f5516b24-3d7f-4948-b5a9-70e537ccb84c

import Definitions.hex_73.hex_32.Def_WeightedUnionClosedCore_9CASZE
import Theorems.hex_1a.hex_12.Thm_WeightedUnionClosed_totalWeight_le_len_mul_max

open WeightedUnionClosed

theorem solution (pairs : List (Nat × Nat)) (p q hitMax : Nat)
    (hhit : p * maxLevelMass pairs ≤ q * hitMax) :
    p * totalWeight 0 pairs ≤ pairs.length * (q * hitMax) := by
  have h1 : p * totalWeight 0 pairs ≤ p * (pairs.length * maxLevelMass pairs) :=
    Nat.mul_le_mul_left p (totalWeight_le_len_mul_max 0 pairs)
  have h2 : p * (pairs.length * maxLevelMass pairs) = pairs.length * (p * maxLevelMass pairs) := by
    rw [Nat.mul_left_comm]
  have h3 : pairs.length * (p * maxLevelMass pairs) ≤ pairs.length * (q * hitMax) :=
    Nat.mul_le_mul_left pairs.length hhit
  exact Nat.le_trans h1 (by rw [h2]; exact h3)
