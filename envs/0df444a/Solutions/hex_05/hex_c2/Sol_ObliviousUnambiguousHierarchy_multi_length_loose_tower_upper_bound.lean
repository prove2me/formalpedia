-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.multi_length_loose_tower_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:40:46.004097+00:00
-- url     : https://prove2.me/submissions/8fac24b6-35ce-44f2-afca-3ec08ebf8612

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E
import Theorems.hex_45.hex_05.Thm_ObliviousUnambiguousHierarchy_slotCount_le_N
import Theorems.hex_11.hex_0c.Thm_ObliviousUnambiguousHierarchy_slotCount_strict_mono

open ObliviousUnambiguousHierarchy

theorem solution (d h R : Nat)
    (S : Nat → Fin (d * (h + 1)) → Bool)
    (hmono : ∀ t, t < R → ∀ i, S t i = true → S (t + 1) i = true)
    (hnew : ∀ t, t < R → ∃ k, S t k = false ∧ S (t + 1) k = true) :
    R ≤ d * (h + 1) := by
  have hgrow : ∀ t, t ≤ R → t ≤ slotCount (d * (h + 1)) (S t) := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
        intro ht
        have htlt : t < R := Nat.lt_of_succ_le ht
        have h1 := ih (Nat.le_of_lt htlt)
        have h2 := slotCount_strict_mono (hmono t htlt) (hnew t htlt)
        omega
  exact Nat.le_trans (hgrow R (Nat.le_refl R)) (slotCount_le_N (d * (h + 1)) (S R))
