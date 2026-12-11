-- Prove2me | solution 1 for NevoPeevaHallEngine.local_hallDefect_submodular
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:59:33.807635+00:00
-- url     : https://prove2.me/submissions/1db1518c-5b59-424a-a059-6a99922aa89f

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_8c.hex_d7.Thm_NevoPeevaHallEngine_finSum_eq_of_pointwise
import Theorems.hex_73.hex_d9.Thm_NevoPeevaHallEngine_hallDefect_indep_meet_join_le
import Theorems.hex_36.hex_f9.Thm_NevoPeevaHallEngine_neighbor_eq_false_iff
import Theorems.hex_e3.hex_12.Thm_NevoPeevaHallEngine_neighbor_eq_true_iff

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (a : Fin n → Nat)
    (z X Y : Fin n → Bool) (hz : IsIndep G z) (hXz : SubSet X z) (hYz : SubSet Y z) :
    hallDefect G a (setUnion X Y) + hallDefect G a (indepMeet X Y) ≤
      hallDefect G a X + hallDefect G a Y := by
  have hX : IsIndep G X := fun u v hu hv => hz u v (hXz u hu) (hXz v hv)
  have hY : IsIndep G Y := fun u v hu hv => hz u v (hYz u hu) (hYz v hv)
  have hjoin_eq_union : ∀ v : Fin n, indepJoin G X Y v = setUnion X Y v := by
    intro v
    unfold indepJoin setUnion
    cases hXv : X v with
    | true =>
        have hNY : neighbor G Y v = false := by
          rw [neighbor_eq_false_iff]; intro u huY
          exact hz u v (hYz u huY) (hXz v hXv)
        simp [hNY]
    | false =>
        cases hYv : Y v with
        | true =>
            have hNX : neighbor G X v = false := by
              rw [neighbor_eq_false_iff]; intro u huX
              exact hz u v (hXz u huX) (hYz v hYv)
            simp [hNX]
        | false => simp
  have hdef_eq : hallDefect G a (setUnion X Y) = hallDefect G a (indepJoin G X Y) := by
    unfold hallDefect
    apply finSum_eq_of_pointwise
    intro v
    unfold hallContrib
    have hnb : neighbor G (setUnion X Y) v = neighbor G (indepJoin G X Y) v := by
      cases h1 : neighbor G (setUnion X Y) v with
      | true =>
          obtain ⟨u, hu, ha⟩ := (neighbor_eq_true_iff G _ v).mp h1
          rw [← hjoin_eq_union u] at hu
          exact ((neighbor_eq_true_iff G _ v).mpr ⟨u, hu, ha⟩).symm
      | false =>
          symm; rw [neighbor_eq_false_iff]; intro u hu
          rw [hjoin_eq_union u] at hu
          exact (neighbor_eq_false_iff G _ v).mp h1 u hu
    rw [hnb, hjoin_eq_union v]
  rw [hdef_eq]
  have hl2 := hallDefect_indep_meet_join_le G a X Y hX hY
  omega
