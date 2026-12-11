-- Prove2me | solution 2 for NevoPeevaHallEngine.indepJoin_isIndep
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:57:26.332076+00:00
-- url     : https://prove2.me/submissions/38f6967b-0113-4eb9-89ac-d18a5913a614

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P
import Theorems.hex_36.hex_f9.Thm_NevoPeevaHallEngine_neighbor_eq_false_iff

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool)
    (hX : IsIndep G X) (hY : IsIndep G Y) : IsIndep G (indepJoin G X Y) := by
  intro u v hu hv
  simp only [indepJoin, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hu hv
  rcases hu with ⟨huX, huNY⟩ | ⟨huY, huNX⟩
  · rcases hv with ⟨hvX, _⟩ | ⟨hvY, _⟩
    · exact hX u v huX hvX
    · have := (neighbor_eq_false_iff G Y u).mp huNY v hvY
      rw [G.symm] at this; exact this
  · rcases hv with ⟨hvX, _⟩ | ⟨hvY, _⟩
    · have := (neighbor_eq_false_iff G X u).mp huNX v hvX
      rw [G.symm] at this; exact this
    · exact hY u v huY hvY
