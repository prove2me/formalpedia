-- Prove2me | solution 2 for NevoPeevaHallEngine.indepMeet_isIndep
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:57:15.028241+00:00
-- url     : https://prove2.me/submissions/e6153647-ee2a-4237-ac8d-583165d62d5e

import Definitions.hex_61.hex_fa.Def_NevoPeevaHallEngine_8Y9A8P

open NevoPeevaHallEngine

theorem solution {n : Nat} (G : SimpleGraph n) (X Y : Fin n → Bool)
    (hX : IsIndep G X) : IsIndep G (indepMeet X Y) := by
  intro u v hu hv
  simp only [indepMeet, Bool.and_eq_true] at hu hv
  exact hX u v hu.1 hv.1
