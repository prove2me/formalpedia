-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:41:39.818879+00:00
-- url     : https://prove2.me/submissions/b8cdb041-7cab-4c50-9ce7-e8e514906fea

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution :
    (∀ r c : Fin 16, cliffordD5L0 r c = ⟨d5L0Int r c, 0⟩) ∧
    (∀ r c : Fin 16, cliffordD5Gd r c = ⟨d5GdInt r c, 0⟩) ∧
    (∀ r c : Fin 16, d5L0Int c r = d5L0Int r c) := by
  decide
