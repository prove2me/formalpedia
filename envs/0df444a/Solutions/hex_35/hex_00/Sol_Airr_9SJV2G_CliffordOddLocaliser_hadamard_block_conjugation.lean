-- Prove2me | solution 1 for Airr_9SJV2G.CliffordOddLocaliser.hadamard_block_conjugation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T09:38:47.53347+00:00
-- url     : https://prove2.me/submissions/72edc2d8-8529-4cf1-9821-5a7f924d7cc1

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem solution (m b k : Int) :
    ((m + b) + k) + (k + (-m + b)) = 2 * (b + k) ∧
    ((m + b) + k) - (k + (-m + b)) = 2 * m ∧
    ((m + b) - k) + (k - (-m + b)) = 2 * m ∧
    ((m + b) - k) - (k - (-m + b)) = 2 * (b - k) := by
  grind
