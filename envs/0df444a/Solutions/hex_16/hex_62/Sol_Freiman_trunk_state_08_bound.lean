-- Prove2me | solution 1 for Freiman.trunk_state_08_bound
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:28:48.028302+00:00
-- url     : https://prove2.me/submissions/f45a6043-186a-473a-838b-1192a819fc1b

import Definitions.hex_de.hex_e2.Def_Freiman_trunkGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Theorems.hex_ed.hex_71.Thm_Freiman_trunk_join_bindings_08
import Theorems.hex_1e.hex_55.Thm_Freiman_trunk_bindings_08_000_100
import Theorems.hex_5f.hex_ba.Thm_Freiman_trunk_bindings_08_100_200
import Theorems.hex_dd.hex_18.Thm_Freiman_trunk_bindings_08_200_262
import Theorems.hex_66.hex_9c.Thm_Freiman_trunk_coverage_08

open Freiman

theorem solution :
    (∀ g ∈ (trunkCatalog.states 8).groups, trunkGroupValid trunkCatalog 8 g) ∧ trunkCoverage trunkCatalog 8 := by
  exact ⟨trunk_join_bindings_08 trunk_bindings_08_000_100 trunk_bindings_08_100_200 trunk_bindings_08_200_262,trunk_coverage_08⟩
