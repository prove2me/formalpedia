-- Prove2me | solution 1 for Freiman.trunk_all_bindings
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-09T15:29:02.241631+00:00
-- url     : https://prove2.me/submissions/ad7194f7-af05-4b2d-9e76-e2c751fa3f4d

import Definitions.hex_de.hex_e2.Def_Freiman_trunkGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Theorems.hex_18.hex_86.Thm_Freiman_trunk_state_00_bound
import Theorems.hex_0c.hex_95.Thm_Freiman_trunk_state_01_bound
import Theorems.hex_b7.hex_04.Thm_Freiman_trunk_state_02_bound
import Theorems.hex_6f.hex_8c.Thm_Freiman_trunk_state_03_bound
import Theorems.hex_6d.hex_eb.Thm_Freiman_trunk_state_04_bound
import Theorems.hex_ba.hex_48.Thm_Freiman_trunk_state_05_bound
import Theorems.hex_75.hex_bf.Thm_Freiman_trunk_state_06_bound
import Theorems.hex_c3.hex_de.Thm_Freiman_trunk_state_07_bound
import Theorems.hex_16.hex_62.Thm_Freiman_trunk_state_08_bound
import Theorems.hex_d3.hex_7a.Thm_Freiman_trunk_state_09_bound
import Theorems.hex_b8.hex_44.Thm_Freiman_trunk_state_10_bound
import Theorems.hex_ff.hex_0e.Thm_Freiman_trunk_state_11_bound
import Theorems.hex_db.hex_ac.Thm_Freiman_trunk_state_12_bound
import Theorems.hex_84.hex_83.Thm_Freiman_trunk_state_13_bound
import Theorems.hex_9d.hex_df.Thm_Freiman_trunk_state_14_bound
import Theorems.hex_09.hex_18.Thm_Freiman_trunk_state_15_bound

open Freiman

theorem solution :
    trunkAllBindings trunkCatalog := by
  intro k
  fin_cases k
  · exact trunk_state_00_bound
  · exact trunk_state_01_bound
  · exact trunk_state_02_bound
  · exact trunk_state_03_bound
  · exact trunk_state_04_bound
  · exact trunk_state_05_bound
  · exact trunk_state_06_bound
  · exact trunk_state_07_bound
  · exact trunk_state_08_bound
  · exact trunk_state_09_bound
  · exact trunk_state_10_bound
  · exact trunk_state_11_bound
  · exact trunk_state_12_bound
  · exact trunk_state_13_bound
  · exact trunk_state_14_bound
  · exact trunk_state_15_bound

