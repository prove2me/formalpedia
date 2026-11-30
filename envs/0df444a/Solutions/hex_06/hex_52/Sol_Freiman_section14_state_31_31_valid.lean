-- Prove2me | solution 1 for Freiman.section14_state_31_31_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T01:24:38.078468+00:00
-- url     : https://prove2.me/submissions/f7eaa7d1-79bc-482b-a443-b86ba392e6a5

import Theorems.hex_66.hex_09.Thm_Freiman_section14_pairWitnesses_all
import Theorems.hex_c8.hex_c0.Thm_Freiman_section14_s0016_metadata
import Theorems.hex_28.hex_9e.Thm_Freiman_section14_s0016_plans_all
import Theorems.hex_e2.hex_05.Thm_Freiman_section14_s0016_records_all
import Theorems.hex_3a.hex_a2.Thm_Freiman_section14_s0016_coverage_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : section14StateValid section14Catalog 16 := by
  rcases Freiman.section14_s0016_metadata with ⟨hrect,hr,hs,hparents⟩
  refine ⟨hrect,hr,hs,hparents,Freiman.section14_s0016_plans_all,?_,Freiman.section14_s0016_coverage_all⟩
  intro r hmem hstate
  apply Freiman.section14_s0016_records_all Freiman.section14_pairWitnesses_all r
  exact List.mem_filter.mpr ⟨hmem, by simp [hstate]⟩

#print axioms solution
