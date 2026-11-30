-- Prove2me | solution 1 for Freiman.section14_state_31_2_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-20T03:28:59.872949+00:00
-- url     : https://prove2.me/submissions/6d1a1ba9-90e2-4cc3-b54b-17e16bd9cd7d

import Theorems.hex_66.hex_09.Thm_Freiman_section14_pairWitnesses_all
import Theorems.hex_dd.hex_cd.Thm_Freiman_section14_s0014_metadata
import Theorems.hex_4a.hex_b9.Thm_Freiman_section14_s0014_plans_all
import Theorems.hex_19.hex_5f.Thm_Freiman_section14_s0014_records_all
import Theorems.hex_2d.hex_1b.Thm_Freiman_section14_s0014_coverage_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : section14StateValid section14Catalog 14 := by
  rcases Freiman.section14_s0014_metadata with ⟨hrect,hr,hs,hparents⟩
  refine ⟨hrect,hr,hs,hparents,Freiman.section14_s0014_plans_all,?_,Freiman.section14_s0014_coverage_all⟩
  intro r hmem hstate
  apply Freiman.section14_s0014_records_all Freiman.section14_pairWitnesses_all r
  exact List.mem_filter.mpr ⟨hmem, by simp [hstate]⟩

#print axioms solution
