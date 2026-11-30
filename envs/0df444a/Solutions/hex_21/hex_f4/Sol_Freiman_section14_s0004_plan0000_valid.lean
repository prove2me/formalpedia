-- Prove2me | solution 1 for Freiman.section14_s0004_plan0000_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T03:16:39.577256+00:00
-- url     : https://prove2.me/submissions/40c010b6-47de-4b3e-b9b1-aeeb53f68570

import Theorems.hex_40.hex_3e.Thm_Freiman_section14_s0004_plan0000_metadata
import Theorems.hex_50.hex_2d.Thm_Freiman_section14_s0004_plan0000_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 4).plans.drop 0).take 1, section14PlanValid section14Catalog (section14State section14Catalog 4) p := by
  have hs : ((section14State section14Catalog 4).plans.drop 0).take 1 = [((section14State section14Catalog 4).plans[0]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0004_plan0000_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0004_plan0000_specs_all⟩

#print axioms solution
