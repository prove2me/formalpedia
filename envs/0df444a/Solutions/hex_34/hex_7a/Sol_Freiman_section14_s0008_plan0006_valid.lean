-- Prove2me | solution 1 for Freiman.section14_s0008_plan0006_valid
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-09-19T08:23:39.718033+00:00
-- url     : https://prove2.me/submissions/4f822d4a-e399-4c20-92f5-bea8437b7520

import Theorems.hex_ba.hex_5e.Thm_Freiman_section14_s0008_plan0006_metadata
import Theorems.hex_e3.hex_d9.Thm_Freiman_section14_s0008_plan0006_specs_all
import Definitions.hex_91.hex_55.Def_Freiman_section14Data

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.all false
open Freiman
theorem _root_.solution : ∀ p ∈ ((section14State section14Catalog 8).plans.drop 6).take 1, section14PlanValid section14Catalog (section14State section14Catalog 8) p := by
  have hs : ((section14State section14Catalog 8).plans.drop 6).take 1 = [((section14State section14Catalog 8).plans[6]?.getD (⟨0,0,[],false,[]⟩ : Section14Plan))] := by rfl
  rw [hs]
  intro pl hpl
  have he := List.mem_singleton.mp hpl
  subst pl
  rcases Freiman.section14_s0008_plan0006_metadata with ⟨h0,h1,h2,h3,h4,h5⟩
  exact ⟨h0,h1,h2,h3,h4,h5,Freiman.section14_s0008_plan0006_specs_all⟩

#print axioms solution
