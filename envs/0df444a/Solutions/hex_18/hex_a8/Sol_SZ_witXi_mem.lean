-- Prove2me | solution 1 for SZ.witXi_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T02:31:30.549257+00:00
-- url     : https://prove2.me/submissions/d3b51e47-a5f1-4a86-b981-97d749ca1eef

import Definitions.hex_87.hex_e1.Def_SZ_Defs
import Definitions.hex_49.hex_5a.Def_SZ_CoverGame
import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Theorems.hex_7c.hex_28.Thm_SZ_witX_mem

set_option autoImplicit false
open SZ
namespace SZ
theorem _root_.solution : 4 / 3 ≤ witXi ∧ witXi ≤ 5 / 3 := by
  obtain ⟨h0, h1⟩ := witX_mem
  constructor <;> · rw [witXi]; linarith
end SZ
