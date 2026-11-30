-- Prove2me | solution 1 for LateralTheory.DivDb.EnvStab_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:57:10.280917+00:00
-- url     : https://prove2.me/submissions/9e7aafef-172e-4fb3-a956-e656beaf569d

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_c8.hex_75.Def_Development_EtaleCohomology_DivisorCycles_CoeMulInv
import Theorems.hex_6f.hex_74.Thm_P2M_LateralTheory_DivDb_EnvStab__normd_0e4840d29ff6
import Theorems.hex_d9.hex_cf.Thm_P2M_LateralTheory_DivDb_EnvStab__keeps_307712376ba1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb
namespace LateralTheory.DivDb
theorem _root_.solution (hC : Chain) : EnvStab := fun _ _ _ _ _ ρ =>
  ⟨EnvStab₂.normd hC ρ, EnvStab₂.keeps hC ρ⟩
end LateralTheory.DivDb
