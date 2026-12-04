-- Prove2me | solution 1 for GlobalTheory.PsCo.Pcd.stFamBlow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:42:08.498365+00:00
-- url     : https://prove2.me/submissions/7d994dd8-5ec9-4c4e-a3a4-f668278d276e

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_9c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivScale
import Theorems.hex_53.hex_fa.Thm_GlobalTheory_PsCo_PcdSFB_stBlow
import Theorems.hex_e0.hex_d2.Thm_GlobalTheory_PsCo_PcdSFB_stFamBlow_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pcd
namespace GlobalTheory.PsCo.Pcd
theorem _root_.solution : GlobalTheory.PsCo.Pc3.StFamBlow :=
  GlobalTheory.PsCo.PcdSFB.stFamBlow_of GlobalTheory.PsCo.PcdSFB.stBlow
end GlobalTheory.PsCo.Pcd
