-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Proj.kE_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:44:17.434614+00:00
-- url     : https://prove2.me/submissions/a321713c-84db-4f25-9b12-e1e29f343b24

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
import Definitions.hex_ba.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecondUnitaryBlockOfPair
import Definitions.hex_fd.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RepKerP
import Definitions.hex_96.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjOpOf
import Theorems.hex_c4.hex_6b.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_kE
import Theorems.hex_d3.hex_39.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_inj
import Theorems.hex_47.hex_30.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Proj
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.Proj
theorem _root_.solution (hK : KIso) (a b a' b' : unitaryGroup (Fin n) ℂ) :
    kE hK a b * kE hK a' b' = kE hK (a * a') (b * b') := by
  apply mR_inj
  rw [mR_mul, mR_kE, mR_kE, mR_kE, (hK n).2.1]
  rfl
end PositivityTheory.Rg.Sw.AbsSt.Proj
