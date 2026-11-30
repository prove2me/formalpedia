-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Proj.continuous_kE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:15:09.213994+00:00
-- url     : https://prove2.me/submissions/75ff31d7-9ae8-434c-b612-03a86306a66d

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
import Definitions.hex_ba.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecondUnitaryBlockOfPair
import Definitions.hex_fd.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RepKerP
import Definitions.hex_96.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjOpOf
import Theorems.hex_c4.hex_6b.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_kE
import Theorems.hex_e7.hex_01.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_inv_kE
import Theorems.hex_15.hex_4f.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_continuous_kM
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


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
theorem _root_.solution (hK : KIso) (a : unitaryGroup (Fin n) ℂ) : Continuous (fun b : unitaryGroup (Fin n) ℂ => kE hK a b) := by
  refine continuous_induced_rng.2 ((Units.continuous_iff).2 ⟨?_, ?_⟩)
  · exact (continuous_kM.comp (continuous_const.prodMk continuous_subtype_val)).congr
      fun b => (mR_kE hK a b).symm
  · exact (continuous_kM.comp (continuous_const.prodMk
      (continuous_subtype_val.comp continuous_inv))).congr fun b => (mR_inv_kE hK a b).symm
end PositivityTheory.Rg.Sw.AbsSt.Proj
