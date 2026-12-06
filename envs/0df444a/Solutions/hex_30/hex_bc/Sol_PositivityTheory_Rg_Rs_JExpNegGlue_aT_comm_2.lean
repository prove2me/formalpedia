-- Prove2me | solution 2 for PositivityTheory.Rg.Rs.JExpNegGlue.aT_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:23.313465+00:00
-- url     : https://prove2.me/submissions/3bc80548-b61c-466c-a561-10c523b4d71d

import Definitions.hex_a1.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_DecTranslate
import Definitions.hex_59.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExponentialGluing_ExpNegGlueHolds
import Theorems.hex_d3.hex_4d.Thm_PositivityTheory_Rg_Rs_JExpNegGlue_aInf_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JExpNegGlue
namespace PositivityTheory.Rg.Rs.JExpNegGlue
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N r : ℕ) (s t : ℝ) :
    aT E N r s * aT E N r t = aT E N r t * aT E N r s := by
  unfold aT
  rw [← map_mul, aInf_comm, map_mul]
end PositivityTheory.Rg.Rs.JExpNegGlue
