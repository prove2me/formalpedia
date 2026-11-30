-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.Conv.continuous_kR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:02:56.151043+00:00
-- url     : https://prove2.me/submissions/30b28045-d0da-4374-8403-35870adfacc0

import Mathlib
import Definitions.hex_1a.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ConvPhi
import Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
import Definitions.hex_24.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_IsCompactKSet
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_34.hex_0a.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_mR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.Conv
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt.GRH
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.Sw.HSt.Conv
theorem _root_.solution : Continuous (fun k : KR n => mR (k : GR n)) := continuous_mR.comp continuous_subtype_val
end PositivityTheory.Rg.Sw.HSt.Conv
