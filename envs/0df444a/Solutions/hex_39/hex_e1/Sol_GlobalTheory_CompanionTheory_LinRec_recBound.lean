-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LinRec.recBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:17:25.314334+00:00
-- url     : https://prove2.me/submissions/1af21ed6-158b-4892-8024-bdb964355e73

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_f3.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundOfNatDegree
import Theorems.hex_46.hex_0c.Thm_GlobalTheory_CompanionTheory_LinRec_aeval_shift
import Theorems.hex_f1.hex_5f.Thm_GlobalTheory_CompanionTheory_LinRec_bound_of_natDegree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRec
namespace GlobalTheory.CompanionTheory.LinRec
theorem _root_.solution : PositivityTheory.Rg.Rs.An.RecBound := by
  intro p κ hp hr
  obtain ⟨C, hC, h⟩ := bound_of_natDegree _ p κ hp rfl hr
  refine ⟨C, hC, fun u M hu hM hM0 i => h u M ?_ hM hM0 i⟩
  funext i
  rw [aeval_shift]
  exact hu i
end GlobalTheory.CompanionTheory.LinRec
