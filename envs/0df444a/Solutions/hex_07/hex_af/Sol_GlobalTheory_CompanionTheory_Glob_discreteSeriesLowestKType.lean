-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Glob.discreteSeriesLowestKType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:50:53.526485+00:00
-- url     : https://prove2.me/submissions/908ee325-ed1d-492f-8ab4-e89ac091761d

import Mathlib
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesLowestKTypeOfClassification
import Definitions.hex_6d.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_SemilocalMultiplicity_LowKMultOneP
import Definitions.hex_bc.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DiscreteSeriesUpqUnique
import Definitions.hex_5f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DiscreteSeriesLowestKType
import Theorems.hex_5c.hex_ac.Thm_GlobalTheory_CompanionTheory_Front_discreteSeriesUpqUnique
import Theorems.hex_8e.hex_fb.Thm_GlobalTheory_CompanionTheory_TypeCount_LowK_lowKMultOne
import Theorems.hex_ad.hex_26.Thm_GlobalTheory_Published_discreteSeriesLowestKType_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Glob
namespace GlobalTheory.CompanionTheory.Glob
theorem _root_.solution : GlobalTheory.Published.DiscreteSeriesLowestKType :=
  GlobalTheory.Published.discreteSeriesLowestKType_iff.2
    ⟨GlobalTheory.CompanionTheory.TypeCount.LowK.lowKMultOne, GlobalTheory.CompanionTheory.Front.discreteSeriesUpqUnique⟩
end GlobalTheory.CompanionTheory.Glob
