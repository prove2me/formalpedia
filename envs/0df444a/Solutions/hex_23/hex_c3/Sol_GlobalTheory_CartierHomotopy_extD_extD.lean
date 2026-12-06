-- Prove2me | solution 1 for GlobalTheory.CartierHomotopy.extD_extD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:39:03.887093+00:00
-- url     : https://prove2.me/submissions/0d0b24e8-a458-4510-9d90-68a4afd77777

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_49.hex_ab.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_EulerContractionCartanFormula
import Definitions.hex_ed.hex_c4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionPthPower
import Definitions.hex_b1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTopStatement
import Definitions.hex_97.hex_4f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_CartierProjectionProperties
import Theorems.hex_4c.hex_27.Thm_GlobalTheory_LogDR_extD_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.CartierHomotopy
variable {K : Type} [Field K]
namespace GlobalTheory.CartierHomotopy
theorem _root_.solution (η : abelian₂ K) : extD K (extD K η) = 0 := by
  rw [extD_apply, extD_apply]
  exact CechDR.dDR_dDR (x := η)
end GlobalTheory.CartierHomotopy
