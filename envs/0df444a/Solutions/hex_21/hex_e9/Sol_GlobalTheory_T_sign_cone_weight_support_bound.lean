-- Prove2me | solution 1 for GlobalTheory.T.sign_cone_weight_support_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:05:12.370479+00:00
-- url     : https://prove2.me/submissions/a8d3eb47-b215-46bd-93af-dd6e1af1fd40

import Mathlib
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_48.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBoundStatement
import Theorems.hex_f2.hex_0b.Thm_GlobalTheory_CompanionTheory_SignChain_gam_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ m : ℕ, ∀ (y : (Fin m → SignType) → ℝ) (M : ℝ) a, (∀ e, |y e| ≤ M) → gam y a ≠ 0 → ∀ i, |a i| ≤ 2 * M := by
  first | exact @GlobalTheory.CompanionTheory.SignChain.gam_support | exact GlobalTheory.CompanionTheory.SignChain.gam_support | (intros; apply GlobalTheory.CompanionTheory.SignChain.gam_support <;> assumption)
end _root_.GlobalTheory.T
