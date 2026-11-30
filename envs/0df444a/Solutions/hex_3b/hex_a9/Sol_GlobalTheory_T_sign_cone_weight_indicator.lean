-- Prove2me | solution 1 for GlobalTheory.T.sign_cone_weight_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:25.094698+00:00
-- url     : https://prove2.me/submissions/4dd25c46-c995-4cd1-ad17-c22b93161e7c

import Mathlib
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicatorStatement
import Theorems.hex_95.hex_6e.Thm_GlobalTheory_CompanionTheory_ChainInd_gam_eq_indicator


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
theorem _root_.solution : ∀ m : ℕ, ∀ (y : (Fin m → SignType) → ℝ) a, PosFam y → gam y a = Set.indicator {a | ∀ e, sdot e a ≤ y e} 1 a := by
  first | exact @GlobalTheory.CompanionTheory.ChainInd.gam_eq_indicator | exact GlobalTheory.CompanionTheory.ChainInd.gam_eq_indicator | (intros; apply GlobalTheory.CompanionTheory.ChainInd.gam_eq_indicator <;> assumption)
end _root_.GlobalTheory.T
