-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotVan.isClosed_flagStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:05:40.891029+00:00
-- url     : https://prove2.me/submissions/a87f4cae-0407-48fa-abe7-bcd61f1b0d16

import Mathlib
import Definitions.hex_e9.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMulRightInvariantOfCenter
import Definitions.hex_06.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMemUniRad
import Theorems.hex_d3.hex_ae.Thm_GlobalTheory_CompanionTheory_QuotVan_isClosed_stab
import Theorems.hex_20.hex_68.Thm_GlobalTheory_Tw_PFlag_isClosed_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotVan
variable {n : ℕ} {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.CompanionTheory.QuotVan
theorem _root_.solution (A B : Submodule ℂ (Fin n → ℂ)) :
    IsClosed (flagStab A B : Set (GL (Fin n) ℂ)) :=
  (isClosed_stab A).inter (isClosed_stab B)
end GlobalTheory.CompanionTheory.QuotVan
