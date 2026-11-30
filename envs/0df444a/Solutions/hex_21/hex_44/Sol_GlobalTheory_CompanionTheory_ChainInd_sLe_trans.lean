-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChainInd.sLe_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:32:07.229106+00:00
-- url     : https://prove2.me/submissions/ba3653c9-ab51-4f6c-b375-d5c7fedb0c7a

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChainInd
variable {m : ℕ}
namespace GlobalTheory.CompanionTheory.ChainInd
theorem _root_.solution (a b c : Fin m → SignType) (h : SLe a b) (h' : SLe b c) : SLe a c := by
  intro i hi
  have hb : b i = a i := h i hi
  rw [h' i (by rw [hb]; exact hi), hb]
end GlobalTheory.CompanionTheory.ChainInd
