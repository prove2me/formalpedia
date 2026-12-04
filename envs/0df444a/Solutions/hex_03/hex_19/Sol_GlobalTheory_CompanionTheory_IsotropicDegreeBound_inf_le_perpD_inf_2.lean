-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.IsotropicDegreeBound.inf_le_perpD_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:18:02.857919+00:00
-- url     : https://prove2.me/submissions/006b0c1b-f770-4138-9f2f-82a74326904f

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_ba.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OnlyIsotropicSubspaces
import Theorems.hex_82.hex_ba.Thm_GlobalTheory_CompanionTheory_IsotropicDegreeBound_mem_perpD_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory.CuspRep PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsotropicDegreeBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IsotropicDegreeBound
theorem _root_.solution (d : GL (Fin n) E) (W : Submodule E (Fin n → E)) :
    W ⊓ perpD (conjE E) d W ≤ perpD (conjE E) d (W ⊓ perpD (conjE E) d W) := by
  intro y hy
  rw [mem_perpD_iff]
  exact fun x hx => (mem_perpD_iff d W y).1 hy.2 x hx.1
end GlobalTheory.CompanionTheory.IsotropicDegreeBound
