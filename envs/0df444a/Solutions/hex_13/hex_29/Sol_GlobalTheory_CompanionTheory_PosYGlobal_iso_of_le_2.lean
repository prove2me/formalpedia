-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PosYGlobal.iso_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:24:05.576345+00:00
-- url     : https://prove2.me/submissions/b4144924-f34e-4c42-88b3-28cd5b687c76

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Theorems.hex_8e.hex_6f.Thm_GlobalTheory_CompanionTheory_PosYGlobal_perpD_anti
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosYGlobal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.PosYGlobal
theorem _root_.solution {d : GL (Fin n) E} {W W' : Submodule E (Fin n → E)} (hW : IsoStab d W) (hs : Stb d W') (h : W' ≤ W) :
    IsoStab d W' :=
  ⟨hs, h.trans (hW.2.trans (perpD_anti d h))⟩
end GlobalTheory.CompanionTheory.PosYGlobal
