-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PosYGlobal.bform_nrm_nrm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:15:10.223152+00:00
-- url     : https://prove2.me/submissions/19ae9f7d-6d84-4368-b98e-02828a8fe6d8

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d2.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogSizeNonneg
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_CompanionTheory_PosYGlobal_conj_conj
import Theorems.hex_3e.hex_95.Thm_GlobalTheory_CompanionTheory_PosYGlobal_bform_nrm
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj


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
theorem _root_.solution (d : GL (Fin n) E) (x v : Fin n → E) :
    bform d ((nrm d).val *ᵥ x) ((nrm d).val *ᵥ v) = bform d x v := by
  rw [bform_nrm, bform_nrm, conj_conj]
end GlobalTheory.CompanionTheory.PosYGlobal
