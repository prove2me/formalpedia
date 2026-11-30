-- Prove2me | solution 1 for GlobalTheory.FockKFin.isKC_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:29:08.125388+00:00
-- url     : https://prove2.me/submissions/3bfc51de-e2ef-47ee-9c2d-edb7677ad733

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockPolynomialKFiniteBothMembers
import Theorems.hex_f2.hex_08.Thm_GlobalTheory_FockKFin_sameBlock_iff_isLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.FockKFin
namespace GlobalTheory.FockKFin
theorem _root_.solution {p q : ℕ} : IsKC (1 : Mat p q) := by
  intro a b h
  apply Matrix.one_apply_ne
  rintro rfl
  exact h ((sameBlock_iff_isLeft a a).2 rfl)
end GlobalTheory.FockKFin
