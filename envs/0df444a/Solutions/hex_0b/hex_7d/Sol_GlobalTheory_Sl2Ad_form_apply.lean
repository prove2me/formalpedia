-- Prove2me | solution 1 for GlobalTheory.Sl2Ad.form_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:22.564967+00:00
-- url     : https://prove2.me/submissions/3511102c-4cea-44aa-bb25-2dbf6a7a94cc

import Mathlib
import Definitions.hex_29.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordConjOfCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.Sl2Ad
variable {K : Type*} [Field K]
namespace GlobalTheory.Sl2Ad
theorem _root_.solution (v w : Fin 3 → K) : form v w = v 0 * w 1 + v 1 * w 0 + 2 * (v 2 * w 2) := by
  simp [form, Matrix.toBilin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring
end GlobalTheory.Sl2Ad
