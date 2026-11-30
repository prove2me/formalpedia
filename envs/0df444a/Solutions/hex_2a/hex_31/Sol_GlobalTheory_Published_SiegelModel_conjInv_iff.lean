-- Prove2me | solution 1 for GlobalTheory.Published.SiegelModel.conjInv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:18:12.747793+00:00
-- url     : https://prove2.me/submissions/4fb7923f-6296-41b0-a219-8b1c6bcd54a2

import Mathlib
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_87.hex_08.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjInvIff_a2aa89bece1d147f

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SiegelModel
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
omit [NumberField K]
namespace GlobalTheory.Published.SiegelModel
theorem _root_.solution (h : HermFam K (Fin m → K)) : ConjInv h ↔ h.IsConjInv := Iff.rfl
end GlobalTheory.Published.SiegelModel
