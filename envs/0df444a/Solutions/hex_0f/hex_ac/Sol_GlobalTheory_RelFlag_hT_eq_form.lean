-- Prove2me | solution 1 for GlobalTheory.RelFlag.hT_eq_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:44.370644+00:00
-- url     : https://prove2.me/submissions/447d7733-082a-494a-a71f-049d32a3b230

import Mathlib
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraMapTraceEq
import Theorems.hex_dd.hex_ea.Thm_GlobalTheory_IntTerm_hT_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair GlobalTheory.IntTerm Formalism.BasicNotions
open Formalism.MainNotions.S (FlagG LieU perpS)
open GlobalTheory GlobalTheory.RelFlag
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace GlobalTheory.RelFlag
theorem _root_.solution (x y : S.V) : S.hT y x = form (starRingEnd E) S.gram (co S x) (co S y) := by
  rw [hT_eq_sum, form, Matrix.dotProduct_mulVec]; rfl
end GlobalTheory.RelFlag
