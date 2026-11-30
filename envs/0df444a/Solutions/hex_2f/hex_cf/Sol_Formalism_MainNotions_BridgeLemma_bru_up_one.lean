-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.bru_up_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:20.402181+00:00
-- url     : https://prove2.me/submissions/3a4c81d3-751b-489b-a727-6988a7633d10

import Definitions.hex_bf.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellDef
import Definitions.hex_23.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMul
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S Matrix
variable {K : Type} [Field K] {n : ℕ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution : IsUpUni (1 : Matrix (Fin n) (Fin n) K) := fun i j =>
  ⟨fun h => Matrix.one_apply_ne (ne_of_gt h), fun h => by subst h; exact Matrix.one_apply_eq i⟩
end Formalism.MainNotions.BridgeLemma
