-- Prove2me | solution 1 for Formalism.L2.SG.NonRelPf.nexp_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:06:50.141053+00:00
-- url     : https://prove2.me/submissions/39ffed31-f818-4fe0-934f-300f7ea843d9

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Theorems.hex_61.hex_16.Thm_Formalism_L2_SG_NonRelPf_lie_pow_X
import Theorems.hex_9f.hex_98.Thm_Formalism_L2_SG_NonRelPf_nexp_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
attribute [local instance] qMod
variable {F : FlagG S r T} {Y : Module.End E S.V} (s : E)
variable {s}
namespace Formalism.L2.SG.NonRelPf
theorem _root_.solution (hY : Y ∈ F.LieN) {x : S.V} (hx : x ∈ perpS S F.X) : nexp Y s x - x ∈ F.X := by
  rw [nexp_sub hY]
  refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by have := (Finset.mem_Ico.1 hi).1; omega⟩
  rw [pow_succ, Module.End.mul_apply]
  exact lie_pow_X hY k (hY.2.2 x hx)
end Formalism.L2.SG.NonRelPf
