-- Prove2me | solution 1 for PI.NRL.hT_cj_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:29:55.536136+00:00
-- url     : https://prove2.me/submissions/242efbb6-9ee2-4173-83af-3cd71f8f059a

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Definitions.hex_d9.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_CoeCj
import Definitions.hex_d0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_HTOsmulRight
import Theorems.hex_52.hex_df.Thm_PI_NRL_hT_osmul_left
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.NRL.coe_cj



set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRL
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.NRL
theorem _root_.solution (a : 𝓞 E) (y w : S.V) : S.hT (cj a • y) w = (a : E) * S.hT y w := by
  rw [hT_osmul_left, coe_cj, star_star]
end PI.NRL
