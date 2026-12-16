-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PCard.noZero_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:42:01.426546+00:00
-- url     : https://prove2.me/submissions/cdb66203-3884-4ca4-a85d-6e18151e359c

import Definitions.hex_f5.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison
import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Theorems.hex_5d.hex_7d.Thm_Formalism_MainNotions_G_CmpJ_PCard_noZero_Xsp
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module
variable {p : ℕ} (G : GAtP p)
namespace Formalism.MainNotions.G.CmpJ.PCard
theorem _root_.solution [IsFractionRing G.O G.Kf] (a : G.comp) : NoZeroSMulDivisors G.O ((G.lev a).funMod G.P.HtupW) := by
  have := noZero_Xsp G
  refine ⟨fun {c x} hx => ?_⟩
  have h1 : c • (x : G.P.Tup → G.P.Xsp) = 0 := by rw [← Submodule.coe_smul, hx, Submodule.coe_zero]
  rcases smul_eq_zero.1 h1 with h | h
  · exact Or.inl h
  · exact Or.inr (Subtype.ext h)
end Formalism.MainNotions.G.CmpJ.PCard
