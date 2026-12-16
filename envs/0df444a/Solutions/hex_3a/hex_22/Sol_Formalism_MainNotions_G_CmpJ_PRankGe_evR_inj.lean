-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PRankGe.evR_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:05:00.851731+00:00
-- url     : https://prove2.me/submissions/5664814b-e37d-49b5-90d9-73f7068888c9

import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_e1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypRankGe
import Theorems.hex_76.hex_e6.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_eqv_eq_zero
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PRankGe
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix Module Formalism.MainNotions.G.CmpJ.PCard
open scoped TensorProduct
variable {p : ℕ} (H : GAtP p)
variable {Cl : Type} [Fintype Cl]
namespace Formalism.MainNotions.G.CmpJ.PRankGe
theorem _root_.solution {rep : Cl → H.comp × H.P.Tup} (hc : Cover H rep) : Function.Injective (evR H rep) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro F hF
  apply Subtype.ext
  exact eqv_eq_zero H hc (span_le_Eqv H F.2) fun c => congrArg Subtype.val (congrFun hF c)
end Formalism.MainNotions.G.CmpJ.PRankGe
