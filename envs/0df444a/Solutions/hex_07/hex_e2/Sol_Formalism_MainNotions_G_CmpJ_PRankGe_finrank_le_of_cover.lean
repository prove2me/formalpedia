-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PRankGe.finrank_le_of_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:45:01.038489+00:00
-- url     : https://prove2.me/submissions/9e516385-3304-462c-ad4a-167d0b64c6a2

import Definitions.hex_e6.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypCard
import Definitions.hex_60.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_CompInjLocJ
import Definitions.hex_e1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypRankGe
import Theorems.hex_5a.hex_a8.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_finrank_le_span
import Theorems.hex_3a.hex_22.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_evR_inj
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
theorem _root_.solution [IsFractionRing H.O H.Kf] {rep : Cl → H.comp × H.P.Tup} (hc : Cover H rep)
    (hfin : ∀ c, FiniteDimensional H.Kf (InvK H (rep c).1 (rep c).2)) :
    finrank H.O H.M ≤ ∑ c, finrank H.Kf (InvK H (rep c).1 (rep c).2) := by
  have : FiniteDimensional H.Kf (Submodule.span H.Kf (H.M : Set H.Fn)) := Module.Finite.of_injective (evR H rep) (evR_inj H hc)
  calc finrank H.O H.M ≤ finrank H.Kf (Submodule.span H.Kf (H.M : Set H.Fn)) := finrank_le_span H.M
    _ ≤ finrank H.Kf ((c : Cl) → InvK H (rep c).1 (rep c).2) := LinearMap.finrank_le_finrank_of_injective (evR_inj H hc)
    _ = ∑ c, finrank H.Kf (InvK H (rep c).1 (rep c).2) := Module.finrank_pi_fintype H.Kf
end Formalism.MainNotions.G.CmpJ.PRankGe
