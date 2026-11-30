-- Prove2me | solution 1 for Formalism.L2.Pj.levelK_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:36:31.729124+00:00
-- url     : https://prove2.me/submissions/8c4be411-bcd6-46f9-862a-f72d3dc7fb45

import Definitions.hex_a6.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_MapRingEquivTransApply
import Definitions.hex_2f.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_InvProofs
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions MeasureTheory
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.L2.Pj
theorem _root_.solution {V : HSp D} {N : ℕ} {Kf Kf' : Subgroup (GA D V)} (h : IsLevelK V N Kf)
    (h' : IsLevelK V N Kf') : Kf = Kf' :=
  Subgroup.ext fun k => (h k).trans (h' k).symm
end Formalism.L2.Pj
