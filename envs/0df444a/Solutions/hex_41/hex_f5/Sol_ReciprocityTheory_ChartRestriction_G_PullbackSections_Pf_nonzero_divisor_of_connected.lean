-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.nonzero_divisor_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:42:27.008121+00:00
-- url     : https://prove2.me/submissions/e8f6db05-575f-4311-a3fd-ba8eab6be628

import Definitions.hex_f6.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NzdOfCompOfConn
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_ca.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NonzeroDivisorOfConnected
import Theorems.hex_50.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_nzdOfComp_of_conn
import Theorems.hex_ef.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_flag_domain_frames_connected


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.PullbackSections.NZDOfCompSt :=
  nzdOfComp_of_conn fun _ _ _ _ r X => (ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.flag_domain_frames_connected r X).isPreconnected
end ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
