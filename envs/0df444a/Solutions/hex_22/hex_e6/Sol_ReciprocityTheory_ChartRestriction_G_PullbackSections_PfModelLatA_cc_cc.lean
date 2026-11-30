-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.cc_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:35:16.633598+00:00
-- url     : https://prove2.me/submissions/32291fae-8c0f-443a-aa97-00498eb950a1

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Theorems.hex_15.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_cc_eq_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD FractionalIdeal
variable {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
theorem _root_.solution (D : D7) (x : D.host.E) : cc (cc x) = x := by
  rw [cc_eq_conj, cc_eq_conj]
  exact Formalism.L2.Pj.conj_conj D x
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
