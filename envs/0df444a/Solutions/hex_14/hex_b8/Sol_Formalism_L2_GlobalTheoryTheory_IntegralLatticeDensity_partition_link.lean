-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.partition_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:17:06.362145+00:00
-- url     : https://prove2.me/submissions/42ccf611-5d67-413e-9594-e3c9d24bf899

import Mathlib
import Definitions.hex_4e.hex_28.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageAtSplitPrime
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Theorems.hex_9d.hex_25.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_link_of_nonzero_delta
import Theorems.hex_92.hex_74.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_character_linkage_holds
import Theorems.hex_5e.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_theta_bound_link
import Theorems.hex_16.hex_a4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_vector_bound_link


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : LinkPart := by
  intro D hA cc hcc δ hδ
  obtain ⟨B⟩ := base_link_of_nonzero_delta D cc hcc δ hδ
  refine ⟨character_linkage_holds D hA, fun χ hχ => ⟨B.eNat χ, vector_bound_link D cc hcc δ hδ B χ hχ, ?_⟩⟩
  exact theta_bound_link D cc hcc δ hδ B χ hχ
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
