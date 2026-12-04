-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.eigen_linkage_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:53:04.121793+00:00
-- url     : https://prove2.me/submissions/040938af-5557-4de6-b11a-5a83d2d328b9

import Mathlib
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_05.hex_c9.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkChi
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Theorems.hex_4b.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_seven_family_properties
import Theorems.hex_92.hex_74.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_character_linkage_holds
import Theorems.hex_bc.hex_c6.Thm_Formalism_L2_Ker_conclusion_of_hecke_commutation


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
theorem _root_.solution : LinkStandardBase := by
  intro D C hA hper h
  refine conclusion_of_hecke_commutation D C hper (character_linkage_holds D hA) ?_
  intro cc hcc δ hδ
  obtain ⟨B, hS, hB⟩ := h cc hcc δ hδ
  exact ⟨B, fun χ hχ => seven_family_properties D cc hcc δ hδ B hS C χ hχ (hB χ hχ)⟩
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
