-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.provision_extension_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:12:13.027478+00:00
-- url     : https://prove2.me/submissions/6063045d-495f-4f4f-b6e6-c379a4044176

import Mathlib
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_30.hex_39.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_ProvisionExtensionLink
import Theorems.hex_38.hex_66.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_provision_bound_link
import Theorems.hex_b6.hex_6c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_exists_link
import Theorems.hex_00.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_isometry_extension_link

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.FrobeniusOrbits Classical
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution : IsometryExtensionLink := by
  intro D C hA hper hΔ hγ hp h
  refine provision_bound_link D C hA hper fun cc hcc δ hδ => ?_
  have h0 : δ ≠ 0 := by
    intro e
    apply hΔ cc hcc.1
    rw [← (show δ ^ 12 = discr (lamOf D cc 1) from hδ), e]
    norm_num
  obtain ⟨B⟩ := base_exists_link D (isometry_extension_link D hγ) hp cc hcc δ h0
  exact ⟨B, h cc hcc δ hδ B⟩
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
