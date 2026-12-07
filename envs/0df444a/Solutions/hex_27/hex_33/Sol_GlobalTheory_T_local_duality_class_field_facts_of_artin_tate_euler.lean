-- Prove2me | solution 1 for GlobalTheory.T.local_duality_class_field_facts_of_artin_tate_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:32.386829+00:00
-- url     : https://prove2.me/submissions/8a0fe157-9762-49c0-9d68-f5b4451bbaa6

import Mathlib
import Definitions.hex_ba.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityClassFieldFactsOfArtinTateEuler
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityClassFieldFactsOfArtinTateEulerStatement
import Theorems.hex_05.hex_dc.Thm_GlobalTheory_langRecCore_of_artinReciprocity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ReciprocityTheory.ChartRestriction.T2.Core := by
  first | exact @GlobalTheory.langRecCore_of_artinReciprocity | exact GlobalTheory.langRecCore_of_artinReciprocity | (intros; apply GlobalTheory.langRecCore_of_artinReciprocity <;> assumption)
end _root_.GlobalTheory.T
