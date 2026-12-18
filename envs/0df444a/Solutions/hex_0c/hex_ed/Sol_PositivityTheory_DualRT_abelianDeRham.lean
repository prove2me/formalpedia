-- Prove2me | solution 1 for PositivityTheory.DualRT.abelianDeRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:00:30.040397+00:00
-- url     : https://prove2.me/submissions/adb3b4b2-7400-47a0-b287-17fd18dc7d74

import Mathlib
import Definitions.hex_6f.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DualAbelianScheme_AbelianDeRhamDuality_SurjAllOfHodge
import Definitions.hex_67.hex_f0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_AbelianDeRhamPage
import Definitions.hex_88.hex_5e.Def_Development_WeilBound_CoreStatements_AbelianDeRhamStructure_AbelianDeRhamPages_AbelianDeRhamStructureOfPage
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamPoincareDualityOfCubeDual
import Definitions.hex_12.hex_e5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DualAbelianScheme_AbelianDeRhamDuality_AbelianDeRhamDuality
import Theorems.hex_53.hex_40.Thm_PositivityTheory_DualRT_duality
import Theorems.hex_bc.hex_dd.Thm_AbelianDeRhamStructureFromPages_Adrs_abelianDeRhamStructure_of_page
import Theorems.hex_68.hex_fe.Thm_Formalism_HN_duality
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_59.hex_ba.Thm_GlobalTheory_Published_AbelianDeRham_rigid_of_free_of_crystallineDeRham
import Theorems.hex_ba.hex_92.Thm_GlobalTheory_Published_AbelianDualCrystal_duality
import Theorems.hex_cb.hex_95.Thm_GlobalTheory_abelianDeRhamStructure_toFree
import Theorems.hex_61.hex_bf.Thm_MainStatements_Hodge_Free_abelianDeRhamPage
import Theorems.hex_52.hex_dd.Thm_P2M_FubiniStudyChowHeightFormula__Adr_crystallineDeRham_6ade70c2442b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open PositivityTheory PositivityTheory.DualRT
open GlobalTheory.Published
namespace PositivityTheory.DualRT
theorem _root_.solution : AbelianDeRham :=
  have hS := AbelianDeRhamStructureFromPages.Adrs.abelianDeRhamStructure_of_page MainStatements.Hodge.Free.abelianDeRhamPage
  have hF := GlobalTheory.abelianDeRhamStructure_toFree hS
  ⟨hF, hS.2.1, hS.2.2, AbelianDeRham.rigid_of_free_of_crystallineDeRham hF FubiniStudyChowHeightFormula₂.Adr.crystallineDeRham, duality⟩
end PositivityTheory.DualRT
