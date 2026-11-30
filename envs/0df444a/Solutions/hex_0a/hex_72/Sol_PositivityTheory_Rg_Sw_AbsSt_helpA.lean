-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.helpA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:01:22.100397+00:00
-- url     : https://prove2.me/submissions/81774617-808f-4267-bd2a-d6845a9cea41

import Mathlib
import Definitions.hex_b1.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_IsEmbeddingEmbK
import Definitions.hex_55.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolomorphicSectionExtensionExists
import Definitions.hex_23.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphA
import Theorems.hex_73.hex_2f.Thm_PositivityTheory_Rg_Sw_AbsSt_automorphy_first_det_ne_zero
import Theorems.hex_f8.hex_82.Thm_PositivityTheory_Rg_Sw_AbsSt_automorphy_second_det_ne_zero
import Theorems.hex_22.hex_5d.Thm_PositivityTheory_Rg_Sw_AbsSt_holomorphic_section_extension_eq
import Theorems.hex_ed.hex_1a.Thm_PositivityTheory_Rg_Sw_AbsSt_holomorphic_section_extension_exists
import Theorems.hex_b7.hex_e2.Thm_PositivityTheory_Rg_Sw_AbsSt_isCompact_KR
import Theorems.hex_77.hex_21.Thm_PositivityTheory_Rg_Sw_AbsSt_isDil_aD
import Theorems.hex_f9.hex_55.Thm_PositivityTheory_Rg_Sw_AbsSt_isDil_unique
import Theorems.hex_fb.hex_84.Thm_PositivityTheory_Rg_Sw_AbsSt_spherical_section_continuous_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : HelpA :=
  ⟨fun _ X => ⟨aD X, isDil_aD X⟩, fun _ X s a a' h h' => isDil_unique X s a a' h h', fun _ => isCompact_KR,
    fun _ h => ⟨automorphy_first_det_ne_zero h, automorphy_second_det_ne_zero h⟩, fun _ p q e X a ha h s => holomorphic_section_extension_eq p q e X a ha h s,
    fun _ p q e X S hS => holomorphic_section_extension_exists p q e X S hS,
    fun _ p q e => ⟨(spherical_section_continuous_ne_zero p q e).1, fun k _ => (spherical_section_continuous_ne_zero p q e).2 k⟩⟩
end PositivityTheory.Rg.Sw.AbsSt
