-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.compColk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:06:28.967125+00:00
-- url     : https://prove2.me/submissions/d0ff6d2b-060e-414b-9f3f-d0f41485969d

import Definitions.hex_72.hex_f7.Def_Formalism_WachLatticeTwists_SplitLocalLifts_StatCompColk
import Definitions.hex_d4.hex_49.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_NatCastPowSmul
import Definitions.hex_3d.hex_86.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_LocLift
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_65.hex_85.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_CompColk
import Theorems.hex_32.hex_b6.Thm_Formalism_RepresentationBoundsCohomology_JL_colk__32b6df
import Theorems.hex_71.hex_57.Thm_Formalism_RepresentationBoundsCohomology_JL_srcO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JL
theorem _root_.solution : StatCompColk := by
  intro ℓ _ O _ _ A T' G _ _ _ _ P _ _ _ _ _ _ M _ _ _ r χ E δO Dl inc ev hE hM hev hsurj Hf₁ Hf₂ e' u uz
    huz hu hS
  obtain ⟨k0, kz, h1, h2, h3, h4⟩ := colk O A T' G P M r χ E δO Dl inc ev hE hM hev hsurj Hf₁ Hf₂ ℓ e'
    u uz huz hu (srcO ℓ O _ _ Hf₁ Hf₂ _ e' hS)
  exact ⟨k0, ⟨kz, h1, h2⟩, h3, h4⟩
end Formalism.RepresentationBoundsCohomology.JL
