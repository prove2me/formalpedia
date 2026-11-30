-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JT.propLocBK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:50:21.001549+00:00
-- url     : https://prove2.me/submissions/c1aa5757-65f9-4935-a0f0-6890eff25ab5

import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
import Definitions.hex_fd.hex_3c.Def_Formalism_WachLatticeTwists_HodgeTateChains_CorrectedHypothesisWConsequences
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_56.hex_9a.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_PropLocBK
import Theorems.hex_92.hex_5d.Thm_Formalism_RepresentationBoundsCohomology_JT_bkbConv
import Theorems.hex_fa.hex_8a.Thm_Formalism_RepresentationBoundsCohomology_LOC_propLoc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.JT
theorem _root_.solution : StatPropLocBK := by
  intro O A HV HT' HV' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q j' pr pair HfV HfV' ℓ e' d N δ ι₁ ι₂ P Q hA hP
    hC hN hδ h1 h2
  have : Module.IsTorsionFree O HV' := Module.IsTorsionFree.trans (R := FractionRing O)
  exact LOC.propLoc O A HV HT' HV' q j' pr (HfV.restrictScalars O) (HfV'.restrictScalars O) ℓ e' d
    N δ ι₁ ι₂ P Q (bkbConv O A HV HT' HV' q j' pr pair HfV HfV' hA hP hC hN) hδ h1 h2
end Formalism.RepresentationBoundsCohomology.JT
