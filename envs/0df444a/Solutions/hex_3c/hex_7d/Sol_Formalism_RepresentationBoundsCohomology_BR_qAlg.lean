-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.qAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:20:45.459269+00:00
-- url     : https://prove2.me/submissions/cce7f34a-05db-48af-b76d-4f62361e81cd

import Definitions.hex_74.hex_62.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_ImportsAlt
import Definitions.hex_59.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SmulYGenEqZero
import Theorems.hex_24.hex_8a.Thm_Formalism_RepresentationBoundsCohomology_BR_ycoc_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : StatQAlg := by
  intro A T' G _ _ _ _ r χ E γ ζ h hζ
  rw [ycoc_eq, mul_smul_comm, hζ, ← mul_assoc, h, zero_mul, smul_zero]
end Formalism.RepresentationBoundsCohomology.BR
