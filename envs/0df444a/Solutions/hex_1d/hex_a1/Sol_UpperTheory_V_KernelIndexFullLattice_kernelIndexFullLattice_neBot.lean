-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.kernelIndexFullLattice_neBot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:37:57.076312+00:00
-- url     : https://prove2.me/submissions/1f23ed73-e31b-4273-93f4-060e2a1fd757

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
import Definitions.hex_5b.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_KernelIndexFullLatticeNeBot
import Theorems.hex_ae.hex_03.Thm_GroundTheory_Automorphic_CuspidalSpectrum_summandCuspForms_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution :
    UpperTheory.V.KernelIndexFullLattice.NeBot := by
  intro K _ _ n μ₁ _ V _ hV hirr
  exact GroundTheory.Automorphic.CuspidalSpectrum.summandCuspForms_ne_bot μ₁ V hV hirr
end UpperTheory.V.KernelIndexFullLattice
