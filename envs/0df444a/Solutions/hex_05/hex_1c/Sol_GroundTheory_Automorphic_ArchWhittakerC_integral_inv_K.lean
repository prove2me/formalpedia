-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittakerC.integral_inv_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:23:58.41431+00:00
-- url     : https://prove2.me/submissions/b8f5eff1-eb8f-42b8-a58a-ca75fff72b6f

import Mathlib
import Definitions.hex_ec.hex_09.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_ExpEqOfHasDerivAt
import Definitions.hex_34.hex_f7.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_InstMeasurableSpaceU2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittakerC
open Matrix MeasureTheory
namespace GroundTheory.Automorphic.ArchWhittakerC
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : U2 → E) :
    ∫ k, f k⁻¹ ∂μK = ∫ k, f k ∂μK :=
  integral_inv_eq_self f μK
end GroundTheory.Automorphic.ArchWhittakerC
