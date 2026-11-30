-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LineIdealDual_algebraMap_mem_range_ringOfIntegers_e746646fa715
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:26:43.556722+00:00
-- url     : https://prove2.me/submissions/a54a0ea0-ffe4-41e6-9288-e69b9376059f

import Mathlib
import Definitions.hex_48.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_StatementsPointHeight
import Definitions.hex_e7.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_LinearFormEqZeroOfIntegers
import Definitions.hex_a3.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PLineIdealDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.LineIdealDual
namespace GroundTheory.Heights₂.Heights.LineIdealDual
theorem _root_.solution {K K' : Type*} [Field K] [Field K'] [Algebra K K'] (y : 𝓞 K) :
    algebraMap K K' (algebraMap (𝓞 K) K y) ∈ Set.range (algebraMap (𝓞 K') K') :=
  ⟨RingOfIntegers.mapRingHom (algebraMap K K') y, rfl⟩
end GroundTheory.Heights₂.Heights.LineIdealDual
