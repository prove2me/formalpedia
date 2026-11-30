-- Prove2me | solution 1 for Formalism.HC.Frame.o_nsmul_of_h_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T16:21:26.369065+00:00
-- url     : https://prove2.me/submissions/90ccbcfe-fcf2-4ec0-b07e-990c88cf696a

import Definitions.hex_b6.hex_d7.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ZsmulGeneratorEqZeroOfProjection
import Definitions.hex_53.hex_a4.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CoprimeTwoPow
import Definitions.hex_b5.hex_c3.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Orbits
import Definitions.hex_3a.hex_2f.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrbitSg
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_a5.hex_37.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardExtendedGaloisGroup
import Definitions.hex_9e.hex_dc.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_ThickOrbit
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Theorems.hex_42.hex_32.Thm_Formalism_HC_Frame_index_A0_eq_o
import Theorems.hex_7e.hex_56.Thm_Formalism_HC_Frame_eq_zero_of_mem_cyclic_of_projection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.HC.Frame
open Formalism.FrobeniusOrbits
variable (φ : Frame)
private theorem o_smul_mem_A0 (t : φ.A) : φ.o • t ∈ φ.A0 := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul, ← φ.index_A0_eq_o,
    AddSubgroup.index_eq_card]
  exact card_nsmul_eq_zero'
end Formalism.HC.Frame
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC Formalism.HC.Frame
open Formalism.FrobeniusOrbits
variable (φ : Frame)
namespace Formalism.HC.Frame
theorem _root_.solution {t : φ.A} (ht : φ.h t = 0) : φ.o • t = 0 := by
  apply φ.eq_zero_of_mem_cyclic_of_projection (o_smul_mem_A0 φ t)
  rw [map_nsmul, ht, nsmul_zero]
end Formalism.HC.Frame
