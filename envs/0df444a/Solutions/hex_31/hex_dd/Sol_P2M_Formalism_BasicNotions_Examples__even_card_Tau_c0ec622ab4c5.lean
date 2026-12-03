-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__even_card_Tau_c0ec622ab4c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:02:35.538214+00:00
-- url     : https://prove2.me/submissions/d191198a-f790-43c6-8878-5d2883f65f94

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_93.hex_57.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDetCore
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_f4.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RelDet
import Theorems.hex_ff.hex_c8.Thm_Formalism_HC_Frame_natCard_Psi
import Theorems.hex_53.hex_eb.Thm_P2M_Formalism_BasicNotions_Examples__natCard_Psi_47af4cd12702


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.BasicNotions
variable {R : Ranks} (H : Host R) {Tau : Type} [Fintype Tau] (eTau : Tau ≃ ↥(R.Psi))
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution {R : Ranks} {Tau : Type} [Fintype Tau] (eTau : Tau ≃ ↥(R.Psi)) :
    Even (Fintype.card Tau) := by
  rw [← Nat.card_eq_fintype_card, Nat.card_congr eTau, R.toFrame.natCard_Psi]
  exact even_two_mul _
end Formalism.BasicNotions.Examples₂
