-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__exists_iK_ccbc807f314a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:04:08.28956+00:00
-- url     : https://prove2.me/submissions/c52bd108-0173-47e1-928c-63a5ce4c5b57

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Theorems.hex_ff.hex_f2.Thm_P2M_Formalism_BasicNotions_Examples__exists_endo_4ece72d119ba

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution {L K C : Type} [Field L] [NumberField L] [Field K] [Field C] [CharZero C] [IsAlgClosed C]
    (f : L →+* K) (i0 : K →+* C) (iL : L →+* C) : ∃ iK : K →+* C, ∀ x, iK (f x) = iL x := by
  obtain ⟨α, h⟩ := exists_endo (i0.comp f) iL
  exact ⟨α.comp i0, fun x => RingHom.congr_fun h x⟩
end Formalism.BasicNotions.Examples₂
