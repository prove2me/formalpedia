-- Prove2me | solution 1 for GlobalTheory.FrameDegSize.one_lt_finrank_host
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:53:18.937658+00:00
-- url     : https://prove2.me/submissions/167d2647-0a87-4091-a33d-add5e7dee075

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfSubMulLogOmLe
import Theorems.hex_6b.hex_cb.Thm_Formalism_FrobeniusOrbits_Galois_finrank_cmField
import Theorems.hex_cc.hex_c9.Thm_Formalism_FrobeniusOrbits_finrank_cmField
import Theorems.hex_ba.hex_17.Thm_Formalism_HC_HostAx_finrank_cmField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.FrameDegSize
namespace GlobalTheory.FrameDegSize
theorem _root_.solution (D : Formalism.BasicNotions.D7) : 1 < Module.finrank ℚ D.host.E := by
  rw [D.host.finrank_cmField]
  have := D.R.ord_pos
  omega
end GlobalTheory.FrameDegSize
