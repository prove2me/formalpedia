-- Prove2me | solution 1 for PI.RepsIndep.Tr.ap_mem_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:32:29.423139+00:00
-- url     : https://prove2.me/submissions/208dab58-621e-414c-bef3-c8a41c2807fc

import Mathlib
import Definitions.hex_2e.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeMainT
import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Theorems.hex_e8.hex_bb.Thm_PI_RepsIndep_Tr_mem_gmap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.RepsIndep.Tr
theorem _root_.solution {γ : S.V ≃ₗ[E] S.V} {L : Submodule (𝓞 E) S.V} {x : S.V} :
    γ x ∈ Formalism.HermitianLatticesTheory.gmap γ L ↔ x ∈ L := by
  rw [mem_gmap, LinearEquiv.symm_apply_apply]
end PI.RepsIndep.Tr
