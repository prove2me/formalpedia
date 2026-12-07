-- Prove2me | solution 2 for PI.RepsIndep.Tr.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:41.846176+00:00
-- url     : https://prove2.me/submissions/d8022644-0232-4dc3-ba47-a7cba5e9abcd

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Theorems.hex_62.hex_71.Thm_Formalism_MainNotions_S_Pv_Frames_conj_apply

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
theorem solution (γ n : S.V ≃ₗ[E] S.V) (x : S.V) : conj γ n x = γ (n (γ.symm x)) := by 
  rfl
