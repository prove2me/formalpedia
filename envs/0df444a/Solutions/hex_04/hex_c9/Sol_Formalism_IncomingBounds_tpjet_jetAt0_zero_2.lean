-- Prove2me | solution 2 for Formalism.IncomingBounds.tpjet_jetAt0_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:30:58.909524+00:00
-- url     : https://prove2.me/submissions/324e0624-fdcc-4292-8ae4-8072131269cf

import Definitions.hex_fe.hex_44.Def_Formalism_IncomingBounds_DefsThmP
import Definitions.hex_34.hex_b2.Def_Formalism_IncomingBounds_FlowDegreeBounds_ThmPJet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.IncomingBounds
variable {C : Type} [Field C]
theorem solution {σ : Type} (G : MvPowerSeries σ C) :
    jetAt0 (0 : MvPolynomial σ C) G = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
