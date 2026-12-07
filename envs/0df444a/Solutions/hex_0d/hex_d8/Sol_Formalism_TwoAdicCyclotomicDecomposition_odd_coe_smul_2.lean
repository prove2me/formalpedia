-- Prove2me | solution 2 for Formalism.TwoAdicCyclotomicDecomposition.odd_coe_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:07:36.102481+00:00
-- url     : https://prove2.me/submissions/507c334e-6b88-456f-a046-89fd72cabc6f

import Mathlib
import Definitions.hex_a4.hex_c9.Def_Formalism_TameInertiaTowers_StatementField
import Definitions.hex_df.hex_11.Def_Formalism_TameInertiaTowers_InvLength
import Definitions.hex_60.hex_ac.Def_Formalism_TameInertiaTowers_CentralOrderTwo_NormalOrderTwoCentral
import Definitions.hex_e5.hex_e2.Def_Formalism_TameInertiaTowers_CentralOrderTwo_OddEqOneOfSubOneMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Ideal
noncomputable section
open Formalism Formalism.TwoAdicCyclotomicDecomposition
theorem solution {L : Type} [Field L] [NumberField L] (σ : Gal(L/ℚ)) (X : 𝓞 L) :
    ((σ • X : 𝓞 L) : L) = σ (X : L) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
