-- Prove2me | solution 2 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.it_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:01.754485+00:00
-- url     : https://prove2.me/submissions/d70bf48c-ced2-4c6e-9501-fbd9aede5df5

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module (PowerSeries O) V]
theorem solution (f : PowerSeries O →ₐ[O] PowerSeries O) (k : ℕ) (a : PowerSeries O) (M : ℕ) :
    (⇑f)^[k] (a ^ M) = ((⇑f)^[k] a) ^ M := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
