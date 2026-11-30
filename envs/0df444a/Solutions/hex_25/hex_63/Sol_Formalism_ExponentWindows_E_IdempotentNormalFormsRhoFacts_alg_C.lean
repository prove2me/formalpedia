-- Prove2me | solution 1 for Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts.alg_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:42:10.717661+00:00
-- url     : https://prove2.me/submissions/b54dbef4-15c5-4f61-b4ac-ac8e866ae9a1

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
namespace Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
theorem _root_.solution (f : PowerSeries O →ₐ[O] PowerSeries O) (m : O) : f (C m) = C m := by
  first
    | rw [show (C m : PowerSeries O) = m • (1 : PowerSeries O) from
        (by rw [PowerSeries.smul_eq_C_mul, mul_one]), map_smul, map_one]
    | exact f.commutes m
    | simpa using f.commutes m
end Formalism.ExponentWindows.E.IdempotentNormalFormsRhoFacts
