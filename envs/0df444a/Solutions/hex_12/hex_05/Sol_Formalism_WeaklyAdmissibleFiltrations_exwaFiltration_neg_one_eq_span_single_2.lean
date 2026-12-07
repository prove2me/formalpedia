-- Prove2me | solution 2 for Formalism.WeaklyAdmissibleFiltrations.exwaFiltration_neg_one_eq_span_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:09:18.972501+00:00
-- url     : https://prove2.me/submissions/1be22b74-e79a-4937-a02f-25d86958c79e

import Definitions.hex_43.hex_98.Def_Formalism_WeaklyAdmissibleFiltrations_CocyclesFunctorial
import Definitions.hex_d9.hex_3e.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_ExwaFiltrationNegOneEqSpanSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WeaklyAdmissibleFiltrations
open Module
variable {LL : Type} [Field LL] {n : ℕ} [NeZero n]
theorem solution (c : LL) (hc : c ≠ 0) (τ : ZMod n) :
    (exwaF c hc).Fil τ (-1) = LL ∙ (Pi.single τ (1 : LL) : ZMod n → LL) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
