-- Prove2me | solution 3 for Formalism.WeaklyAdmissibleFiltrations.exwaFiltration_neg_one_eq_span_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:40:48.263731+00:00
-- url     : https://prove2.me/submissions/ae93fa12-b4df-47a5-bc4f-c3a8dbe87aeb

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold ZMod; first | rfl | ring | abel | norm_num | simp_all | grind)
