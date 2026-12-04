-- Prove2me | solution 1 for GlobalTheory.T.exists_point_dual_quotient_form_eq_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:58:15.718729+00:00
-- url     : https://prove2.me/submissions/99c16970-ba95-4644-971b-1d0a40b3ada1

import Mathlib
import Definitions.hex_ad.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualQuotientFormEqEval
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_5e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualQuotientFormEqEvalStatement
import Theorems.hex_c7.hex_5c.Thm_GlobalTheory_dual_quotient_form_eq_eval


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] [Module.Finite O M] [Module.Projective O M] (I : Ideal O) (u : Module.Dual O M →ₗ[O] O ⧸ I), ∃ b : M, ∀ φ, u φ = Ideal.Quotient.mk I (φ b) := by
  first | exact @GlobalTheory.dual_quotient_form_eq_eval | exact GlobalTheory.dual_quotient_form_eq_eval | (intros; apply GlobalTheory.dual_quotient_form_eq_eval <;> assumption)
end _root_.GlobalTheory.T
