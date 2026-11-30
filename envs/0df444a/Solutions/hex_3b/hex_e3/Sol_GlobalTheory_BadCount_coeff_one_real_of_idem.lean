-- Prove2me | solution 1 for GlobalTheory.BadCount.coeff_one_real_of_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:53:07.350133+00:00
-- url     : https://prove2.me/submissions/7662b520-a60b-44a8-8930-3ac13518fa69

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
import Theorems.hex_be.hex_b0.Thm_GlobalTheory_BadCount_finrank_range_mulLeft_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount
namespace GlobalTheory.BadCount
theorem _root_.solution {H : Type} [Group H] [Finite H] (a : MonoidAlgebra ℂ H) (ha : a * a = a) :
    (((a.coeff 1).re : ℝ) : ℂ) = a.coeff 1 := by
  have h := finrank_range_mulLeft_idem ℂ H a ha
  have hc : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have e : a.coeff 1 = (((finrank ℂ (LinearMap.range (LinearMap.mulLeft ℂ a)) : ℝ) / (Nat.card H : ℝ) : ℝ) : ℂ) := by
    push_cast
    rw [h, mul_div_cancel_left₀ _ hc]
  rw [e, Complex.ofReal_re]
end GlobalTheory.BadCount
