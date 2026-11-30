-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.norm_cubic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:59:23.873045+00:00
-- url     : https://prove2.me/submissions/bd1aacef-23e8-467c-a379-5606072bf36c

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_MomOne_TorsionReduction_norm_lin_le
import Theorems.hex_a3.hex_2b.Thm_GlobalTheory_TorsionIntegral_norm_add_eq_of_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TorsionReduction
open IsUltrametricDist WeierstrassCurve GlobalTheory.TorsionIntegral
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.MomOne.TorsionReduction
theorem _root_.solution {a₂ a₄ a₆ x : K} (h₂ : ‖a₂‖ ≤ 1) (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1)
    (hx : 1 < ‖x‖) : ‖x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆‖ = ‖x‖ ^ 3 := by
  have h1 : ‖(a₂ * x + a₄) * x + a₆‖ < ‖x ^ 3‖ := by
    have := norm_lin_le h₂ h₄ hx
    have h3 : ‖x‖ * ‖x‖ < ‖x‖ ^ 3 := by
      have := pow_lt_pow_right₀ hx (show 2 < 3 by norm_num)
      rwa [sq] at this
    rw [norm_pow]
    refine (norm_add_le_max _ _).trans_lt (max_lt ?_ (by nlinarith))
    rw [norm_mul]
    exact lt_of_le_of_lt (by gcongr) h3
  rw [← norm_pow, ← norm_add_eq_of_lt h1]
  congr 1
  ring
end GlobalTheory.MomOne.TorsionReduction
