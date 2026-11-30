-- Prove2me | solution 1 for P2M_GlobalTheory_MomOne_TorsionReduction_norm_y_sq__0bd1a5db6797
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:22:53.106427+00:00
-- url     : https://prove2.me/submissions/148d1fc4-9491-4fa3-baa1-cbbc87bad493

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_MomOne_TorsionReduction_quad_eq
import Theorems.hex_b9.hex_71.Thm_GlobalTheory_MomOne_TorsionReduction_norm_lin_le
import Theorems.hex_25.hex_ae.Thm_GlobalTheory_MomOne_TorsionReduction_norm_cubic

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
theorem _root_.solution {a₁ a₂ a₃ a₄ a₆ x y : K} (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1) (h₃ : ‖a₃‖ ≤ 1)
    (h₄ : ‖a₄‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1) (hx : 1 < ‖x‖)
    (h : y ^ 2 + a₁ * x * y + a₃ * y = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) :
    ‖y‖ ^ 2 = ‖x‖ ^ 3 := by
  rw [← norm_cubic h₂ h₄ h₆ hx]
  refine quad_eq (b := a₁ * x + a₃) (by linear_combination h) ?_
  rw [norm_cubic h₂ h₄ h₆ hx]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_lin_le h₁ h₃ hx) 2).trans_lt
    (pow_lt_pow_right₀ hx (by norm_num))
end GlobalTheory.MomOne.TorsionReduction
