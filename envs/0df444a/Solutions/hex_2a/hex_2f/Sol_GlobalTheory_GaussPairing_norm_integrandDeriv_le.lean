-- Prove2me | solution 1 for GlobalTheory.GaussPairing.norm_integrandDeriv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:28:05.851333+00:00
-- url     : https://prove2.me/submissions/74fda2d2-37f3-4395-89a4-33c278695601

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
import Theorems.hex_c0.hex_6c.Thm_GlobalTheory_GaussPairing_norm_evalDiag_le
import Theorems.hex_9b.hex_bb.Thm_GlobalTheory_GaussPairing_prod_norm_nonneg
import Theorems.hex_a6.hex_0b.Thm_GlobalTheory_GaussPairing_norm_integrand_le
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
namespace GlobalTheory.GaussPairing
theorem _root_.solution {B : V →L[ℝ] V →L[ℝ] ℂ} {ε : ℝ}
    (hB : ∀ x, (B x x).re ≤ -(ε * ‖x‖ ^ 2)) (ys : List (V →L[ℝ] V →L[ℝ] ℂ)) (x : V) :
    ‖integrandDeriv ys B x‖ ≤
      (ys.map (‖·‖)).prod * (‖x‖ ^ (2 * ys.length + 2) * Real.exp (-ε * ‖x‖ ^ 2)) := by
  rw [integrandDeriv, norm_smul]
  calc ‖Complex.exp (B x x) * diagProd ys x‖ * ‖evalDiag x‖
      ≤ ((ys.map (‖·‖)).prod * (‖x‖ ^ (2 * ys.length) * Real.exp (-ε * ‖x‖ ^ 2))) * (‖x‖ * ‖x‖) :=
        mul_le_mul (norm_integrand_le hB ys x) (norm_evalDiag_le x) (norm_nonneg _)
          (by have := prod_norm_nonneg ys; positivity)
    _ = _ := by ring
end GlobalTheory.GaussPairing
