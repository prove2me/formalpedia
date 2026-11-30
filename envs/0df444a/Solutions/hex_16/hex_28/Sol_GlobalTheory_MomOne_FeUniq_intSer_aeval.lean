-- Prove2me | solution 1 for GlobalTheory.MomOne.FeUniq.intSer_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:16:47.221824+00:00
-- url     : https://prove2.me/submissions/78a6bd81-d580-4f62-a0aa-c068380488b4

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
import Theorems.hex_e6.hex_05.Thm_GlobalTheory_MomOne_FeUniq_intSer_pow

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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.FeUniq
theorem _root_.solution {h : ℂ_[q]⟦X⟧} (hh : Bd 1 h) (P : Polynomial ℂ_[q]) (hP : ∀ i, ‖P.coeff i‖ ≤ 1) :
    Bd 1 (Polynomial.aeval h P) := by
  intro n
  rw [Polynomial.aeval_eq_sum_range, map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [coeff_smul, smul_eq_mul, norm_mul]
  exact mul_le_one₀ (hP _) (norm_nonneg _) (intSer_pow hh i n)
end GlobalTheory.MomOne.FeUniq
