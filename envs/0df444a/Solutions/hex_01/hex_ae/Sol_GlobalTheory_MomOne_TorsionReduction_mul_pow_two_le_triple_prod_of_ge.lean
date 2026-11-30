-- Prove2me | solution 1 for GlobalTheory.MomOne.TorsionReduction.mul_pow_two_le_triple_prod_of_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:55:51.570884+00:00
-- url     : https://prove2.me/submissions/b8d4de24-a632-41ff-81ef-b5f59aee6c40

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe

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
theorem _root_.solution {a b c M : ℝ} (hM : 1 < M) (ha : M ≤ a) (hb : M ≤ b) (hc : M ≤ c) :
    a * M ^ 2 ≤ a * b * c := by
  have a0 : 0 ≤ a := by linarith
  have : M * M ≤ b * c := mul_le_mul hb hc (by linarith) (by linarith)
  nlinarith
end GlobalTheory.MomOne.TorsionReduction
