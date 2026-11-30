-- Prove2me | solution 1 for Formalism.L2.Th1.G.InflationOneCocycles.jetsIn_half_sqSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:35:08.827633+00:00
-- url     : https://prove2.me/submissions/40dd1843-6ffa-462c-bff4-ecb4a07b8d88

import Definitions.hex_d8.hex_84.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_StatementV
import Definitions.hex_28.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalC
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_fe.hex_f9.Thm_Formalism_L2_Th1_G_jetsIn_C
import Theorems.hex_2c.hex_0f.Thm_Formalism_L2_Th1_G_jetsIn_X
import Theorems.hex_39.hex_4b.Thm_Formalism_L2_Th1_G_jetsIn_divPow
import Theorems.hex_56.hex_d0.Thm_Formalism_L2_Th1_G_jetsIn_mul
import Theorems.hex_1e.hex_42.Thm_Formalism_L2_Th1_G_jetsIn_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair mfact)
open Formalism.L2.Th1.G.InflationOneCocycles
namespace Formalism.L2.Th1.G.InflationOneCocycles
theorem _root_.solution {K : Type} [Field K] [CharZero K] {R : Subring K} {n : Type} [Fintype n]
    {S : K} (hS : S ∈ R) {c : n → K} (hc : ∀ i, c i ∈ R) :
    JetsIn R (MvPowerSeries.C (S / 2) * sqSum c) := by
  have e : MvPowerSeries.C (S / 2) * sqSum c =
      ∑ i, MvPowerSeries.C (S * c i) *
        (MvPowerSeries.C (((2 : ℕ).factorial : K)⁻¹) * MvPowerSeries.X i ^ 2) := by
    unfold sqSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    congr 2
    simp only [Nat.factorial]
    push_cast
    ring
  rw [e]
  exact jetsIn_sum _ _ fun i _ => jetsIn_mul (jetsIn_C (R.mul_mem hS (hc i)))
    (jetsIn_divPow (MvPowerSeries.constantCoeff_X i) (jetsIn_X i) 2)
end Formalism.L2.Th1.G.InflationOneCocycles
