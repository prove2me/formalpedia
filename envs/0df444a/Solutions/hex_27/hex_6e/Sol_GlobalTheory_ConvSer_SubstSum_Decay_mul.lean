-- Prove2me | solution 1 for GlobalTheory.ConvSer.SubstSum.Decay.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:00:48.18568+00:00
-- url     : https://prove2.me/submissions/401a9a3a-719b-47b8-89bd-b8a208627228

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_4a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MvPowerSeriesConvergentSubstHasSumAndBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
open GlobalTheory GlobalTheory.ConvSer GlobalTheory.ConvSer.SubstSum
variable {K : Type} [NormedField K] [IsUltrametricDist K] {τ : Type}
namespace GlobalTheory.ConvSer.SubstSum
namespace Decay
theorem _root_.solution {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {m n : ℕ} {S T : MvPowerSeries τ K}
    (hS : Decay θ m S) (hT : Decay θ n T) : Decay θ (m + n) (S * T) := by
  classical
  intro μ
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg h0 _) fun p hp => ?_
  have hp' : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [norm_mul]
  calc ‖MvPowerSeries.coeff p.1 S‖ * ‖MvPowerSeries.coeff p.2 T‖
      ≤ θ ^ (m - p.1.degree) * θ ^ (n - p.2.degree) :=
        mul_le_mul (hS _) (hT _) (norm_nonneg _) (pow_nonneg h0 _)
    _ = θ ^ ((m - p.1.degree) + (n - p.2.degree)) := (pow_add _ _ _).symm
    _ ≤ θ ^ (m + n - μ.degree) := by
        apply pow_le_pow_of_le_one h0 h1
        rw [← hp', map_add]
        omega
end Decay
end GlobalTheory.ConvSer.SubstSum
