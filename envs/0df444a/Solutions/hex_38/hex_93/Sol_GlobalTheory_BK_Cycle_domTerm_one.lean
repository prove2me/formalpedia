-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.domTerm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:56:16.594557+00:00
-- url     : https://prove2.me/submissions/72d29d56-32d4-407d-9fff-64fd5f033ef9

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
theorem _root_.solution (ρ : ℝ) : DomTerm ρ (1 : K⟦X⟧) 0 1 := by
  refine ⟨one_pos, ?_, fun n => ?_, fun n hn => absurd hn (Nat.not_lt_zero n)⟩
  · rw [coeff_one, if_pos rfl, norm_one, pow_zero, mul_one]
  · rw [coeff_one]
    split_ifs with hn
    · rw [hn, norm_one, pow_zero, mul_one]
    · rw [norm_zero, zero_mul]
      exact zero_le_one
end GlobalTheory.BK.Cycle
