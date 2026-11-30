-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.exists_domTerm_of_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:54:55.211418+00:00
-- url     : https://prove2.me/submissions/202ee73c-416c-4f23-a332-340f4aac1a21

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
theorem _root_.solution {ρ : ℝ} {f : K⟦X⟧} {c : ℝ} (hc : 0 < c)
    (h : ∀ n, ‖coeff n f‖ * ρ ^ n ≤ c) (h' : ∃ n, ‖coeff n f‖ * ρ ^ n = c) :
    ∃ i, DomTerm ρ f i c := by
  classical
  exact ⟨Nat.find h', hc, Nat.find_spec h', h,
    fun n hn => lt_of_le_of_ne (h n) (Nat.find_min h' hn)⟩
end GlobalTheory.BK.Cycle
