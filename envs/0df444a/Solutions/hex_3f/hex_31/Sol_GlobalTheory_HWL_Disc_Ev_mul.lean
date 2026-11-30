-- Prove2me | solution 1 for GlobalTheory.HWL.Disc.Ev.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:30.738928+00:00
-- url     : https://prove2.me/submissions/d7952a22-6bdb-4049-b42b-a6bb2be80f01

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Theorems.hex_5d.hex_70.Thm_GlobalTheory_HWL_Disc_summable_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
variable [IsUltrametricDist K]
variable [CompleteSpace K]
namespace GlobalTheory.HWL.Disc
namespace Ev
theorem _root_.solution {y a b e f : K⟦X⟧} (hy : ‖constantCoeff y‖ < 1) (ha : SC a) (hb : SC b)
    (he : Ev y a e) (hf : Ev y b f) : Ev y (a * b) (e * f) := fun k => by
  have h : ∀ p ∈ antidiagonal k, HasSum (fun N : ℕ => ∑ q ∈ antidiagonal N,
      (coeff q.1 a * coeff p.1 (y ^ q.1)) * (coeff q.2 b * coeff p.2 (y ^ q.2))) (coeff p.1 e * coeff p.2 f) := by
    intro p _
    rw [← (he p.1).tsum_eq, ← (hf p.2).tsum_eq,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm hy ha _) (summable_norm hy hb _)]
    exact (summable_norm_sum_mul_antidiagonal_of_summable_norm (summable_norm hy ha _)
      (summable_norm hy hb _)).of_norm.hasSum
  have h2 := hasSum_sum h
  rw [← coeff_mul] at h2
  convert h2 using 2 with N
  rw [sum_comm, coeff_mul, sum_mul]
  refine sum_congr rfl fun q hq => ?_
  rw [← mem_antidiagonal.1 hq, pow_add, coeff_mul, mul_sum]
  exact sum_congr rfl fun p _ => by ring
end Ev
end GlobalTheory.HWL.Disc
