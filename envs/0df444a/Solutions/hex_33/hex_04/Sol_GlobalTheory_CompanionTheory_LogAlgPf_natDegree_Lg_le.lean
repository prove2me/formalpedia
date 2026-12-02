-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAlgPf.natDegree_Lg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:44:49.000139+00:00
-- url     : https://prove2.me/submissions/533b05ea-1b69-475d-b5c9-d31056ede226

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]
namespace GlobalTheory.CompanionTheory.LogAlgPf
theorem _root_.solution {u : S[X]} {d : ℕ} (hu : u.natDegree ≤ d) (N : ℕ) :
    (large₂ N u).natDegree ≤ d * N := by
  unfold large₂
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have e : (-1 : S[X]) ^ k * (k.factorial : S[X]) * dv (k + 1) u =
      C ((-1) ^ k * (k.factorial : S) * algebraMap ℚ S (((k + 1).factorial : ℚ)⁻¹)) * u ^ (k + 1) := by
    unfold dv
    rw [Algebra.smul_def, Polynomial.algebraMap_apply, map_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  rw [e]
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  have hk' : k + 1 ≤ N := Finset.mem_range.1 hk
  calc (k + 1) * u.natDegree ≤ N * d := Nat.mul_le_mul hk' hu
    _ = d * N := Nat.mul_comm _ _
end GlobalTheory.CompanionTheory.LogAlgPf
