-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAlgPf.map_Lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:37:03.660013+00:00
-- url     : https://prove2.me/submissions/e7f61dae-f05e-4df1-b3e0-29b81df83036

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
import Theorems.hex_3f.hex_54.Thm_GlobalTheory_CompanionTheory_LogAlgPf_map_dv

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
theorem _root_.solution {S' : Type*} [CommRing S'] [Algebra ℚ S'] (f : S →+* S') (N : ℕ) (x : S) :
    f (large₂ N x) = large₂ N (f x) := by
  unfold large₂
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_dv]
end GlobalTheory.CompanionTheory.LogAlgPf
