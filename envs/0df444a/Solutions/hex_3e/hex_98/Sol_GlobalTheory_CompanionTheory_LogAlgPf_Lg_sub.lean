-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAlgPf.Lg_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:35:25.346698+00:00
-- url     : https://prove2.me/submissions/f9abe32b-8e81-4a9a-8e8d-99bdc7e7ea0b

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]
namespace GlobalTheory.CompanionTheory.LogAlgPf
theorem _root_.solution {T : Subring S} {u : S} (h : DP T u) {N M : ℕ} (hNM : N ≤ M) :
    ∃ c ∈ T, large₂ M u - large₂ N u = (N.factorial : S) * c := by
  induction M, hNM using Nat.le_induction with
  | base => exact ⟨0, T.zero_mem, by simp⟩
  | succ M hM ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial hM
    refine ⟨c + (-1) ^ M * (d : S) * dv (M + 1) u,
      T.add_mem hc (T.mul_mem (T.mul_mem (T.pow_mem (T.neg_mem T.one_mem) _) (natCast_mem T d)) (h _)), ?_⟩
    have e2 : large₂ (M + 1) u = large₂ M u + (-1) ^ M * (M.factorial : S) * dv (M + 1) u := by
      unfold large₂
      rw [Finset.sum_range_succ]
    rw [e2, hd]
    push_cast
    linear_combination e
end GlobalTheory.CompanionTheory.LogAlgPf
