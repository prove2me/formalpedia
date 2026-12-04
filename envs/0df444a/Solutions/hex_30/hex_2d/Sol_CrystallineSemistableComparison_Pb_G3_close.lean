-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:00:06.466116+00:00
-- url     : https://prove2.me/submissions/651b938e-99ba-4f2f-a895-e3ecd451fde2

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_14.hex_64.Thm_CrystallineSemistableComparison_Pb_G3_res_frob
import Theorems.hex_92.hex_c1.Thm_CrystallineSemistableComparison_Pb_G3_pow_close
import Theorems.hex_46.hex_ec.Thm_CrystallineSemistableComparison_Pb_G3_exists_teichmuller_close
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] :
    ∃ N : ℕ, ∀ x : OK l K, ‖((okToOC l K x ^ l ^ N - PreTilt.untilt (r.s (r.ρ x)) : OC l) : ℂ_[l])‖ ≤ ‖(l : ℂ_[l])‖ := by
  obtain ⟨f, hf, hfz⟩ := res_frob r
  obtain ⟨c, hc1, hc⟩ := exists_teichmuller_close r
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  have hl : (l : ℂ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hl) hc1
  have hN : ∀ (M : ℕ) (z : r.k), z ^ l ^ (f * M) = z := by
    intro M z
    induction M with
    | zero => simp
    | succ M ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hfz]
  have hjN : j ≤ l ^ (f * j) :=
    (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le.trans (Nat.pow_le_pow_right (Fact.out : l.Prime).pos (Nat.le_mul_of_pos_left j hf))
  refine ⟨f * j, fun x => ?_⟩
  have ht : PreTilt.untilt (r.s (r.ρ x)) ^ l ^ (f * j) = PreTilt.untilt (r.s (r.ρ x)) := by
    rw [← map_pow, ← map_pow, hN]
  have hp := pow_close (okToOC l K x) (PreTilt.untilt (r.s (r.ρ x))) c (hc x) (f * j)
  rw [ht] at hp
  refine hp.trans (max_le le_rfl ?_)
  exact (pow_le_pow_of_le_one hc0 hc1.le hjN).trans hj.le
end CrystallineSemistableComparison.Pb.G3
