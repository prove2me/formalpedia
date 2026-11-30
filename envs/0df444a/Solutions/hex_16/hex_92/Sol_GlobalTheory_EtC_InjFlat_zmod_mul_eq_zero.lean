-- Prove2me | solution 1 for GlobalTheory.EtC.InjFlat.zmod_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:23:46.86575+00:00
-- url     : https://prove2.me/submissions/15f525c4-3b23-4730-acd9-cbada29caee9

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_29.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqZeroOfSmulEqZero
import Definitions.hex_df.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSectionsOfInjectiveZmodEtaleSheaf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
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
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.InjFlat
namespace GlobalTheory.EtC.InjFlat
theorem _root_.solution (q d e : ℕ) [NeZero q] (hde : d * e = q) (z : ZMod q) (hz : (e : ZMod q) * z = 0) :
    ∃ c : ZMod q, z = c * d := by
  have hq : q ≠ 0 := NeZero.ne q
  have he : e ≠ 0 := by rintro rfl; simp at hde; exact hq hde.symm
  have h1 : q ∣ e * z.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, hz]
  have h1' : e * d ∣ e * z.val := by rw [mul_comm e d, hde]; exact h1
  obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero he)).mp h1'
  refine ⟨k, ?_⟩
  rw [← ZMod.natCast_zmod_val z, hk, Nat.cast_mul, mul_comm]
end GlobalTheory.EtC.InjFlat
