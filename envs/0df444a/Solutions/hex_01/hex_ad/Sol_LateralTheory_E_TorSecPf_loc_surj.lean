-- Prove2me | solution 1 for LateralTheory.E.TorSecPf.loc_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:59:06.788797+00:00
-- url     : https://prove2.me/submissions/4034518f-097e-43d1-a833-f73c21c75a4e

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_14.hex_9b.Def_Development_EtaleCohomology_EtaleSheaves_TorSecPf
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
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorSecPf
variable {S : Type} [CommRing S] (u v : S) {w : S}
namespace LateralTheory.E.TorSecPf
theorem _root_.solution (hw : u * v = w) (ρ : Localization.Away u →+* Localization.Away w)
    (hρ : ∀ a, ρ (algebraMap S _ a) = algebraMap S _ a) (z : Localization.Away w) :
    ∃ (n : ℕ) (y : Localization.Away u), algebraMap S _ v ^ n * z = ρ y := by
  subst hw
  obtain ⟨n, a, h⟩ := IsLocalization.Away.surj (u * v) z
  refine ⟨n, algebraMap S _ a * IsLocalization.Away.invSelf u ^ n, ?_⟩
  have hu : algebraMap S (Localization.Away (u * v)) u * ρ (IsLocalization.Away.invSelf u) = 1 := by
    rw [← hρ, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul, map_pow, hρ, ← h]
  simp only [map_mul, mul_pow]
  calc algebraMap S _ v ^ n * z = algebraMap S _ v ^ n * z * (algebraMap S (Localization.Away (u * v)) u * ρ (IsLocalization.Away.invSelf u)) ^ n := by
        rw [hu, one_pow, mul_one]
    _ = _ := by ring
end LateralTheory.E.TorSecPf
