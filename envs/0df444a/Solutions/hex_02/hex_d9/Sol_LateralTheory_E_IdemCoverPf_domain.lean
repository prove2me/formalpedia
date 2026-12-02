-- Prove2me | solution 1 for LateralTheory.E.IdemCoverPf.domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T15:54:56.202161+00:00
-- url     : https://prove2.me/submissions/da2af972-2bed-4942-ac8b-ddb592db7ca3

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
import Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
import Theorems.hex_51.hex_f6.Thm_LateralTheory_E_IdemCoverPf_one_sub_E_mul
import Theorems.hex_18.hex_8a.Thm_LateralTheory_E_IdemCoverPf_ann_alg
import Theorems.hex_0a.hex_c8.Thm_LateralTheory_E_IdemCoverPf_frac
import Theorems.hex_d2.hex_8b.Thm_LateralTheory_E_IdemCoverPf_zero_of_E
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
open CategoryTheory
open LateralTheory LateralTheory.E LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
variable {C}
variable (r : Ideal (D C)) [r.IsPrime]
local notation "L" => Localization.AtPrime r
namespace LateralTheory.E.IdemCoverPf
theorem _root_.solution : IsDomain L := by
  have key : ∀ a b : C, algebraMap (D C) L (algebraMap C (D C) (a * b)) = 0 →
      algebraMap (D C) L (algebraMap C (D C) a) = 0 ∨ algebraMap (D C) L (algebraMap C (D C) b) = 0 := by
    intro a b h
    obtain ⟨⟨t, ht⟩, h0⟩ := (IsLocalization.map_eq_zero_iff r.primeCompl L _).1 h
    have h1 := ann_alg t (a * b) h0
    have hm : t * (1 - Ei (a * b)) ∈ r := h1 ▸ r.zero_mem
    have h2 : 1 - Ei (a * b) ∈ r := (Ideal.IsPrime.mem_or_mem inferInstance hm).resolve_left ht
    rw [one_sub_E_mul] at h2
    have hne : ∀ c : C, 1 - Ei c ∈ r → Ei c ∉ r := fun c h3 h4 =>
      (Ideal.IsPrime.ne_top inferInstance) (r.eq_top_iff_one.2 (by simpa using r.add_mem h3 h4))
    rcases Ideal.IsPrime.mem_or_mem inferInstance h2 with h3 | h3
    · exact Or.inl (zero_of_E r a (hne a h3))
    · exact Or.inr (zero_of_E r b (hne b h3))
  haveI : NoZeroDivisors L := ⟨fun {x y} hxy => by
    obtain ⟨a, b, hb, hx⟩ := frac r x
    obtain ⟨a', b', hb', hy⟩ := frac r y
    have : algebraMap (D C) L (algebraMap C (D C) (a * a')) = 0 := by
      rw [map_mul, map_mul, ← hx, ← hy]
      calc x * _ * (y * _) = x * y * (algebraMap (D C) L (algebraMap C (D C) b) *
          algebraMap (D C) L (algebraMap C (D C) b')) := by ring
        _ = 0 := by rw [hxy, zero_mul]
    rcases key a a' this with h | h
    · left; rw [← hx] at h; exact hb.mul_left_eq_zero.1 h
    · right; rw [← hy] at h; exact hb'.mul_left_eq_zero.1 h⟩
  exact NoZeroDivisors.to_isDomain L
end LateralTheory.E.IdemCoverPf
