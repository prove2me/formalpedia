-- Prove2me | solution 1 for GroundTheory.ProfCoh.cdp_le_cdp_closedSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:48.130325+00:00
-- url     : https://prove2.me/submissions/2a5680f2-cc9f-4b2f-8eb1-6f1eccac5f58

import Mathlib
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_33.hex_02.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_9e.hex_0b.Thm_GroundTheory_ProfCoh_Supernatural_exp_ofNat
import Theorems.hex_e4.hex_19.Thm_GroundTheory_ProfCoh_Supernatural_ofNat_dvd_ofNat
import Theorems.hex_21.hex_5c.Thm_GroundTheory_ProfCoh_Supernatural_ofNat_one
import Theorems.hex_22.hex_3c.Thm_GroundTheory_ProfCoh_cdp_le_iff
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_7f.hex_a5.Thm_GroundTheory_ProfCoh_cohomologyRes_comp_cohomologyCores
import Theorems.hex_6f.hex_86.Thm_GroundTheory_ProfCoh_exists_cohomologyRes_eq_zero
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_f9.hex_b2.Thm_GroundTheory_ProfCoh_primaryComponent_cohomology_eq_bot_of_cdp_lt
import Theorems.hex_52.hex_ea.Thm_GroundTheory_ProfCoh_primaryComponent_eq_bot_iff
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_2c.hex_2c.Thm_GroundTheory_ProfCoh_superIndex_dvd_of_le
import Theorems.hex_41.hex_4d.Thm_GroundTheory_ProfCoh_superIndex_of_isOpen
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.Supernatural.exp_ofNat
attribute [local simp] GroundTheory.ProfCoh.Supernatural.ofNat_one
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {p : ℕ} (hp : p.Prime) {H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hdvd : ¬ Supernatural.ofNat p ∣ superIndex H) :
    cdp p G ≤ cdp p H := by
  rw [cdp_le_iff]
  intro A _ hA q hq
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
    cases q with
    | zero => simp at hq
    | succ q => exact ⟨q, rfl⟩
  have h0 := primaryComponent_cohomology_eq_bot_of_cdp_lt (Rep.res H.subtype A) hA hq
  rw [primaryComponent_eq_bot_iff] at h0 ⊢
  rintro x ⟨k, hk⟩
  have h1 : (cohomologyRes A H (q' + 1)).hom x = 0 :=
    h0 _ ⟨k, by rw [← map_nsmul, hk, map_zero]⟩
  obtain ⟨U, hUo, hHU, hU⟩ := exists_cohomologyRes_eq_zero A hH q' x h1
  let U' : OpenSubgroup G := ⟨U, hUo⟩
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
  have hUne : U.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hndvd : ¬ p ∣ U.index := by
    intro hpU
    apply hdvd
    have h2 : superIndex U ∣ superIndex H := superIndex_dvd_of_le hHU
    rw [superIndex_of_isOpen hUo] at h2
    exact ((Supernatural.ofNat_dvd_ofNat hp.ne_zero hUne).2 hpU).trans h2
  have hU' : (cohomologyRes A (U' : Subgroup G) (q' + 1)).hom x = 0 := hU
  have h2 : U.index • x = 0 := by
    have := congrArg (fun φ => φ.hom x) (cohomologyRes_comp_cohomologyCores U' A (q' + 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hU', map_zero] at this
    exact this.symm
  have hcop : Nat.Coprime (p ^ k) U.index :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hndvd)
  have h3 : addOrderOf x ∣ Nat.gcd (p ^ k) U.index :=
    Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero hk) (addOrderOf_dvd_of_nsmul_eq_zero h2)
  rw [hcop.gcd_eq_one, Nat.dvd_one] at h3
  exact AddMonoid.addOrderOf_eq_one_iff.1 h3
end GroundTheory.ProfCoh
