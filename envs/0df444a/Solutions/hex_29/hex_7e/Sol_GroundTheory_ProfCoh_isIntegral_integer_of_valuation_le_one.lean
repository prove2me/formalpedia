-- Prove2me | solution 1 for GroundTheory.ProfCoh.isIntegral_integer_of_valuation_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:57:56.086467+00:00
-- url     : https://prove2.me/submissions/c3f99834-8010-46c4-9961-ad5b44e29da9

import Mathlib
import Definitions.hex_f1.hex_db.Def_GroundTheory_GlobalFields_SUnits
import Definitions.hex_c5.hex_72.Def_GroundTheory_GlobalFields_KummerTheory_Unramified
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_d1.hex_84.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnitsDefs
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_01.hex_56.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_SUnits
import Theorems.hex_a4.hex_c7.Thm_GroundTheory_ProfCoh_exists_mul_pow_le_one
import Theorems.hex_cf.hex_dd.Thm_GroundTheory_ProfCoh_mem_placesOver_iff
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum CategoryTheory
universe u
variable {F : Type u} [Field F] [NumberField F] {L : Type u} [Field L] [NumberField L] [Algebra F L]
variable (S : Set (HeightOneSpectrum (𝓞 F)))
namespace GroundTheory.ProfCoh
theorem _root_.solution {x : L}
    (h : ∀ w ∉ placesOver (L := L) S, w.valuation L x ≤ 1) : IsIntegral (S.integer F) x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · exact isIntegral_zero
  have hT : (Support (𝓞 L) x).Finite := Support.finite (𝓞 L) x
  have hTS : ∀ w ∈ Support (𝓞 L) x, underPlace (F := F) w ∈ S := fun w hw => by
    by_contra hn
    exact (not_lt.2 (h w fun hm => hn (mem_placesOver_iff.1 hm))) hw
  let V : Finset (HeightOneSpectrum (𝓞 F)) := hT.toFinset.image underPlace
  let π : HeightOneSpectrum (𝓞 F) → 𝓞 F := fun v =>
    (Global.SUnit.exists_pow_classNumber_eq_span v).choose
  let t : Fˣ := ∏ v ∈ V, Global.SUnit.placeUnit v
  have htS : t ∈ S.unit F := Subgroup.prod_mem _ fun v hv => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    exact Global.SUnit.placeUnit_mem S (hTS w (hT.mem_toFinset.1 hw))
  have ht₀ : (t : F) = algebraMap (𝓞 F) F (∏ v ∈ V, π v) := by
    simp only [t, Units.coe_prod, map_prod]
    rfl
  have hπ : ∀ v, π v ∈ v.asIdeal := fun v => by
    have h1 : π v ∈ Ideal.span {π v} := Ideal.mem_span_singleton_self _
    rw [← (Global.SUnit.exists_pow_classNumber_eq_span v).choose_spec.2] at h1
    exact Ideal.pow_le_self Fintype.card_ne_zero h1
  have hwt : ∀ w ∈ Support (𝓞 L) x, w.valuation L (algebraMap F L t) < 1 := by
    intro w hw
    have hv : underPlace w ∈ V := Finset.mem_image_of_mem _ (hT.mem_toFinset.2 hw)
    have hmem : ∏ v ∈ V, π v ∈ (underPlace (F := F) w).asIdeal := by
      rw [← Finset.mul_prod_erase V π hv]
      exact Ideal.mul_mem_right _ _ (hπ _)
    have hmem' : algebraMap (𝓞 F) (𝓞 L) (∏ v ∈ V, π v) ∈ w.asIdeal := hmem
    rw [ht₀, ← IsScalarTower.algebraMap_apply (𝓞 F) F L,
      IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, valuation_of_algebraMap]
    exact (intValuation_lt_one_iff_mem w _).2 hmem'
  have hwt1 : ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L (algebraMap F L t) ≤ 1 := by
    intro w
    rw [ht₀, ← IsScalarTower.algebraMap_apply (𝓞 F) F L,
      IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L]
    exact w.valuation_le_one _
  have ht0 : algebraMap F L t ≠ 0 := (map_ne_zero _).2 t.ne_zero
  have hN : ∀ w : HeightOneSpectrum (𝓞 L), ∃ N : ℕ, w ∈ Support (𝓞 L) x →
      w.valuation L x * w.valuation L (algebraMap F L t) ^ N ≤ 1 := by
    intro w
    by_cases hw : w ∈ Support (𝓞 L) x
    · obtain ⟨N, hN⟩ := exists_mul_pow_le_one ((map_ne_zero (w.valuation L)).2 ht0) (hwt w hw)
        ((map_ne_zero (w.valuation L)).2 hx0)
      exact ⟨N, fun _ => hN⟩
    · exact ⟨0, fun h => absurd h hw⟩
  choose Nw hNw using hN
  let N := ∑ w ∈ hT.toFinset, Nw w
  let y := algebraMap F L t ^ N * x
  have hy : ∀ w : HeightOneSpectrum (𝓞 L), w.valuation L y ≤ 1 := by
    intro w
    simp only [y, map_mul, map_pow]
    by_cases hw : w ∈ Support (𝓞 L) x
    · have hle : Nw w ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (hT.mem_toFinset.2 hw)
      rw [mul_comm]
      exact (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' (hwt1 w) hle)).trans
        (hNw w hw)
    · have hx1 : w.valuation L x ≤ 1 := not_lt.1 hw
      exact mul_le_one' (pow_le_one₀ zero_le (hwt1 w)) hx1
  obtain ⟨b, hb⟩ := mem_integers_of_valuation_le_one (R := 𝓞 L) L y hy
  have hyI : IsIntegral (S.integer F) y := by
    rw [← hb]
    exact (RingOfIntegers.isIntegral_coe b).tower_top
  have hc : (((t⁻¹ ^ N : Fˣ)) : F) ∈ S.integer F := fun v hv =>
    (Subgroup.pow_mem _ (inv_mem htS) N v hv).le
  have hxy : x = algebraMap (S.integer F) L ⟨_, hc⟩ * y := by
    change x = algebraMap F L (((t⁻¹ ^ N : Fˣ)) : F) * (algebraMap F L t ^ N * x)
    rw [← mul_assoc, ← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
      inv_pow, inv_mul_cancel, Units.val_one, map_one, one_mul]
  rw [hxy]
  exact isIntegral_algebraMap.mul hyI
end GroundTheory.ProfCoh
