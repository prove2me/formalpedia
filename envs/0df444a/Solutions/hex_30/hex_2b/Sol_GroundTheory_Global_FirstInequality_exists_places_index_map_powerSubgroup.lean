-- Prove2me | solution 1 for GroundTheory.Global.FirstInequality.exists_places_index_map_powerSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:34.707326+00:00
-- url     : https://prove2.me/submissions/d9fcd58f-a0e1-415b-b591-30277320c596

import Mathlib
import Definitions.hex_12.hex_11.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerKernel
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
import Definitions.hex_12.hex_c7.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma
import Theorems.hex_bc.hex_ef.Thm_GroundTheory_Global_KummerIndex_relIndex_powerSubgroup_eq_pow
import Theorems.hex_6d.hex_17.Thm_GroundTheory_Global_FirstInequality_comap_sUnitsToSIdeles_powerSubgroup_union
import Theorems.hex_1d.hex_30.Thm_GroundTheory_Global_KummerIndex_card_add_one_eq
import Theorems.hex_11.hex_1e.Thm_GroundTheory_Global_FirstInequality_exists_places_unitsPowAt
import Theorems.hex_92.hex_a0.Thm_GroundTheory_Global_IdeleGroup_index_map_mul_index_comap
import Theorems.hex_fe.hex_0b.Thm_GroundTheory_Global_IdeleGroup_powerSubgroup_le_sIdeles
import Theorems.hex_42.hex_d6.Thm_GroundTheory_Global_IdeleGroup_sup_sIdeles_eq_top_of_subset
import Theorems.hex_13.hex_76.Thm_GroundTheory_Global_KummerIndex_exists_localClass_eq
import Theorems.hex_81.hex_1f.Thm_GroundTheory_Global_SUnit_index_range_powMonoidHom
import Theorems.hex_3a.hex_0b.Thm_GroundTheory_Global_index_range_powMonoidHom
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh IdeleGroup
open GroundTheory.Global.KummerIndex
variable {K : Type*} [Field K] [NumberField K] {p : ℕ}
universe u
variable {K : Type u} [Field K] [NumberField K] [Fact p.Prime] [HasEnoughRootsOfUnity K p]
namespace GroundTheory.Global.KummerIndex
namespace _root_.GroundTheory.Global.FirstInequality
theorem _root_.solution
    (hFI : FirstInequality.{u}) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hpS : ∀ v, (p : 𝓞 K) ∈ v.asIdeal → v ∈ S)
    (hJ : (diagonal K).range ⊔ sIdeles (S : Set (HeightOneSpectrum (𝓞 K))) = ⊤)
    {a : Kˣ} (ha : a ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (hap : a ∉ unitsPow K p) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), Disjoint S T ∧
      T.card + 1 = S.card + Fintype.card (InfinitePlace K) ∧
      (∀ v ∈ T, a ∈ unitsPowIn K p (v.adicCompletion K)) ∧
      ((powerSubgroup p (S : Set (HeightOneSpectrum (𝓞 K))) (T : Set (HeightOneSpectrum (𝓞 K)))).map
        (IdeleClassGroup.mk K)).index = p := by
  classical
  obtain ⟨T, hST, haT, hidx, hker⟩ := hFI.exists_places_unitsPowAt S hpS ha
  have hcard := card_add_one_eq S T ha hap haT hidx hker
  refine ⟨T, hST, hcard, haT, ?_⟩
  have hpT : ∀ v ∈ T, (p : 𝓞 K) ∉ v.asIdeal := fun v hv h ↦
    Finset.disjoint_right.1 hST hv (hpS v h)
  have hsurj := exists_localClass_eq S T hST hpT hidx
  set S' : Set (HeightOneSpectrum (𝓞 K)) := (S : Set (HeightOneSpectrum (𝓞 K))) ∪ T with hS'
  have hJ' : (diagonal K).range ⊔ sIdeles S' = ⊤ :=
    sup_sIdeles_eq_top_of_subset Set.subset_union_left hJ
  set W := (powerSubgroup p (S : Set (HeightOneSpectrum (𝓞 K))) (T : Set (HeightOneSpectrum (𝓞 K)))).subgroupOf
    (sIdeles S')
  have hle : powerSubgroup p (S : Set (HeightOneSpectrum (𝓞 K))) (T : Set (HeightOneSpectrum (𝓞 K))) ≤
      sIdeles S' :=
    powerSubgroup_le_sIdeles _ _ p
  have hmap : W.map (sIdelesToIdeleClassGroup S') =
      (powerSubgroup p (S : Set (HeightOneSpectrum (𝓞 K))) (T : Set (HeightOneSpectrum (𝓞 K)))).map
        (IdeleClassGroup.mk K) := by
    rw [sIdelesToIdeleClassGroup, ← Subgroup.map_map, Subgroup.subgroupOf_map_subtype,
      inf_of_le_left hle]
  have hW : W.index = p ^ (2 * (S.card + Fintype.card (InfinitePlace K))) :=
    relIndex_powerSubgroup_eq_pow S T hpS
  have hcardS' : Nat.card S' = S.card + T.card := by
    rw [hS', ← Finset.coe_union, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_union_of_disjoint hST]
  have hE : (W.comap (sUnitsToSIdeles S')).index =
      p ^ (Fintype.card (InfinitePlace K) + (S.card + T.card)) := by
    rw [hFI.comap_sUnitsToSIdeles_powerSubgroup_union S T hST hpS hJ hsurj,
      SUnit.index_range_powMonoidHom, hcardS']
  have h := index_map_mul_index_comap S' hJ' W
  rw [hmap, hE, hW] at h
  have h2 : 2 * (S.card + Fintype.card (InfinitePlace K)) =
      1 + (Fintype.card (InfinitePlace K) + (S.card + T.card)) := by omega
  rw [h2, pow_add p 1, pow_one] at h
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos _) h
end _root_.GroundTheory.Global.FirstInequality
end GroundTheory.Global.KummerIndex
