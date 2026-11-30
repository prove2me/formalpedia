-- Prove2me | Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
-- name    : GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:45:26.870798+00:00
-- url     : https://prove2.me/theorems/ff277b0a-aa93-5680-8278-eb3927145a93
-- title:
--   Isomorphism
-- statement:
--   Definitions and structural lemmas for Isomorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Isomorphism.lean

import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Mathlib
import Definitions.hex_78.hex_7c.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_IsoPGroup
import Definitions.hex_7d.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TransferOfCompSubtype
import Theorems.hex_05.hex_dc.Thm_GroundTheory_LocalField_Abstract_Abelianization_lift_injective_of_ker_le
import Theorems.hex_42.hex_cf.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_galRestrict
import Theorems.hex_18.hex_04.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_of_isPGroup
import Theorems.hex_28.hex_e4.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_verlagerung
import Theorems.hex_ae.hex_9a.Thm_GroundTheory_LocalField_Abstract_coe_norm_of_mem
import Theorems.hex_66.hex_a1.Thm_GroundTheory_LocalField_Abstract_fixedModule_anti
import Theorems.hex_56.hex_ca.Thm_GroundTheory_LocalField_Abstract_map_transfer
import Theorems.hex_1f.hex_29.Thm_GroundTheory_LocalField_Abstract_normTateZero_mk
import Theorems.hex_ca.hex_2b.Thm_GroundTheory_LocalField_Abstract_relIndex_fixedOpen_eq_index

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.LocalField.Abstract
open ProfiniteInteger MulAction
section Transfer
theorem transfer_of_comp_subtype {Γ : Type*} [Group Γ] (H : Subgroup Γ) [H.FiniteIndex] (g : Γ) :
    ((Abelianization.of : Γ →* Abelianization Γ).comp H.subtype).transfer g =
      Abelianization.of g ^ H.index :=
  _root_.P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f H g
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
theorem map_verlagerung {K K' L : OpenSubgroup G} [((L : Subgroup G).subgroupOf K).Normal]
    [((L : Subgroup G).subgroupOf K').Normal] (hK'K : K' ≤ K)
    (g : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) :
    Abelianization.map (galRestrict (K := K) (L := L) (K' := K') (L' := L) hK'K le_rfl)
        (verlagerung hK'K g) =
      Abelianization.of g ^ (galRestrict (K := K) (L := L) (K' := K') (L' := L) hK'K le_rfl).range.index := by
  rw [verlagerung, map_transfer, ← transfer_of_comp_subtype]
  have e : (Abelianization.map (galRestrict (K := K) (L := L) (K' := K') (L' := L) hK'K le_rfl)).comp
      ((Abelianization.of).comp
        (MonoidHom.ofInjective (galRestrict_injective (L := L) hK'K)).symm.toMonoidHom) =
      (Abelianization.of).comp
        (galRestrict (K := K) (L := L) (K' := K') (L' := L) hK'K le_rfl).range.subtype := by
    refine MonoidHom.ext fun h => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Abelianization.map_of,
      MonoidHom.comp_apply, Subgroup.coe_subtype]
    congr 1
    have := congrArg Subtype.val
      ((MonoidHom.ofInjective (galRestrict_injective (L := L) hK'K)).apply_symm_apply h)
    rw [MonoidHom.ofInjective_apply] at this
    exact this
  rw [e]
end Transfer
namespace ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  {D : ClassFieldData G A}
section General
variable {K L : OpenSubgroup G} (hLK : L ≤ K) [((L : Subgroup G).subgroupOf K).Normal]
  (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
theorem reciprocity_fixedOpen_sylow {p : ℕ} [Fact p.Prime]
    (P : Sylow p ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)) :
    Function.Surjective (D.reciprocity (le_fixedOpen hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K))) hax) ∧
      (D.reciprocity (le_fixedOpen hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K))) hax).ker ≤
        commutator (((fixedOpen hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)) : OpenSubgroup G) : Subgroup G) ⧸
          (L : Subgroup G).subgroupOf ((fixedOpen hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)) : OpenSubgroup G) : Subgroup G)) :=
  reciprocity_of_isPGroup hax _ (le_fixedOpen hLK _) rfl
    (P.isPGroup'.of_equiv (galFixedEquiv hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K))).symm)
theorem reciprocity_surjective : Function.Surjective (D.reciprocity hLK hax) := by
  classical
  intro x
  by_contra hx
  set R := (D.reciprocity hLK hax).range with hR
  have hxR : x ∉ R := fun h => hx (MonoidHom.mem_range.1 h)
  set y : tateZero A (K : Subgroup G) (L : Subgroup G) ⧸ R := (x : _ ⧸ R) with hy
  have hy1 : y ≠ 1 := fun h => hxR ((QuotientGroup.eq_one_iff x).1 h)
  obtain ⟨p, hp, hpy⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hy1)
  have := Fact.mk hp
  let P : Sylow p ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) := Classical.arbitrary _
  have hMK : ((fixedOpen hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)) : OpenSubgroup G) : Subgroup G) ≤ K :=
    fun _ h => fixedOpen_le hLK _ h
  obtain ⟨hs, -⟩ := reciprocity_fixedOpen_sylow (D := D) hLK hax P

  have hyP : y ^ (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)).index = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨t, ht⟩ := hs ((⟨a, fixedModule_anti hMK a.2⟩ :
      fixedModule A ((fixedOpen hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)) : OpenSubgroup G) : Subgroup G)) :
        tateZero A _ (L : Subgroup G))
    have e := D.reciprocity_galRestrict hax hLK (le_fixedOpen hLK _) (fixedOpen_le hLK _) le_rfl t
    rw [ht, normTateZero_mk] at e
    have hn : norm A (K : Subgroup G) ((fixedOpen hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)) : OpenSubgroup G) : Subgroup G)
        ⟨a, fixedModule_anti hMK a.2⟩ = a ^ (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)).index := by
      apply Subtype.ext
      rw [coe_norm_of_mem hMK a.2, relIndex_fixedOpen_eq_index, SubgroupClass.coe_pow]
    rw [hn, QuotientGroup.mk_pow] at e
    rw [hy, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨_, e⟩
  exact Sylow.not_dvd_index P (hpy.trans (orderOf_dvd_of_pow_eq_one hyP))
theorem ker_reciprocity_le_commutator :
    (D.reciprocity hLK hax).ker ≤ commutator ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) := by
  classical
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  by_contra h1
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 h1)
  have := Fact.mk hp
  let P : Sylow p ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) := Classical.arbitrary _
  obtain ⟨-, hk⟩ := reciprocity_fixedOpen_sylow (D := D) hLK hax P
  have hinj := Abelianization.lift_injective_of_ker_le _ hk
  have hv := D.reciprocity_verlagerung hax (le_fixedOpen hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K)))
    (fixedOpen_le hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K))) σ
  rw [hσ, map_one] at hv
  have hv1 : verlagerung (L := L) (fixedOpen_le hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K))) σ = 1 :=
    hinj (by rw [hv, map_one])
  have hmap := map_verlagerung (fixedOpen_le hLK (P : Subgroup ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K))) σ
  rw [hv1, map_one, range_galRestrict_fixedOpen] at hmap
  exact Sylow.not_dvd_index P (hpd.trans (orderOf_dvd_of_pow_eq_one hmap.symm))
variable (D) in

noncomputable def reciprocityAb :
    Abelianization ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) →*
      tateZero A (K : Subgroup G) (L : Subgroup G) :=
  Abelianization.lift (D.reciprocity hLK hax)
theorem reciprocityAb_bijective : Function.Bijective (D.reciprocityAb hLK hax) := by
  refine ⟨Abelianization.lift_injective_of_ker_le _ (ker_reciprocity_le_commutator hLK hax),
    fun x => ?_⟩
  obtain ⟨q, hq⟩ := reciprocity_surjective (D := D) hLK hax x
  exact ⟨Abelianization.of q, hq⟩
variable (D) in

noncomputable def reciprocityAbEquiv :
    Abelianization ((K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) ≃*
      tateZero A (K : Subgroup G) (L : Subgroup G) :=
  MulEquiv.ofBijective _ (reciprocityAb_bijective (D := D) hLK hax)
end General
section Squares
variable (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
end Squares
section Unramified
variable {K L : OpenSubgroup G} (hLK : L ≤ K) [((L : Subgroup G).subgroupOf K).Normal]
  (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
end Unramified
end ClassFieldData
end GroundTheory.LocalField.Abstract


