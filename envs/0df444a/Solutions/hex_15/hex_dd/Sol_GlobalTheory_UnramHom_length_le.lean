-- Prove2me | solution 1 for GlobalTheory.UnramHom.length_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:08:34.207691+00:00
-- url     : https://prove2.me/submissions/d94276c9-e1a5-468d-b3f9-9d087b3537a8

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_c9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassHost
import Definitions.hex_b5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexDvdClassNumber
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open GlobalTheory GlobalTheory.UnramHom
variable {O M G Γ : Type} [CommRing O] [AddCommGroup M] [Module O M] [Group G] [CommGroup Γ]
namespace GlobalTheory.UnramHom
theorem _root_.solution {l : ℕ} (hl : l.Prime) (hu : ∀ p : ℕ, p.Prime → p ≠ l → IsUnit (p : O)) (L : ℕ∞)
    (hL : Module.length O (Submodule.torsionBy O M (l : O)) ≤ L) (π : G →* Γ) (hπ : Function.Surjective π) (n : ℕ) :
    n ≠ 0 → ∀ N : Subgroup Γ, N.index = n → ∀ C : Submodule O (G → M), (∀ f ∈ C, ∀ a b, f (a * b) = f a + f b) →
      (∀ f ∈ C, ∀ a, π a ∈ N → f a = 0) → Module.length O C ≤ L * (padicValNat l n : ℕ∞) := by
  have := Fact.mk hl
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn N hN C hadd hker
  by_cases h1 : n = 1
  · have hT : N = ⊤ := Subgroup.index_eq_one.1 (hN.trans h1)
    have : C = ⊥ := (Submodule.eq_bot_iff _).2 fun f hf => funext fun a => hker f hf a (hT ▸ trivial)
    subst this
    simp
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
  have := Fact.mk hp
  have : N.FiniteIndex := ⟨hN ▸ hn⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Γ ⧸ N) p (hN ▸ hpn :)
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨a, rfl⟩ := hπ y
  let N' : Subgroup Γ := (Subgroup.zpowers (π a : Γ ⧸ N)).comap (QuotientGroup.mk' N)
  have hi : p * N'.index = n := by
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N), ← hx, ← Nat.card_zpowers,
      Subgroup.card_mul_index, ← hN]
    rfl
  have hi0 : N'.index ≠ 0 := fun h => hn (by rw [← hi, h, mul_zero])
  have hlt : N'.index < n := by
    rw [← hi]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hi0) hp.one_lt
  let ev : C →ₗ[O] M := (LinearMap.proj a).comp C.subtype
  let C' : Submodule O (G → M) := (LinearMap.ker ev).map C.subtype
  have hC' := ih _ hlt hi0 N' rfl C' (by rintro _ ⟨f, -, rfl⟩; exact hadd f f.2) (by
    rintro _ ⟨f, hf, rfl⟩ b ⟨k, hk⟩
    have hf' : asHom f.1 (hadd f f.2) a = 1 := congrArg Multiplicative.ofAdd (LinearMap.mem_ker.1 hf)
    have h2 : π ((a ^ k)⁻¹ * b) ∈ N := by
      rw [map_mul, map_inv, map_zpow]
      exact QuotientGroup.eq.1 hk
    have h3 : asHom f.1 (hadd f f.2) ((a ^ k)⁻¹ * b) = 1 := congrArg Multiplicative.ofAdd (hker f f.2 _ h2)
    rw [map_mul, map_inv, map_zpow, hf', one_zpow, inv_one, one_mul] at h3
    exact congrArg Multiplicative.toAdd h3)
  have hk : Module.length O (LinearMap.ker ev) = Module.length O C' :=
    (Submodule.equivMapOfInjective _ C.injective_subtype _).length_eq
  have hr : LinearMap.range ev ≤ Submodule.torsionBy O M (p : O) := by
    rintro _ ⟨f, rfl⟩
    have h2 : π (a ^ p) ∈ N := by
      rw [← QuotientGroup.eq_one_iff, map_pow, QuotientGroup.mk_pow, ← hx, pow_orderOf_eq_one]
    have h3 : asHom f.1 (hadd f f.2) (a ^ p) = 1 := congrArg Multiplicative.ofAdd (hker f f.2 _ h2)
    rw [map_pow] at h3
    rw [Submodule.mem_torsionBy_iff, Nat.cast_smul_eq_nsmul]
    exact congrArg Multiplicative.toAdd h3
  have hsum : Module.length O C = Module.length O (LinearMap.ker ev) + Module.length O (LinearMap.range ev) :=
    Module.length_eq_add_of_exact (LinearMap.ker ev).subtype ev.rangeRestrict (Submodule.injective_subtype _)
      ev.surjective_rangeRestrict (by
        rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have hr' := Module.length_le_of_injective (Submodule.inclusion hr) (Submodule.inclusion_injective hr)
  rw [hsum, hk, ← hi, padicValNat.mul hp.ne_zero hi0, Nat.cast_add, mul_add, add_comm (L * _)]
  refine add_le_add hC' (hr'.trans ?_)
  by_cases hpl : p = l
  · subst hpl
    rwa [padicValNat_self, Nat.cast_one, mul_one]
  · have : Submodule.torsionBy O M (p : O) = ⊥ := (Submodule.eq_bot_iff _).2 fun m hm =>
      ((hu p hp hpl).smul_eq_zero).1 ((Submodule.mem_torsionBy_iff _ _).1 hm)
    rw [this]
    simp
end GlobalTheory.UnramHom
