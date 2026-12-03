-- Prove2me | Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:56:38.593173+00:00
-- url     : https://prove2.me/theorems/92945495-d060-5119-b828-2bef6fb75c3a
-- title:
--   Exists Frame Of Has Signature
-- statement:
--   Definitions and structural lemmas for Exists Frame Of Has Signature, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsFrameOfHasSignature.lean

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_13.hex_f0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureExists
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_cc.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsBisExtra
import Definitions.hex_ec.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InclEIntMem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_c7.hex_e1.Thm_Formalism_UG_P_adelstabL_lower
import Theorems.hex_5c.hex_34.Thm_Formalism_UG_P_adelstab_incl_C
import Theorems.hex_c8.hex_e6.Thm_Formalism_UG_P_levelafC_mem
import Theorems.hex_a5.hex_a4.Thm_Formalism_UG_P_levelafC_mul
import Theorems.hex_d7.hex_7e.Thm_Formalism_UG_P_levelaf_denom
import Theorems.hex_7d.hex_99.Thm_Formalism_UG_P_sig_data
import Theorems.hex_53.hex_9b.Thm_Formalism_UG_P_signature_exists
import Theorems.hex_62.hex_cc.Thm_GlobalTheory_SublatticeFacts_main
import Theorems.hex_12.hex_23.Thm_GlobalTheory_VectorInclusion_lamAf_fg
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_VectorInclusion_main
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open NumberField Matrix IsDedekindDomain Formalism.MainNotions.S Formalism.UG
open scoped TensorProduct
namespace GlobalTheory.AutInhab
section Cong
variable {A : Type} [CommRing A] {S : Subring A} {n : Type} [Fintype n] [DecidableEq n]
theorem natCast_smul_mem (Λ : Submodule S (n → A)) (m : ℕ) {y : n → A} (hy : y ∈ Λ) : (m : A) • y ∈ Λ := by
  rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hy m
def congSub (Λ : Submodule S (n → A)) (g : ℕ) : Subgroup (GL n A) where
  carrier := {x | x ∈ stabGL Λ ∧ ∀ y ∈ Λ, ∃ z ∈ Λ, ((x : Matrix n n A) - 1) *ᵥ y = (g : A) • z}
  one_mem' := ⟨one_mem _, fun y _ => ⟨0, zero_mem _, by simp⟩⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, fun y hy => ?_⟩
    obtain ⟨z, hz, e⟩ := ha' _ ((hb y).1 hy)
    obtain ⟨z', hz', e'⟩ := hb' y hy
    refine ⟨z + z', add_mem hz hz', ?_⟩
    rw [smul_add, ← e, ← e', Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
    congr 1
    rw [Units.val_mul, Matrix.sub_mul, Matrix.one_mul]; abel
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, fun y hy => ?_⟩
    obtain ⟨z, hz, e⟩ := ha' _ (((stabGL Λ).inv_mem ha y).1 hy)
    refine ⟨-z, neg_mem hz, ?_⟩
    rw [smul_neg, ← e, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec]
    congr 1
    rw [Matrix.sub_mul, Matrix.one_mul, Units.mul_inv]; abel
theorem congSub_mul_le (Λ : Submodule S (n → A)) (g h : ℕ) : congSub Λ (g * h) ≤ congSub Λ g := by
  rintro x ⟨hx, hx'⟩
  refine ⟨hx, fun y hy => ?_⟩
  obtain ⟨z, hz, e⟩ := hx' y hy
  exact ⟨(h : A) • z, natCast_smul_mem Λ h hz, by rw [e, smul_smul, Nat.cast_mul]⟩
theorem conj_mem_congSub (Λ : Submodule S (n → A)) (x : GL n A) {M N : ℕ} (hN : IsUnit (N : A))
    (hx : ∀ y ∈ Λ, (M : A) • (x : Matrix n n A) *ᵥ y ∈ Λ)
    (hx' : ∀ y ∈ Λ, (N : A) • ((x⁻¹ : GL n A) : Matrix n n A) *ᵥ y ∈ Λ) (g : ℕ)
    {k : GL n A} (hk : k ∈ congSub Λ (N * (g * M))) : x * k * x⁻¹ ∈ congSub Λ g := by
  have key : ∀ k ∈ congSub Λ (N * (g * M)), ∀ y ∈ Λ, ∃ z ∈ Λ,
      (((x * k * x⁻¹ : GL n A) : Matrix n n A) - 1) *ᵥ y = (g : A) • z := by
    rintro k ⟨-, hk⟩ y hy
    obtain ⟨z, hz, e⟩ := hk _ (hx' y hy)
    refine ⟨_, hx z hz, ?_⟩
    rw [Matrix.mulVec_smul, Nat.cast_mul, mul_smul, hN.smul_left_cancel] at e
    have e1 : ((x * k * x⁻¹ : GL n A) : Matrix n n A) - 1 =
        (x : Matrix n n A) * (((k : Matrix n n A) - 1) * ((x⁻¹ : GL n A) : Matrix n n A)) := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Units.mul_inv, Units.val_mul, Units.val_mul,
        Matrix.mul_assoc]
    rw [e1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, Nat.cast_mul, mul_smul]
  have into : ∀ k ∈ congSub Λ (N * (g * M)), ∀ y ∈ Λ, ((x * k * x⁻¹ : GL n A) : Matrix n n A) *ᵥ y ∈ Λ := by
    intro k hk y hy
    obtain ⟨z, hz, e⟩ := key k hk y hy
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at e
    rw [e]; exact add_mem (natCast_smul_mem Λ g hz) hy
  refine ⟨fun y => ⟨into k hk y, fun h => ?_⟩, key k hk⟩
  have := into k⁻¹ (inv_mem hk) _ h
  rwa [Matrix.mulVec_mulVec, ← Units.val_mul, show x * k⁻¹ * x⁻¹ * (x * k * x⁻¹) = 1 by group,
    Units.val_one, Matrix.one_mulVec] at this
theorem exists_denom (Λ : Submodule S (n → A)) (hfg : Λ.FG)
    (habs : ∀ v : n → A, ∃ N : ℕ, 1 ≤ N ∧ (N : A) • v ∈ Λ) (X : Matrix n n A) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ y ∈ Λ, (N : A) • X *ᵥ y ∈ Λ := by
  first
  | exact @_root_.GlobalTheory.SublatticeFacts.main
  | exact _root_.GlobalTheory.SublatticeFacts.main
  | (apply _root_.GlobalTheory.SublatticeFacts.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.SublatticeFacts.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.SublatticeFacts.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.SublatticeFacts.main ..)
@[reducible] def congBasis (Λ : Submodule S (n → A)) (hfg : Λ.FG)
    (habs : ∀ v : n → A, ∃ N : ℕ, 1 ≤ N ∧ (N : A) • v ∈ Λ) (hu : ∀ N : ℕ, 1 ≤ N → IsUnit (N : A))
    (H : Subgroup (GL n A)) : GroupFilterBasis H where
  sets := {U | ∃ g : ℕ, 1 ≤ g ∧ U = ((congSub Λ g).subgroupOf H : Set H)}
  nonempty := ⟨_, 1, le_rfl, rfl⟩
  inter_sets := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    refine ⟨_, ⟨g * h, Nat.mul_pos hg hh, rfl⟩, fun x hx => ⟨congSub_mul_le Λ g h hx, ?_⟩⟩
    rw [mul_comm] at hx
    exact congSub_mul_le Λ h g hx
  one' := by
    rintro _ ⟨g, -, rfl⟩
    exact one_mem _
  mul' := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨_, ⟨g, hg, rfl⟩, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_mem ha hb
  inv' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, fun a ha => inv_mem ha⟩
  conj' := by
    rintro x _ ⟨g, hg, rfl⟩
    obtain ⟨M, hM, hx⟩ := exists_denom Λ hfg habs ((x : GL n A) : Matrix n n A)
    obtain ⟨N, hN, hx'⟩ := exists_denom Λ hfg habs (((x : GL n A)⁻¹ : GL n A) : Matrix n n A)
    exact ⟨_, ⟨N * (g * M), Nat.mul_pos hN (Nat.mul_pos hg hM), rfl⟩,
      fun k hk => conj_mem_congSub Λ (x : GL n A) (hu N hN) hx hx' g hk⟩
end Cong
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
theorem isUnit_natCast (N : ℕ) (hN : 1 ≤ N) : IsUnit (N : E ⊗[F] Af F) := by
  have : IsUnit (N : E) := IsUnit.mk0 _ (Nat.cast_ne_zero.2 (by omega))
  simpa using this.map (inclE (F := F) (Af F))
theorem lamAf_fg (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.FG) : (lamAf (F := F) L).FG := by
  first
  | exact @_root_.GlobalTheory.VectorInclusion.main
  | exact _root_.GlobalTheory.VectorInclusion.main
  | (apply _root_.GlobalTheory.VectorInclusion.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.VectorInclusion.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.VectorInclusion.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.VectorInclusion.main ..)
theorem exists_nat_multiple (d : 𝓞 F) (hd : d ≠ 0) : ∃ N : ℕ, 1 ≤ N ∧ ∃ d' : 𝓞 F, d' * d = N := by
  have h := Ideal.absNorm_mem (Ideal.span {d})
  obtain ⟨d', hd'⟩ := Ideal.mem_span_singleton'.1 h
  refine ⟨_, Nat.pos_of_ne_zero ?_, d', hd'⟩
  rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact hd
theorem levelafC_natCast (N : ℕ) : Formalism.UG.P.levelafC (F := F) E (N : 𝓞 F) = (N : E ⊗[F] Af F) := by
  rw [← Formalism.UG.P.adelstab_incl_C, map_natCast, map_natCast]
theorem lamAf_absorbs (L : Submodule (𝓞 E) (Fin n → E)) (hL : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (v : Fin n → E ⊗[F] Af F) : ∃ N : ℕ, 1 ≤ N ∧ (N : E ⊗[F] Af F) • v ∈ lamAf (F := F) L := by
  classical
  obtain ⟨c, hc, h⟩ := Formalism.UG.P.adelstabL_lower (F := F) L hL
  choose d hd0 hd using fun i => Formalism.UG.P.levelaf_denom (v i)
  have hD : ∀ i, Formalism.UG.P.levelafC E (∏ j, d j) * v i ∈ IntAf F E := by
    intro i
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Formalism.UG.P.levelafC_mul, mul_assoc]
    exact mul_mem (Formalism.UG.P.levelafC_mem _) (hd i)
  obtain ⟨N, hN, d', e⟩ := exists_nat_multiple (c * ∏ j, d j)
    (mul_ne_zero hc (Finset.prod_ne_zero_iff.2 fun i _ => hd0 i))
  refine ⟨N, hN, ?_⟩
  have h1 := h (fun i => Formalism.UG.P.levelafC E d' * (Formalism.UG.P.levelafC E (∏ j, d j) * v i))
    fun i => mul_mem (Formalism.UG.P.levelafC_mem _) (hD i)
  have h2 : (N : E ⊗[F] Af F) • v = fun i => Formalism.UG.P.levelafC E c *
      (Formalism.UG.P.levelafC E d' * (Formalism.UG.P.levelafC E (∏ j, d j) * v i)) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, ← levelafC_natCast, ← e, Formalism.UG.P.levelafC_mul, Formalism.UG.P.levelafC_mul]
    ring
  rw [h2]
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩
@[reducible] def adelicBasis (L : Submodule (𝓞 E) (Fin n → E))
    (hs : Submodule.span E (L : Set (Fin n → E)) = ⊤) (hL : L.FG)
    (H : Subgroup (GL (Fin n) (E ⊗[F] Af F))) : GroupFilterBasis H :=
  congBasis (lamAf (F := F) L) (lamAf_fg L hL) (lamAf_absorbs L hs) isUnit_natCast H
end Adelic
section Real
variable {n : ℕ}
def signEquiv (ε : Fin n → Bool) :
    Fin (Finset.univ.filter fun a => ε a = true).card ⊕ Fin (Finset.univ.filter fun a => ε a = false).card ≃ Fin n :=
  (Equiv.sumCongr
    (Fintype.equivFinOfCardEq (Fintype.card_subtype fun a => ε a = true)).symm
    (Fintype.equivFinOfCardEq (α := {a // ¬ ε a = true}) (by rw [Fintype.card_subtype]; simp)).symm).trans
    (Equiv.sumCompl fun a => ε a = true)
theorem Jm_submatrix (ε : Fin n → Bool) :
    (Formalism.REAL.Jm ε).submatrix (signEquiv ε) (signEquiv ε) = Jpq _ _ := by
  have h1 : ∀ a, ε (signEquiv ε (Sum.inl a)) = true := fun a =>
    ((Fintype.equivFinOfCardEq (Fintype.card_subtype fun a => ε a = true)).symm a).2
  have h2 : ∀ a, ¬ ε (signEquiv ε (Sum.inr a)) = true := fun a =>
    ((Fintype.equivFinOfCardEq (α := {a // ¬ ε a = true}) (by rw [Fintype.card_subtype]; simp)).symm a).2
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Formalism.REAL.Jm, Jpq, Matrix.diagonal_apply, Matrix.one_apply, h1, h2]
  split_ifs <;> simp
theorem exists_frame_of_hasSignature {G : Matrix (Fin n) (Fin n) ℂ} (ε : Fin n → Bool)
    (h : HasSignature G (Finset.univ.filter fun a => ε a = true).card
      (Finset.univ.filter fun a => ε a = false).card) :
    ∃ P : Matrix (Fin n) (Fin n) ℂ, IsUnit P ∧ Pᴴ * G * P = Formalism.REAL.Jm ε := by
  obtain ⟨-, Q, hQ⟩ := Formalism.UG.P.sig_data G _ _ h
  set e := signEquiv ε
  have hP : (Q.submatrix id e.symm)ᴴ * G * Q.submatrix id e.symm = Formalism.REAL.Jm ε := by
    have : (Q.submatrix id e.symm)ᴴ * G * Q.submatrix id e.symm = (Qᴴ * G * Q).submatrix e.symm e.symm := by
      ext i j; simp [Matrix.mul_apply]
    rw [this, hQ, ← Jm_submatrix, Matrix.submatrix_submatrix]
    simp [e]
  refine ⟨_, ?_, hP⟩
  refine IsUnit.of_mul_eq_one_right (Formalism.REAL.Jm ε * ((Q.submatrix id e.symm)ᴴ * G)) ?_
  rw [Matrix.mul_assoc, hP, Formalism.REAL.Jm_mul_self]
def firstSigns (n p : ℕ) : Fin n → Bool := fun a => decide ((a : ℕ) < p)
theorem card_firstSigns_true {p q : ℕ} (h : n = p + q) :
    (Finset.univ.filter fun a => firstSigns n p a = true).card = p := by
  have : (Finset.univ.filter fun a => firstSigns n p a = true) = Finset.univ.filter fun a : Fin n => (a : ℕ) < p := by
    ext a; simp [firstSigns]
  rw [this, Fin.card_filter_val_lt]
  omega
theorem card_firstSigns_false {p q : ℕ} (h : n = p + q) :
    (Finset.univ.filter fun a => firstSigns n p a = false).card = q := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun a => firstSigns n p a = true)
  rw [card_firstSigns_true h, Finset.card_univ, Fintype.card_fin] at h1
  simp only [Bool.not_eq_true] at h1
  omega
theorem exists_frame {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsHerm (starRingEnd ℂ) G) (hd : IsUnit G.det) :
    ∃ (ε : Fin n → Bool) (P : Matrix (Fin n) (Fin n) ℂ), IsUnit P ∧ Pᴴ * G * P = Formalism.REAL.Jm ε := by
  obtain ⟨p, q, h⟩ := Formalism.UG.P.signature_exists _ G hG hd
  have hn : n = p + q := by simpa using (Formalism.UG.P.sig_data G p q h).1
  refine ⟨firstSigns n p, exists_frame_of_hasSignature _ ?_⟩
  rwa [card_firstSigns_true hn, card_firstSigns_false hn]
end Real
section Inst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def embOver (E : Type) [Field E] [NumberField E] [Algebra F E] (v : InfinitePlace F) : E →+* ℂ :=
  letI : Algebra F ℂ := v.embedding.toAlgebra
  (IsAlgClosed.lift (R := F) (S := E) (M := ℂ)).toRingHom
theorem embOver_algebraMap (E : Type) [Field E] [NumberField E] [Algebra F E] (v : InfinitePlace F) (a : F) :
    embOver E v (algebraMap F E a) = v.embedding a :=
  letI : Algebra F ℂ := v.embedding.toAlgebra
  (IsAlgClosed.lift (R := F) (S := E) (M := ℂ)).commutes a
theorem isHerm_map (cm : Formalism.BasicNotions.CMData F E) {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
    (hJ : IsHerm (starRingEnd E) J) (φ : E →+* ℂ) : IsHerm (starRingEnd ℂ) (J.map φ) := by
  ext i j
  have h : star (J j i) = J i j := congrFun (congrFun hJ i) j
  show starRingEnd ℂ (φ (J j i)) = φ (J i j)
  rw [← h, cm.cmUnram.2.1]
theorem isUnit_det_map {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hd : J.det ≠ 0) (φ : E →+* ℂ) :
    IsUnit (J.map φ).det := by
  have := (IsUnit.mk0 _ hd).map φ
  rwa [RingHom.map_det] at this
def ofFrames (cm : Formalism.BasicNotions.CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E)
    (hJ : IsHerm (starRingEnd E) J) (hd : J.det ≠ 0) (L : Submodule (𝓞 E) (Fin n → E))
    (hs : Submodule.span E (L : Set (Fin n → E)) = ⊤) (hL : L.FG)
    (hdual : ∀ x : Fin n → E, x ∈ L ↔ ∀ y ∈ L, hform (starRingEnd E) J y x ∈ (algebraMap (𝓞 E) E).range)
    (ε : InfinitePlace F → Fin n → Bool) (φ : InfinitePlace F → (E →+* ℂ))
    (hφ : ∀ v (a : F), φ v (algebraMap F E a) = v.embedding a)
    (P : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ) (hP : ∀ v, IsUnit (P v))
    (hPJ : ∀ v, (P v)ᴴ * J.map (φ v) * P v = Formalism.REAL.Jm (ε v)) : AutInst :=
  { F := F, E := E, cm := cm, n := n, J := J, J_herm := hJ, J_det := hd
    L := L, L_span := hs, L_fg := hL, L_dual := hdual
    ε := ε, φ := φ, φ_over := hφ, P := P, P_unit := hP, P_spec := hPJ
    topf := (adelicBasis L hs hL (UPts cm.sig J (Af F))).topology
    topf_group := (adelicBasis L hs hL (UPts cm.sig J (Af F))).isTopologicalGroup
    topf_open := fun g hg => by
      letI := (adelicBasis L hs hL (UPts cm.sig J (Af F))).topology
      haveI := (adelicBasis L hs hL (UPts cm.sig J (Af F))).isTopologicalGroup
      exact Subgroup.isOpen_of_mem_nhds ((congSub (lamAf (F := F) L) g).subgroupOf (UPts cm.sig J (Af F)))
        ((adelicBasis L hs hL (UPts cm.sig J (Af F))).mem_nhds_one ⟨g, hg, rfl⟩)
    topf_basis := fun U hU => by
      obtain ⟨_, ⟨g, hg, rfl⟩, h⟩ := (adelicBasis L hs hL (UPts cm.sig J (Af F))).nhds_one_hasBasis.mem_iff.1 hU
      exact ⟨g, hg, h⟩ }
def ofLattice (cm : Formalism.BasicNotions.CMData F E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E)
    (hJ : IsHerm (starRingEnd E) J) (hd : J.det ≠ 0) (L : Submodule (𝓞 E) (Fin n → E))
    (hs : Submodule.span E (L : Set (Fin n → E)) = ⊤) (hL : L.FG)
    (hdual : ∀ x : Fin n → E, x ∈ L ↔ ∀ y ∈ L, hform (starRingEnd E) J y x ∈ (algebraMap (𝓞 E) E).range) :
    AutInst :=
  have h := fun v : InfinitePlace F =>
    exists_frame (isHerm_map cm hJ (embOver E v)) (isUnit_det_map hd (embOver E v))
  ofFrames cm n J hJ hd L hs hL hdual (fun v => (h v).choose) (embOver E) (embOver_algebraMap E)
    (fun v => (h v).choose_spec.choose) (fun v => (h v).choose_spec.choose_spec.1)
    (fun v => (h v).choose_spec.choose_spec.2)
def LiesOver (I : AutInst) (F E : Type) [fF : Field F] [fE : Field E] [sE : StarRing E] [aFE : Algebra F E] : Prop :=
  I.F = F ∧ I.E = E ∧ HEq I.fF fF ∧ HEq I.fE fE ∧ HEq I.sE sE ∧ HEq I.aFE aFE
def signMat (E : Type) [Field E] {n : ℕ} (ε : Fin n → Bool) : Matrix (Fin n) (Fin n) E :=
  Matrix.diagonal fun a => if ε a then 1 else -1
def intLat (E : Type) [Field E] [NumberField E] (n : ℕ) : Submodule (𝓞 E) (Fin n → E) :=
  Submodule.span (𝓞 E) (Set.range (Pi.basisFun E (Fin n)))
theorem mem_intLat {n : ℕ} (x : Fin n → E) : x ∈ intLat E n ↔ ∀ i, x i ∈ (algebraMap (𝓞 E) E).range := by
  rw [intLat, Module.Basis.mem_span_iff_repr_mem]
  simp
theorem intLat_span (n : ℕ) : Submodule.span E (intLat E n : Set (Fin n → E)) = ⊤ := by
  rw [intLat, Submodule.span_span_of_tower]
  exact (Pi.basisFun E (Fin n)).span_eq
theorem intLat_fg (n : ℕ) : (intLat E n).FG := Submodule.fg_span (Set.finite_range _)
theorem signMat_isHerm {n : ℕ} (ε : Fin n → Bool) : IsHerm (starRingEnd E) (signMat E ε) := by
  ext i j
  by_cases h : i = j
  · subst h; by_cases h : ε i <;> simp [cT, signMat, h]
  · simp [cT, signMat, h, Ne.symm h]
theorem signMat_det {n : ℕ} (ε : Fin n → Bool) : (signMat E ε).det ≠ 0 := by
  rw [signMat, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs <;> simp
theorem signMat_map {n : ℕ} (ε : Fin n → Bool) (φ : E →+* ℂ) : (signMat E ε).map φ = Formalism.REAL.Jm ε := by
  rw [signMat, Matrix.diagonal_map (map_zero φ), Formalism.REAL.Jm]
  congr 1
  funext a
  split_ifs <;> simp
theorem hform_signMat {n : ℕ} (ε : Fin n → Bool) (y x : Fin n → E) :
    hform (starRingEnd E) (signMat E ε) y x = ∑ i, star (y i) * (if ε i then 1 else -1) * x i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [signMat, Ne.symm hj]) (by simp)]
  simp [signMat, starRingEnd_apply]
theorem intLat_dual {n : ℕ} (ε : Fin n → Bool) (x : Fin n → E) : x ∈ intLat E n ↔
    ∀ y ∈ intLat E n, hform (starRingEnd E) (signMat E ε) y x ∈ (algebraMap (𝓞 E) E).range := by
  have hsg : ∀ i, (if ε i then 1 else -1 : E) ∈ (algebraMap (𝓞 E) E).range := fun i => by
    split_ifs
    · exact one_mem _
    · exact neg_mem (one_mem _)
  rw [mem_intLat]
  refine ⟨fun hx y hy => ?_, fun h i => ?_⟩
  · rw [hform_signMat]
    refine sum_mem fun i _ => mul_mem (mul_mem ?_ (hsg i)) (hx i)
    obtain ⟨s, hs⟩ := (mem_intLat y).1 hy i
    exact ⟨⟨star (s : E), s.2.map (starRingEnd E).toIntAlgHom⟩, by rw [← hs]; rfl⟩
  · have h1 := h (Pi.single i 1) (Submodule.subset_span ⟨i, by simp⟩)
    rw [hform_signMat, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h1
    have h2 := mul_mem (hsg i) h1
    have h3 : (if ε i then 1 else -1 : E) * (star ((Pi.single i 1 : Fin n → E) i) * (if ε i then 1 else -1) * x i)
        = x i := by
      split_ifs <;> simp
    rwa [h3] at h2
def ofSigns (cm : Formalism.BasicNotions.CMData F E) {n : ℕ} (ε : Fin n → Bool) : AutInst :=
  ofFrames cm n (signMat E ε) (signMat_isHerm ε) (signMat_det ε) (intLat E n) (intLat_span n) (intLat_fg n)
    (intLat_dual ε) (fun _ => ε) (embOver E) (embOver_algebraMap E) (fun _ => 1) (fun _ => isUnit_one)
    (fun v => by rw [signMat_map]; simp)
def ofSignature (cm : Formalism.BasicNotions.CMData F E) (p q : ℕ) : AutInst := ofSigns cm (firstSigns (p + q) p)
end Inst
end GlobalTheory.AutInhab


