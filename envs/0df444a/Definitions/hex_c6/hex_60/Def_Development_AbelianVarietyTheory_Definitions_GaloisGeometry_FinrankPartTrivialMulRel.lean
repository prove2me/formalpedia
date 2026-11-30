-- Prove2me | Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FinrankPartTrivialMulRel
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FinrankPartTrivialMulRel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:33:02.185033+00:00
-- url     : https://prove2.me/theorems/c6604d78-ee35-5330-b453-95e0e51603a5
-- title:
--   Finrank Part Trivial Mul Rel
-- statement:
--   Definitions and structural lemmas for Finrank Part Trivial Mul Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FinrankPartTrivialMulRel.lean

import Mathlib
import Definitions.hex_22.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocallyCompactSpaceOfIsClosed
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_27.Thm_Formalism_IndefR_Mult_mem_part
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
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
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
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
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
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
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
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
open GlobalTheory.Mt.Adelic
namespace GlobalTheory.HkPart
section Fix
variable {E G V : Type} [Field E] [Group G] [AddCommGroup V] [Module E V]
def fix (π : Representation E G V) (K : Subgroup G) : Submodule E V :=
  Representation.invariants (π.comp K.subtype)
variable (π : Representation E G V) {K : Subgroup G}
theorem mem_fix {v : V} : v ∈ fix π K ↔ ∀ k ∈ K, π k v = v :=
  by rw [fix, Representation.mem_invariants]; exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.2⟩
theorem apply_eq_of_coset {v : V} (hv : v ∈ fix π K) {x y : G} (h : (x : G ⧸ K) = y) :
    π x v = π y v := by
  rw [QuotientGroup.eq] at h
  rw [show y = x * (x⁻¹ * y) by group, map_mul, Module.End.mul_apply, (mem_fix π).1 hv _ h]
theorem sum_mem_fix {n : ℕ} {z : Fin n → G} (hz : IsHeckeFam K z) {v : V} (hv : v ∈ fix π K) :
    (∑ i, π (z i) v) ∈ fix π K := by
  rw [mem_fix]
  intro k hk
  let F : G ⧸ K → V := fun y => π y.out v
  have hF : ∀ x : G, π x v = F (x : G ⧸ K) := fun x =>
    apply_eq_of_coset π hv (QuotientGroup.out_eq' (x : G ⧸ K)).symm
  rw [map_sum]
  calc ∑ i, π k (π (z i) v) = ∑ i, F ((k * z i : G) : G ⧸ K) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Module.End.mul_apply, ← map_mul, hF]
    _ = ∑ i, F ((z i : G) : G ⧸ K) := sum_heckeFam hz F hk
    _ = ∑ i, π (z i) v := Finset.sum_congr rfl fun i _ => (hF _).symm
def op {n : ℕ} {z : Fin n → G} (hz : IsHeckeFam K z) : Module.End E (fix π K) :=
  (∑ i, π (z i)).restrict fun v hv => by
    rw [LinearMap.sum_apply]; exact sum_mem_fix π hz hv
theorem coe_op {n : ℕ} {z : Fin n → G} (hz : IsHeckeFam K z) (v : fix π K) :
    ((op π hz v : fix π K) : V) = ∑ i, π (z i) v := by
  simp [op, LinearMap.restrict_apply]
theorem isHeckeFam_one (K : Subgroup G) : IsHeckeFam K (fun _ : Fin 1 => (1 : G)) := by
  intro k hk
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [mul_one]
  exact QuotientGroup.eq.2 (by simpa using hk)
theorem op_one : op π (isHeckeFam_one K) = LinearMap.id := by
  ext v
  simp [coe_op]
end Fix
section Part
variable {E G V M M' M'' : Type} [Field E] [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup M] [Module E M] [AddCommGroup M'] [Module E M'] [AddCommGroup M''] [Module E M'']
variable (E) in

abbrev HeckeRel (K : Subgroup G) (M : Type) [AddCommGroup M] [Module E M] : Type :=
  ∀ ⦃n : ℕ⦄ (z : Fin n → G), IsHeckeFam K z → Module.End E M → Prop
def HeckeRel.ofFun {K : Subgroup G} (t : ∀ {n : ℕ} (z : Fin n → G), IsHeckeFam K z → Module.End E M) :
    HeckeRel E K M :=
  fun _ z hz T => T = t z hz
def part (π : Representation E G V) (K : Subgroup G) (R : HeckeRel E K M) :
    Submodule E (fix π K →ₗ[E] M) where
  carrier := {φ | ∀ ⦃n : ℕ⦄ (z : Fin n → G) (hz : IsHeckeFam K z) (T : Module.End E M),
    R z hz T → φ ∘ₗ op π hz = T ∘ₗ φ}
  add_mem' {a b} ha hb n z hz T hT := by
    rw [LinearMap.add_comp, LinearMap.comp_add, ha z hz T hT, hb z hz T hT]
  zero_mem' n z hz T hT := by simp
  smul_mem' c a ha n z hz T hT := by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, ha z hz T hT]
variable {π : Representation E G V} {K : Subgroup G} {R : HeckeRel E K M}
theorem mem_part {φ : fix π K →ₗ[E] M} : φ ∈ part π K R ↔
    ∀ ⦃n : ℕ⦄ (z : Fin n → G) (hz : IsHeckeFam K z) (T : Module.End E M), R z hz T → φ ∘ₗ op π hz = T ∘ₗ φ :=
  Iff.rfl
theorem mem_part_iff_apply {φ : fix π K →ₗ[E] M} : φ ∈ part π K R ↔
    ∀ ⦃n : ℕ⦄ (z : Fin n → G) (hz : IsHeckeFam K z) (T : Module.End E M), R z hz T →
      ∀ v, φ (op π hz v) = T (φ v) := by
  refine ⟨fun h n z hz T hT v => LinearMap.congr_fun (h z hz T hT) v, fun h n z hz T hT => ?_⟩
  ext v
  exact h z hz T hT v
theorem part_apply_op (φ : part π K R) {n : ℕ} {z : Fin n → G} {hz : IsHeckeFam K z} {T : Module.End E M}
    (hT : R z hz T) (v : fix π K) : (φ : fix π K →ₗ[E] M) (op π hz v) = T ((φ : fix π K →ₗ[E] M) v) :=
  mem_part_iff_apply.1 φ.2 z hz T hT v
def Intertw (R : HeckeRel E K M) (R' : HeckeRel E K M') (f : M →ₗ[E] M') : Prop :=
  ∀ ⦃n : ℕ⦄ (z : Fin n → G) (hz : IsHeckeFam K z) (T' : Module.End E M'), R' z hz T' →
    ∃ T, R z hz T ∧ f ∘ₗ T = T' ∘ₗ f
variable (π) in

def map {R : HeckeRel E K M} {R' : HeckeRel E K M'} (f : M →ₗ[E] M') (hf : Intertw R R' f) :
    part π K R →ₗ[E] part π K R' where
  toFun φ := ⟨f ∘ₗ (φ : fix π K →ₗ[E] M), fun _ z hz T' hT' => by
    obtain ⟨T, hT, e⟩ := hf z hz T' hT'
    rw [LinearMap.comp_assoc, mem_part.1 φ.2 z hz T hT, ← LinearMap.comp_assoc, e, LinearMap.comp_assoc]⟩
  map_add' a b := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' c a := Subtype.ext (LinearMap.comp_smul _ _ _)
@[simp] theorem coe_map {R' : HeckeRel E K M'} (f : M →ₗ[E] M') (hf : Intertw R R' f) (φ : part π K R) :
    ((map π f hf φ : part π K R') : fix π K →ₗ[E] M') = f ∘ₗ (φ : fix π K →ₗ[E] M) := rfl
def Commutes (R : HeckeRel E K M) (f : Module.End E M) : Prop :=
  ∀ ⦃n : ℕ⦄ (z : Fin n → G) (hz : IsHeckeFam K z) (T : Module.End E M), R z hz T → f ∘ₗ T = T ∘ₗ f
theorem Commutes.intertw {f : Module.End E M} (hf : Commutes R f) : Intertw R R f :=
  fun _ z hz T hT => ⟨T, hT, hf z hz T hT⟩
variable (π) in

def endo (f : Module.End E M) (hf : Commutes R f) : Module.End E (part π K R) :=
  map π f hf.intertw
@[simp] theorem coe_endo (f : Module.End E M) (hf : Commutes R f) (φ : part π K R) :
    ((endo π f hf φ : part π K R) : fix π K →ₗ[E] M) = f ∘ₗ (φ : fix π K →ₗ[E] M) := rfl
variable (π) in

def partRep {Γ : Type} [Group Γ] (ρ : Representation E Γ M) (hρ : ∀ γ, Commutes R (ρ γ)) :
    Representation E Γ (part π K R) where
  toFun γ := endo π (ρ γ) (hρ γ)
  map_one' := by
    ext φ : 1
    exact Subtype.ext (by ext v; simp)
  map_mul' a b := by
    ext φ : 1
    exact Subtype.ext (by simp [LinearMap.comp_assoc]; rfl)
@[simp] theorem coe_partRep {Γ : Type} [Group Γ] (ρ : Representation E Γ M) (hρ : ∀ γ, Commutes R (ρ γ)) (γ : Γ)
    (φ : part π K R) :
    ((partRep π ρ hρ γ φ : part π K R) : fix π K →ₗ[E] M) = ρ γ ∘ₗ (φ : fix π K →ₗ[E] M) := rfl
instance [FiniteDimensional E (fix π K)] [FiniteDimensional E M] : FiniteDimensional E (part π K R) :=
  inferInstance
end Part
section Pi
variable {E G V ι : Type} [Field E] [Group G] [AddCommGroup V] [Module E V] [DecidableEq ι]
  {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module E (M i)] {K : Subgroup G}
def piRel (R : ∀ i, HeckeRel E K (M i)) : HeckeRel E K (∀ i, M i) :=
  fun _ z hz T => ∃ Ts : ∀ i, Module.End E (M i), (∀ i, R i z hz (Ts i)) ∧
    T = LinearMap.pi fun i => Ts i ∘ₗ LinearMap.proj i
variable (π : Representation E G V) (R : ∀ i, HeckeRel E K (M i))
def partPi (hR : ∀ i {n : ℕ} (z : Fin n → G) (hz : IsHeckeFam K z), ∃ T, R i z hz T) :
    part π K (piRel R) ≃ₗ[E] ∀ i, part π K (R i) where
  toFun φ i := ⟨LinearMap.proj i ∘ₗ (φ : fix π K →ₗ[E] ∀ i, M i), by
    rw [mem_part_iff_apply]
    intro n z hz T hT v
    classical
    let Ts : ∀ j, Module.End E (M j) := Function.update (fun j => (hR j z hz).choose) i T
    have hTs : ∀ j, R j z hz (Ts j) := by
      intro j
      by_cases h : j = i
      · subst h; simpa [Ts] using hT
      · simpa [Ts, h] using (hR j z hz).choose_spec
    have := part_apply_op φ (T := LinearMap.pi fun j => Ts j ∘ₗ LinearMap.proj j) ⟨Ts, hTs, rfl⟩ v
    have := congrFun this i
    simpa [Ts] using this⟩
  invFun ψ := ⟨LinearMap.pi fun i => ((ψ i : part π K (R i)) : fix π K →ₗ[E] M i), by
    rw [mem_part_iff_apply]
    rintro n z hz T ⟨Ts, hTs, rfl⟩ v
    funext i
    simpa using part_apply_op (ψ i) (hTs i) v⟩
  map_add' a b := by ext i : 1; exact Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' c a := by ext i : 1; exact Subtype.ext (LinearMap.comp_smul _ _ _)
  left_inv φ := by
    apply Subtype.ext
    ext v i
    rfl
  right_inv ψ := by
    funext i
    apply Subtype.ext
    ext v
    rfl
end Pi
section Transport
variable {E' E : Type} [Field E'] [Field E]
def Tr (_ι : E' ≃+* E) (V : Type) : Type := V
variable (ι : E' ≃+* E) {V : Type} [AddCommGroup V] [Module E V]
instance : AddCommGroup (Tr ι V) := inferInstanceAs (AddCommGroup V)
instance : Module E' (Tr ι V) := Module.compHom V (ι : E' →+* E)
def Tr.of : V ≃+ Tr ι V := AddEquiv.refl V
variable {G : Type} [Group G]
def trRep (π : Representation E G V) : Representation E' G (Tr ι V) where
  toFun g :=
    { toFun := fun v => Tr.of ι (π g ((Tr.of ι).symm v))
      map_add' := fun v w => (π g).map_add v w
      map_smul' := fun c v => (π g).map_smul (ι c) v }
  map_one' := by ext v; simp [Tr.of]; rfl
  map_mul' a b := by
    ext v
    change Tr.of ι (π (a * b) _) = Tr.of ι (π a (π b _))
    rw [map_mul]; rfl
end Transport
section Inhabitant
variable {E G M : Type} [Field E] [Group G] [AddCommGroup M] [Module E M] (K : Subgroup G)
variable (E) in

def mulRel (M : Type) [AddCommGroup M] [Module E M] : HeckeRel E K M :=
  fun n _ _ T => T = (n : E) • LinearMap.id
variable (E) in

def zeroRel (M : Type) [AddCommGroup M] [Module E M] : HeckeRel E K M :=
  fun _ _ _ T => T = 0
theorem fix_trivial : fix (Representation.trivial E G E) K = ⊤ :=
  eq_top_iff.2 fun v _ => (mem_fix _).2 fun _ _ => rfl
theorem op_trivial {n : ℕ} {z : Fin n → G} (hz : IsHeckeFam K z) :
    op (Representation.trivial E G E) hz = (n : E) • LinearMap.id := by
  ext v
  simp [coe_op, Finset.sum_const, Finset.card_univ]
theorem part_trivial_mulRel : part (Representation.trivial E G E) K (mulRel E K M) = ⊤ := by
  refine eq_top_iff.2 fun φ _ => mem_part.2 fun n z hz T hT => ?_
  rw [op_trivial, show T = (n : E) • LinearMap.id from hT]
  ext v
  simp
theorem finrank_part_trivial_mulRel :
    Module.finrank E (part (Representation.trivial E G E) K (mulRel E K E)) = 1 := by
  rw [part_trivial_mulRel, finrank_top, Module.finrank_linearMap, fix_trivial, finrank_top,
    Module.finrank_self, one_mul]
theorem part_zeroRel {V : Type} [AddCommGroup V] [Module E V] (π : Representation E G V) :
    part π K (zeroRel E K M) = ⊥ := by
  refine eq_bot_iff.2 fun φ hφ => ?_
  have h := mem_part.1 hφ (fun _ : Fin 1 => (1 : G)) (isHeckeFam_one K) 0 rfl
  rw [op_one, LinearMap.comp_id, LinearMap.zero_comp] at h
  exact (Submodule.mem_bot E).2 h
example (v : fix (Representation.trivial ℚ G ℚ) K) : op (Representation.trivial ℚ G ℚ) (isHeckeFam_one K) v = v := by
  rw [op_one]; rfl
example : FiniteDimensional ℚ (part (Representation.trivial ℚ G ℚ) K (mulRel ℚ K ℚ)) := inferInstance
example : Module.finrank ℚ (part (Representation.trivial ℚ G ℚ) K (mulRel ℚ K ℚ)) = 1 :=
  finrank_part_trivial_mulRel K
example : part (Representation.trivial ℚ G ℚ) K (zeroRel ℚ K ℚ) = ⊥ := part_zeroRel K _
end Inhabitant
end GlobalTheory.HkPart


