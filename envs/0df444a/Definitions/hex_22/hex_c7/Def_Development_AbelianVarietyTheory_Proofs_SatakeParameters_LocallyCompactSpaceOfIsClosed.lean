-- Prove2me | Definitions.hex_22.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocallyCompactSpaceOfIsClosed
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocallyCompactSpaceOfIsClosed
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:28:55.103195+00:00
-- url     : https://prove2.me/theorems/22c76cc8-b730-5a7f-8cc5-8d1fb37267cb
-- title:
--   Locally Compact Space Of Is Closed
-- statement:
--   Definitions and structural lemmas for Locally Compact Space Of Is Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocallyCompactSpaceOfIsClosed.lean

import Mathlib
import Definitions.hex_2c.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_MatsushimaLattice
import Definitions.hex_4d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnitaryRepR
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_78.hex_a6.Thm_GroundTheory_Automorphic_BanachRep_continuous_orbit
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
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
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
open GlobalTheory.BorelCoh GroundTheory.Automorphic MeasureTheory
open scoped Matrix ComplexOrder
namespace GlobalTheory.Mt.Adelic
section LC
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
end LC
section HeckeFam
variable {Gf : Type} [Group Gf] (Kf : Subgroup Gf)
def IsHeckeFam {n : ℕ} (z : Fin n → Gf) : Prop :=
  ∀ k ∈ Kf, (Finset.univ.val.map fun i => ((k * z i : Gf) : Gf ⧸ Kf)) =
    Finset.univ.val.map fun i => ((z i : Gf) : Gf ⧸ Kf)
variable {Kf}
theorem sum_heckeFam {M : Type*} [AddCommMonoid M] {n : ℕ} {z : Fin n → Gf} (hz : IsHeckeFam Kf z)
    (F : Gf ⧸ Kf → M) {k : Gf} (hk : k ∈ Kf) :
    ∑ i, F ((k * z i : Gf) : Gf ⧸ Kf) = ∑ i, F ((z i : Gf) : Gf ⧸ Kf) := by
  have h := congrArg (fun m => (m.map F).sum) (hz k hk)
  simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def] using h
end HeckeFam
section Fix
variable {G Gf : Type} [Group G] [TopologicalSpace G] [Group Gf] [TopologicalSpace Gf]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def infRep (π : UnitaryRep (G × Gf) H) : UnitaryRep G H where
  toHom := π.toHom.comp (MonoidHom.inl G Gf)
  continuous_orbit' v := (π.continuous_orbit v).comp (continuous_id.prodMk continuous_const)
theorem infRep_apply (π : UnitaryRep (G × Gf) H) (g : G) (v : H) : infRep π g v = π (g, 1) v := rfl
def fixSub (π : UnitaryRep (G × Gf) H) (Kf : Subgroup Gf) : Submodule ℂ H where
  carrier := {v | ∀ k ∈ Kf, π (1, k) v = v}
  add_mem' {a b} ha hb k hk := by simp only [Set.mem_setOf_eq, map_add, ha k hk, hb k hk]
  zero_mem' k _ := map_zero _
  smul_mem' c v hv k hk := by simp only [Set.mem_setOf_eq, map_smul, hv k hk]
variable (π : UnitaryRep (G × Gf) H) (Kf : Subgroup Gf)
theorem mem_fixSub {v : H} : v ∈ fixSub π Kf ↔ ∀ k ∈ Kf, π (1, k) v = v := Iff.rfl
theorem isClosed_fixSub : IsClosed (fixSub π Kf : Set H) := by
  have e : (fixSub π Kf : Set H) = ⋂ k ∈ Kf, {v | π (1, k) v = v} := by
    ext v; simp [mem_fixSub]
  rw [e]
  exact isClosed_biInter fun k _ => isClosed_eq (π (1, k)).continuous continuous_id
instance completeSpace_fixSub : CompleteSpace (fixSub π Kf) := (isClosed_fixSub π Kf).completeSpace_coe
theorem isInvariant_fixSub : (infRep π).IsInvariant (fixSub π Kf) := by
  intro g v hv k hk
  rw [infRep_apply, ← UnitaryRep.map_mul_apply,
    show ((1 : G), k) * (g, 1) = (g, 1) * (1, k) by ext <;> simp, UnitaryRep.map_mul_apply, hv k hk]
def fixRep : UnitaryRep G (fixSub π Kf) := (infRep π).restrict _ (isInvariant_fixSub π Kf)
variable {π Kf}
theorem op_fix_congr {v : H} (hv : v ∈ fixSub π Kf) {x y : Gf} (h : (x : Gf ⧸ Kf) = y) :
    π (1, x) v = π (1, y) v := by
  rw [QuotientGroup.eq] at h
  rw [show ((1 : G), y) = (1, x) * (1, x⁻¹ * y) by ext <;> simp, UnitaryRep.map_mul_apply, hv _ h]
theorem heckeVec_mem {n : ℕ} {z : Fin n → Gf} (hz : IsHeckeFam Kf z) {v : H} (hv : v ∈ fixSub π Kf) :
    (∑ i, π (1, z i)) v ∈ fixSub π Kf := by
  intro k hk
  let F : Gf ⧸ Kf → H := fun y => π (1, y.out) v
  have hF : ∀ x : Gf, π (1, x) v = F (x : Gf ⧸ Kf) := fun x =>
    op_fix_congr hv (QuotientGroup.out_eq' (x : Gf ⧸ Kf)).symm
  simp only [ContinuousLinearMap.sum_apply, map_sum]
  calc ∑ i, π (1, k) (π (1, z i) v) = ∑ i, F ((k * z i : Gf) : Gf ⧸ Kf) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← UnitaryRep.map_mul_apply, show ((1 : G), k) * (1, z i) = (1, k * z i) by ext <;> simp, hF]
    _ = ∑ i, F ((z i : Gf) : Gf ⧸ Kf) := sum_heckeFam hz F hk
    _ = ∑ i, π (1, z i) v := Finset.sum_congr rfl fun i _ => (hF _).symm
def heckeOp {n : ℕ} {z : Fin n → Gf} (hz : IsHeckeFam Kf z) : fixSub π Kf →L[ℂ] fixSub π Kf :=
  ((∑ i, π (1, z i)).comp (fixSub π Kf).subtypeL).codRestrict (fixSub π Kf) fun v => heckeVec_mem hz v.2
theorem coe_heckeOp {n : ℕ} {z : Fin n → Gf} (hz : IsHeckeFam Kf z) (v : fixSub π Kf) :
    ((heckeOp hz v : fixSub π Kf) : H) = ∑ i, π (1, z i) (v : H) := by
  show (∑ i, π (1, z i)) (v : H) = _
  exact ContinuousLinearMap.sum_apply _ _ _
theorem heckeOp_fixRep {n : ℕ} {z : Fin n → Gf} (hz : IsHeckeFam Kf z) (g : G) (v : fixSub π Kf) :
    heckeOp hz (fixRep π Kf g v) = fixRep π Kf g (heckeOp hz v) := by
  apply Subtype.ext
  rw [coe_heckeOp]
  show _ = π (g, 1) ((heckeOp hz v : fixSub π Kf) : H)
  rw [coe_heckeOp, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show π (1, z i) (π (g, 1) (v : H)) = _
  rw [← UnitaryRep.map_mul_apply, ← UnitaryRep.map_mul_apply,
    show ((1 : G), z i) * (g, 1) = (g, 1) * (1, z i) by ext <;> simp]
end Fix
end GlobalTheory.Mt.Adelic
namespace GlobalTheory.Mt.Adelic
section Rel
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (D : CartanData G 𝔤)
section Coch
variable {P M : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup M] [Module ℂ M] [Module ℝ M]
  [IsScalarTower ℝ ℂ M]
def postL (Φ : Module.End ℂ M) (q : ℕ) : (P [⋀^Fin q]→ₗ[ℝ] M) →ₗ[ℂ] (P [⋀^Fin q]→ₗ[ℝ] M) where
  toFun f := (Φ.restrictScalars ℝ).compAlternatingMap f
  map_add' f g := by ext v; simp
  map_smul' c f := by ext v; simp
theorem postL_apply (Φ : Module.End ℂ M) {q : ℕ} (f : P [⋀^Fin q]→ₗ[ℝ] M) (v : Fin q → P) :
    postL Φ q f v = Φ (f v) := rfl
theorem gd_postL (L : P →ₗ[ℝ] Module.End ℂ M) (Φ : Module.End ℂ M) (hΦ : ∀ X m, Φ (L X m) = L X (Φ m))
    {q : ℕ} (f : P [⋀^Fin q]→ₗ[ℝ] M) : gd L (postL Φ q f) = postL Φ (q + 1) (gd L f) := by
  ext v
  simp [gd, AlternatingMap.alternatizeUncurryFin_apply, postL_apply, map_sum, hΦ]
theorem relCo_postL {K : Type} (ad : K → P → P) (κ : K → Module.End ℂ M) (Φ : Module.End ℂ M)
    (hκ : ∀ k m, Φ (κ k m) = κ k (Φ m)) {q : ℕ} {f : P [⋀^Fin q]→ₗ[ℝ] M} (hf : f ∈ relCo ad κ ⊤ q) :
    postL Φ q f ∈ relCo ad κ ⊤ q :=
  ⟨fun k X => by simp only [postL_apply, hf.1 k X, hκ], fun _ => Submodule.mem_top⟩
end Coch
section Hrel
variable {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
  (L : D.p →ₗ[ℝ] Module.End ℂ M) (κ : D.K → Module.End ℂ M) (Φ : Module.End ℂ M)
  (hL : ∀ X m, Φ (L X m) = L X (Φ m)) (hK : ∀ k m, Φ (κ k m) = κ k (Φ m))
include hL hK in
theorem cocyc_le_comap (q : ℕ) : D.cocyc L κ q ≤ (D.cocyc L κ q).comap (postL Φ q) := by
  refine Submodule.span_le.2 fun f hf => Submodule.subset_span ⟨relCo_postL D.adP κ Φ hK hf.1, ?_⟩
  rw [gd_postL L Φ hL, hf.2]
  ext v; simp [postL_apply]
include hL hK in
theorem cobd_le_comap (q : ℕ) : D.cobd L κ q ≤ (D.cobd L κ q).comap (postL Φ q) := by
  cases q with
  | zero => intro f hf; rw [CartanData.cobd, Submodule.mem_bot] at hf; subst hf; simp [CartanData.cobd]
  | succ q =>
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, hf, rfl⟩
    exact Submodule.subset_span ⟨postL Φ q f, relCo_postL D.adP κ Φ hK hf, gd_postL L Φ hL f⟩
def hrelMap (q : ℕ) : D.Hrel L κ q →ₗ[ℂ] D.Hrel L κ q :=
  Submodule.mapQ _ _ ((postL Φ q).restrict fun f hf => cocyc_le_comap D L κ Φ hL hK q hf)
    fun f hf => cobd_le_comap D L κ Φ hL hK q hf
end Hrel
section Smooth
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : UnitaryRep G H)
  (T : H →L[ℂ] H) (hT : ∀ g v, T (π g v) = π g (T v))
include hT in
theorem expOrbit_op (v : H) : D.lie.expOrbit (CartanData.toBanach π) (T v) =
    (T.restrictScalars ℝ) ∘ D.lie.expOrbit (CartanData.toBanach π) v := by
  funext Y
  exact (hT _ v).symm
include hT in
theorem smooth_op {v : H} (hv : v ∈ D.SmV π) : T v ∈ D.SmV π := by
  have hv' : D.lie.IsSmoothVector (CartanData.toBanach π) v := hv
  show D.lie.IsSmoothVector (CartanData.toBanach π) (T v)
  rw [IsExpLieAlgebra.isSmoothVector_iff] at hv' ⊢
  rw [expOrbit_op D π T hT]
  exact (T.restrictScalars ℝ).contDiff.comp hv'
include hT in
theorem derivOp_op {v : H} (hv : v ∈ D.SmV π) (X : 𝔤) :
    D.lie.derivOp (CartanData.toBanach π) X (T v) = T (D.lie.derivOp (CartanData.toBanach π) X v) := by
  have hv' : D.lie.IsSmoothVector (CartanData.toBanach π) v := hv
  unfold IsExpLieAlgebra.derivOp
  rw [expOrbit_op D π T hT,
    ((T.restrictScalars ℝ).hasFDerivAt.comp 0
      (D.lie.differentiable_expOrbit (CartanData.toBanach π) hv' 0).hasFDerivAt).fderiv]
  rfl
def opS : Module.End ℂ (D.SmV π) :=
  (T : H →ₗ[ℂ] H).restrict fun _ hv => smooth_op D π T hT hv
def opT (d : ℕ) : Module.End ℂ (Fin d → D.SmV π) :=
  LinearMap.pi fun i => (opS D π T hT).comp (LinearMap.proj i)
theorem opT_apply {d : ℕ} (w : Fin d → D.SmV π) (i : Fin d) : opT D π T hT d w i = opS D π T hT (w i) := rfl
variable {d : ℕ} (ξ : G →* Matrix (Fin d) (Fin d) ℂ)
theorem opS_dOp (X : 𝔤) (v : D.SmV π) : opS D π T hT (D.dOp π X v) = D.dOp π X (opS D π T hT v) :=
  Subtype.ext (derivOp_op D π T hT v.2 X).symm
theorem opS_gOp (g : G) (v : D.SmV π) : opS D π T hT (D.gOp π g v) = D.gOp π g (opS D π T hT v) :=
  Subtype.ext (hT g v)
theorem opT_tOp (X : 𝔤) (w : Fin d → D.SmV π) :
    opT D π T hT d (D.tOp π ξ X w) = D.tOp π ξ X (opT D π T hT d w) := by
  funext i
  simp only [opT_apply, CartanData.tOp, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum, map_smul, opS_dOp]
theorem opT_gkL (X : D.p) (w : Fin d → D.SmV π) :
    opT D π T hT d (D.gkL π ξ X w) = D.gkL π ξ X (opT D π T hT d w) := by
  rw [CartanData.gkL, Module.Basis.constr_apply, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul_of_tower, opT_tOp]
theorem opT_gkK (k : D.K) (w : Fin d → D.SmV π) :
    opT D π T hT d (D.gkK π ξ k w) = D.gkK π ξ k (opT D π T hT d w) := by
  funext i
  simp only [opT_apply, CartanData.gkK, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, opS_gOp]
def hgkMap (q : ℕ) : D.HGK π ξ q →ₗ[ℂ] D.HGK π ξ q :=
  hrelMap D (D.gkL π ξ) (D.gkK π ξ) (opT D π T hT d) (opT_gkL D π T hT ξ) (opT_gkK D π T hT ξ) q
end Smooth
end Rel
end GlobalTheory.Mt.Adelic
namespace GlobalTheory.Mt.Adelic
section Left
variable {Γ₀ Gf : Type} [Group Γ₀] [Group Gf] (ρf : Γ₀ →* Gf) (Kf : Subgroup Gf)
abbrev yAct : MulAction Γ₀ (Gf ⧸ Kf) := MulAction.compHom (Gf ⧸ Kf) ρf
def funRepY {d : ℕ} (ξ₀ : Γ₀ →* Matrix (Fin d) (Fin d) ℂ) : Representation ℂ Γ₀ (Gf ⧸ Kf → Fin d → ℂ) :=
  @funRep Γ₀ _ (Gf ⧸ Kf) (yAct ρf Kf) d ξ₀
theorem funRepY_apply {d : ℕ} (ξ₀ : Γ₀ →* Matrix (Fin d) (Fin d) ℂ) (γ : Γ₀) (φ : Gf ⧸ Kf → Fin d → ℂ) (x : Gf) :
    funRepY ρf Kf ξ₀ γ φ (x : Gf ⧸ Kf) = ξ₀ γ *ᵥ φ ((ρf γ⁻¹ * x : Gf) : Gf ⧸ Kf) := rfl
variable {ρf Kf} {d : ℕ}
def heckeFunLin {n : ℕ} (z : Fin n → Gf) : (Gf ⧸ Kf → Fin d → ℂ) →ₗ[ℂ] (Gf ⧸ Kf → Fin d → ℂ) where
  toFun φ y := ∑ i, φ ((y.out * z i : Gf) : Gf ⧸ Kf)
  map_add' φ ψ := by ext y j; simp [Finset.sum_add_distrib]
  map_smul' c φ := by ext y j; simp [Finset.mul_sum]
theorem heckeFunLin_mk {n : ℕ} {z : Fin n → Gf} (hz : IsHeckeFam Kf z) (φ : Gf ⧸ Kf → Fin d → ℂ) (x : Gf) :
    heckeFunLin z φ (x : Gf ⧸ Kf) = ∑ i, φ ((x * z i : Gf) : Gf ⧸ Kf) := by
  set x' := (x : Gf ⧸ Kf).out
  have hx : x'⁻¹ * x ∈ Kf := QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : Gf ⧸ Kf))
  show ∑ i, φ ((x' * z i : Gf) : Gf ⧸ Kf) = _
  have h := sum_heckeFam hz (fun w : Gf ⧸ Kf => φ (x' • w)) hx
  have h2 : ∀ i, x' * (x'⁻¹ * x * z i) = x * z i := fun i => by group
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, h2] at h
  exact h.symm
theorem heckeFunLin_comm {n : ℕ} {z : Fin n → Gf} (hz : IsHeckeFam Kf z) (ξ₀ : Γ₀ →* Matrix (Fin d) (Fin d) ℂ)
    (γ : Γ₀) (φ : Gf ⧸ Kf → Fin d → ℂ) :
    heckeFunLin z (funRepY ρf Kf ξ₀ γ φ) = funRepY ρf Kf ξ₀ γ (heckeFunLin z φ) := by
  funext y
  induction y using QuotientGroup.induction_on with
  | H x =>
    rw [heckeFunLin_mk hz, funRepY_apply, heckeFunLin_mk hz, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [funRepY_apply, mul_assoc]
def heckeMor {n : ℕ} {z : Fin n → Gf} (hz : IsHeckeFam Kf z) (ξ₀ : Γ₀ →* Matrix (Fin d) (Fin d) ℂ) :
    Rep.of (funRepY ρf Kf ξ₀) ⟶ Rep.of (funRepY ρf Kf ξ₀) :=
  Rep.ofHom
    { toLinearMap := heckeFunLin z
      isIntertwining' := fun γ => by
        ext φ : 1
        exact heckeFunLin_comm hz ξ₀ γ φ }
def heckeCoh {n : ℕ} {z : Fin n → Gf} (hz : IsHeckeFam Kf z) (ξ₀ : Γ₀ →* Matrix (Fin d) (Fin d) ℂ) (q : ℕ) :
    groupCohomology (Rep.of (funRepY ρf Kf ξ₀)) q →ₗ[ℂ] groupCohomology (Rep.of (funRepY ρf Kf ξ₀)) q :=
  ((groupCohomology.functor ℂ Γ₀ q).map (heckeMor hz ξ₀)).hom
end Left
end GlobalTheory.Mt.Adelic
namespace GlobalTheory.Mt.Adelic
section Int
variable {G : Type} [Group G] [TopologicalSpace G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {H' : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
def postInt (σ : UnitaryRep G H') (π : UnitaryRep G H) (T : H →L[ℂ] H) (hT : ∀ g v, T (π g v) = π g (T v)) :
    σ.intertwiners π →ₗ[ℂ] σ.intertwiners π where
  toFun S := ⟨T ∘L (S : H' →L[ℂ] H), fun g v => by
    simp only [ContinuousLinearMap.comp_apply, S.2 g v, hT]⟩
  map_add' S S' := Subtype.ext (ContinuousLinearMap.comp_add _ _ _)
  map_smul' c S := Subtype.ext (ContinuousLinearMap.comp_smul _ _ _)
end Int
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (D : CartanData G 𝔤)
def MatsushimaAdelic : Prop :=
  ∀ (Gf : Type) [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf] [LocallyCompactSpace Gf] [T2Space Gf]
    [TotallyDisconnectedSpace Gf] [SecondCountableTopology Gf] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Gf] [BorelSpace Gf]
    (Γ₀ : Type) [Group Γ₀] (ρi : Γ₀ →* G) (ρf : Γ₀ →* Gf) [DiscreteTopology (ρi.prod ρf).range],
    CompactSpace (GlobalTheory.AutomorphicL2Unitary.Quot (ρi.prod ρf).range) →
    (∀ U : Subgroup Gf, IsOpen (U : Set Gf) → IsCompact (U : Set Gf) → {γ : Γ₀ | ρi γ = 1 ∧ ρf γ ∈ U}.Finite) →
    ∀ (μ : Measure (G × Gf)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (Kf : Subgroup Gf),
    IsOpen (Kf : Set Gf) → IsCompact (Kf : Set Gf) →
    ∀ (d : ℕ) (ξ : G →* Matrix (Fin d) (Fin d) ℂ), D.IsAdm ξ → ∀ q : ℕ,

      (∃ e : groupCohomology (Rep.of (funRepY ρf Kf (ξ.comp ρi))) q ≃ₗ[ℂ]
          D.HGK (fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf) ξ q,
        ∀ (n : ℕ) (z : Fin n → Gf) (hz : IsHeckeFam Kf z),
          e.toLinearMap ∘ₗ heckeCoh (ρf := ρf) hz (ξ.comp ρi) q =
            hgkMap D (fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf) (heckeOp hz) (heckeOp_fixRep hz) ξ q ∘ₗ
              e.toLinearMap) ∧

      FiniteDimensional ℂ (groupCohomology (Rep.of (funRepY ρf Kf (ξ.comp ρi))) q) ∧
      (∀ (s : Set (Submodule ℂ (fixSub (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf)))
        (hc : ∀ V : s, CompleteSpace (V : Submodule ℂ (fixSub (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf)))
        (hinv : ∀ V : s, (fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf).IsInvariant V),
        IsHilbertSum ℂ (fun V : s => (V : Submodule ℂ (fixSub (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf))) (fun V => (V : Submodule ℂ (fixSub (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf)).subtypeₗᵢ) →
        (∀ V : s, letI := hc V; ((fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf).restrict V (hinv V)).IsIrreducible) →
        {V : s | letI := hc V;
          Nontrivial (D.HGK ((fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf).restrict V (hinv V)) ξ q)}.Finite ∧
        Module.finrank ℂ (groupCohomology (Rep.of (funRepY ρf Kf (ξ.comp ρi))) q) =
          ∑ᶠ V : s, letI := hc V;
            Module.finrank ℂ (D.HGK ((fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf).restrict V (hinv V)) ξ q)) ∧

      (∀ (m : ℕ) (Hσ : Fin m → Type) [∀ j, NormedAddCommGroup (Hσ j)] [∀ j, InnerProductSpace ℂ (Hσ j)]
        [∀ j, CompleteSpace (Hσ j)] (σ : ∀ j, UnitaryRep G (Hσ j)),
        (∀ j, (σ j).IsIrreducible) → (∀ i j, (σ i).IsEquivalent (σ j) → i = j) →
        (∀ (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] (τ : UnitaryRep G H'),
          τ.IsIrreducible → τ.intertwiners (fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf) ≠ ⊥ →
          Nontrivial (D.HGK τ ξ q) → ∃ j, τ.IsEquivalent (σ j)) →
        (∀ j, FiniteDimensional ℂ ((σ j).intertwiners (fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf))) ∧
        Module.finrank ℂ (groupCohomology (Rep.of (funRepY ρf Kf (ξ.comp ρi))) q) =
          ∑ j, Module.finrank ℂ ((σ j).intertwiners (fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf)) *
            Module.finrank ℂ (D.HGK (σ j) ξ q) ∧
        ∀ (n : ℕ) (z : Fin n → Gf) (hz : IsHeckeFam Kf z),
          LinearMap.trace ℂ _ (heckeCoh (ρf := ρf) hz (ξ.comp ρi) q) =
            ∑ j, LinearMap.trace ℂ _ (postInt (σ j) (fixRep (GlobalTheory.AutomorphicL2Unitary.Rurep (ρi.prod ρf).range μ) Kf) (heckeOp hz)
              (heckeOp_fixRep hz)) * (Module.finrank ℂ (D.HGK (σ j) ξ q) : ℂ))
end GlobalTheory.Mt.Adelic


