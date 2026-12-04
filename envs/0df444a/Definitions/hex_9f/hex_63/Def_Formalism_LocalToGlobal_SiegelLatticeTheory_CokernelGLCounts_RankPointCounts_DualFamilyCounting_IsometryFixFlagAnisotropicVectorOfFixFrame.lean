-- Prove2me | Definitions.hex_9f.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsometryFixFlagAnisotropicVectorOfFixFrame
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T11:13:36.043788+00:00
-- url     : https://prove2.me/theorems/9f63834b-cdcb-50c3-8ca9-2d07b705c7e5
-- title:
--   Isometry Fix Flag Anisotropic Vector Of Fix Frame
-- statement:
--   Definitions and structural lemmas for Isometry Fix Flag Anisotropic Vector Of Fix Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/IsometryFixFlagAnisotropicVectorOfFixFrame.lean

import Mathlib
import Definitions.hex_04.hex_a9.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_FiniteRepSetOfOrtho
import Definitions.hex_05.hex_81.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PerpendicularDefinitionHolds
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_ca.hex_5e.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_UnimodularOfMemGenusOrtho
import Definitions.hex_b5.hex_62.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_InvMemLocROfUnimod
import Definitions.hex_3a.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GenusMassPosOfMassLowerBound
import Definitions.hex_5b.hex_f8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_TransMemUnipotentIntegral
import Definitions.hex_d0.hex_fe.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AutLzFinite
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_4d.hex_a5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeRowsLift
import Definitions.hex_6d.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_37.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_LocalUnimodularHolds
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b9.hex_83.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_succ
import Theorems.hex_22.hex_a2.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_succ_zero
import Theorems.hex_be.hex_24.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_succ
import Theorems.hex_92.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_FiniteUnitaryColumns_emb_zero_zero
import Theorems.hex_e5.hex_0d.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_smul
import Theorems.hex_46.hex_b0.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_smul
import Theorems.hex_0b.hex_60.Thm_Formalism_L2_SG_Pf_conj_mem_NLam
import Theorems.hex_d0.hex_13.Thm_Formalism_L2_SG_Pf_gmap_inv_gmap
import Theorems.hex_b4.hex_69.Thm_Formalism_L2_SG_Pf_gmap_mul_sat
import Theorems.hex_f1.hex_b6.Thm_Formalism_L2_SG_Pf_gmap_one_sat
import Theorems.hex_54.hex_2c.Thm_Formalism_L2_SG_Saturated_mapL_eq_self
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_6a.hex_4e.Thm_PI_UnitaryGroupMassFormula_CntFormula_unipotent_integral_isGroup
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_succ_zero
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_succ
attribute [local simp] Formalism.HermitianLattices.Ext.L3.FiniteUnitaryColumns.emb_zero_zero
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
open scoped Pointwise
noncomputable section
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
variable {H X : Type*} [Group H] [MulAction H X]
def nOrb (N : Subgroup H) (A : Set X) (x : X) : Set X := {y | y ∈ A ∧ ∃ n ∈ N, n • x = y}
def nOrbs (N : Subgroup H) (A : Set X) : Set (Set X) := {O | ∃ x ∈ A, O = nOrb N A x}
section Act
variable (N : Subgroup H) [hN : N.Normal] (A : Set X) (hA : ∀ h : H, ∀ x ∈ A, h • x ∈ A)
include hA in
theorem nOrb_eq_of {x y : X} (hy : y ∈ nOrb N A x) : nOrb N A y = nOrb N A x := by
  obtain ⟨-, n, hn, rfl⟩ := hy
  ext z
  simp only [nOrb, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hz, m, hm, rfl⟩
    exact ⟨hz, m * n, N.mul_mem hm hn, mul_smul m n x⟩
  · rintro ⟨hz, m, hm, rfl⟩
    refine ⟨hz, m * n⁻¹, N.mul_mem hm (N.inv_mem hn), ?_⟩
    rw [mul_smul, inv_smul_smul]
include hA hN in
theorem image_nOrb (h : H) {x : X} (hx : x ∈ A) :
    (fun y => h • y) '' nOrb N A x = nOrb N A (h • x) := by
  ext z
  simp only [nOrb, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨y, ⟨hy, n, hn, rfl⟩, rfl⟩
    refine ⟨hA h _ hy, h * n * h⁻¹, hN.conj_mem n hn h, ?_⟩
    simp only [mul_smul, inv_smul_smul]
  · rintro ⟨hz, n, hn, rfl⟩
    refine ⟨(h⁻¹ * n * h) • x, ⟨hA _ _ hx, h⁻¹ * n * h, ?_, rfl⟩, ?_⟩
    · have hc := hN.conj_mem n hn h⁻¹
      simpa using hc
    · simp only [mul_smul, smul_inv_smul]
def qSMul (h : H) (O : nOrbs N A) : nOrbs N A :=
  ⟨(fun y => h • y) '' O.1, by
    obtain ⟨x, hx, e⟩ := O.2
    exact ⟨h • x, hA h x hx, by rw [e, image_nOrb N A hA h hx]⟩⟩
@[reducible] def qAct : MulAction H (nOrbs N A) where
  smul := qSMul N A hA
  one_smul O := Subtype.ext (by
    show (fun y => (1 : H) • y) '' O.1 = O.1
    simp)
  mul_smul a b O := Subtype.ext (by
    show (fun y => (a * b) • y) '' O.1 = (fun y => a • y) '' ((fun y => b • y) '' O.1)
    rw [Set.image_image]
    simp only [mul_smul])
theorem qAct_N (n : H) (hn : n ∈ N) (O : nOrbs N A) : (qAct N A hA).smul n O = O := by
  obtain ⟨S, x, hx, rfl⟩ := O
  apply Subtype.ext
  show (fun y => n • y) '' nOrb N A x = nOrb N A x
  rw [image_nOrb N A hA n hx]
  apply nOrb_eq_of N A hA
  show n • x ∈ A ∧ ∃ m ∈ N, m • x = n • x
  exact ⟨hA n x hx, n, hn, rfl⟩
def qHom : H ⧸ N →* Equiv.Perm (nOrbs N A) :=
  QuotientGroup.lift N (@MulAction.toPermHom H (nOrbs N A) _ (qAct N A hA)) (by
    intro n hn
    rw [MonoidHom.mem_ker]
    exact Equiv.ext fun O => qAct_N N A hA n hn O)
end Act
section Count
variable (N : Subgroup H) [hN : N.Normal] (A : Set X) (hA : ∀ h : H, ∀ x ∈ A, h • x ∈ A)
  (hfree : ∀ n ∈ N, ∀ x ∈ A, n • x = x → n = 1)
end Count
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Basic
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
end Basic
variable {D : Formalism.BasicNotions.D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
def G0 : Subgroup ((VS D).V ≃ₗ[D.host.E] (VS D).V) where
  carrier := {g | g ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT ∧ ∀ a, g (F0.fvec a) = F0.fvec a}
  one_mem' := ⟨(Formalism.HermitianLatticesTheory.isom _).one_mem, fun _ => rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨(Formalism.HermitianLatticesTheory.isom _).mul_mem ha hb, fun i => ?_⟩
    show a (b _) = _
    rw [hb', ha']
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨(Formalism.HermitianLatticesTheory.isom _).inv_mem ha, fun i => ?_⟩
    show a.symm _ = _
    rw [LinearEquiv.symm_apply_eq, ha']
variable {F0}
theorem G0.isom (g : G0 F0) : (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := by
  exact g.2.1
theorem G0.hT (g : G0 F0) (x y : (VS D).V) : (VS D).hT ((g : (VS D).V ≃ₗ[D.host.E] (VS D).V) x)
    ((g : (VS D).V ≃ₗ[D.host.E] (VS D).V) y) = (VS D).hT x y := by
  exact g.2.1 x y
theorem G0.fix (g : G0 F0) (a : Fin (D.R.rS + 1)) :
    (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) (F0.fvec a) = F0.fvec a := by
  exact g.2.2 a
theorem G0.fix_e (g : G0 F0) (a : Fin D.R.rS) : (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) (F0.e a) = F0.e a := by
  have h := G0.fix g (Fin.castSucc a)
  simpa [Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_castSucc] using h
theorem G0.isometry_fix_flagAnisotropicVector_of_fix_frame (g : G0 F0) : (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) F0.z = F0.z := by
  have h := G0.fix g (Fin.last _)
  simpa [Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_last] using h
theorem G0.fix_X (g : G0 F0) {x : (VS D).V} (hx : x ∈ F0.X) : (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) x = x := by
  have h1 : Set.EqOn ((g : (VS D).V ≃ₗ[D.host.E] (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V) (LinearMap.id : (VS D).V →ₗ[D.host.E] (VS D).V)
      (Set.range F0.e) := by
    rintro _ ⟨a, rfl⟩
    exact G0.fix_e g a
  exact LinearMap.eqOn_span h1 hx
theorem G0.perp (g : G0 F0) {x : (VS D).V} (hx : x ∈ perpS (VS D) F0.X) :
    (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) x ∈ perpS (VS D) F0.X := by
  have hx' : ∀ y ∈ F0.X, (VS D).hT y x = 0 := hx
  show ∀ y ∈ F0.X, (VS D).hT y ((g : (VS D).V ≃ₗ[D.host.E] (VS D).V) x) = 0
  intro y hy
  have h := G0.hT g y x
  rw [G0.fix_X g hy] at h
  rw [h]
  exact hx' y hy
theorem G0.lf (g : G0 F0) : mapL g.1 (G0.isom g) (lf D F0) = lf D F0 := by
  refine Formalism.L2.SG.Saturated.mapL_eq_self _ _ _ (fun a => ?_) (G0.isometry_fix_flagAnisotropicVector_of_fix_frame g)
  exact G0.fix g a
instance instActL (T' : D.host.E) : MulAction (G0 F0) (LFlag (VS D) D.R.rS T') where
  smul g F := mapL g.1 (G0.isom g) F
  one_smul F := mapL_eq_self _ _ F (fun _ => rfl) rfl
  mul_smul _ _ _ := rfl
def Hsub (Λ : Submodule (𝓞 D.host.E) (VS D).V) : Subgroup (G0 F0) where
  carrier := {g | Formalism.HermitianLatticesTheory.gmap (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) Λ = Λ}
  one_mem' := gmap_one_sat Λ
  mul_mem' := by
    intro a b ha hb
    show Formalism.HermitianLatticesTheory.gmap ((a : (VS D).V ≃ₗ[D.host.E] (VS D).V) * (b : (VS D).V ≃ₗ[D.host.E] (VS D).V)) Λ = Λ
    have ha' : Formalism.HermitianLatticesTheory.gmap (a : (VS D).V ≃ₗ[D.host.E] (VS D).V) Λ = Λ := ha
    have hb' : Formalism.HermitianLatticesTheory.gmap (b : (VS D).V ≃ₗ[D.host.E] (VS D).V) Λ = Λ := hb
    rw [gmap_mul_sat, hb', ha']
  inv_mem' := by
    intro a ha
    replace ha : Formalism.HermitianLatticesTheory.gmap (a : (VS D).V ≃ₗ[D.host.E] (VS D).V) Λ = Λ := ha
    show Formalism.HermitianLatticesTheory.gmap ((a : (VS D).V ≃ₗ[D.host.E] (VS D).V)⁻¹) Λ = Λ
    conv_lhs => rw [← ha]
    exact gmap_inv_gmap _ _
theorem Hsub.gmap {Λ : Submodule (𝓞 D.host.E) (VS D).V} (h : Hsub (F0 := F0) Λ) :
    Formalism.HermitianLatticesTheory.gmap ((h : G0 F0) : (VS D).V ≃ₗ[D.host.E] (VS D).V) Λ = Λ := by
  exact h.2
def Nsub (Λ : Submodule (𝓞 D.host.E) (VS D).V) : Subgroup (Hsub (F0 := F0) Λ) where
  carrier := {h | ((h : G0 F0) : (VS D).V ≃ₗ[D.host.E] (VS D).V) ∈ N0 F0 Λ}
  one_mem' := (PI.UnitaryGroupMassFormula.CntFormula.unipotent_integral_isGroup D F0 Λ).1
  mul_mem' := by
    intro a b ha hb
    exact (PI.UnitaryGroupMassFormula.CntFormula.unipotent_integral_isGroup D F0 Λ).2.2 _ hb _ ha
  inv_mem' := by
    intro a ha
    exact (PI.UnitaryGroupMassFormula.CntFormula.unipotent_integral_isGroup D F0 Λ).2.1 _ ha
instance Nsub.normal (Λ : Submodule (𝓞 D.host.E) (VS D).V) : (Nsub (F0 := F0) Λ).Normal := by
  constructor
  intro n hn g
  obtain ⟨hnl, he, hz⟩ := hn
  have hg := G0.isom g.1
  refine ⟨?_, fun a => ?_, ?_⟩
  · have := (conj_mem_NLam _ hg Λ (lf D F0) _).2 hnl
    rwa [g.2, G0.lf g.1] at this
  · show (g : G0 F0).1 ((n : G0 F0).1 ((g : G0 F0).1.symm (F0.e a))) = F0.e a
    rw [(LinearEquiv.symm_apply_eq _).2 (G0.fix_e g.1 a).symm, he, G0.fix_e g.1 a]
  · show (g : G0 F0).1 ((n : G0 F0).1 ((g : G0 F0).1.symm F0.z)) = F0.z
    rw [(LinearEquiv.symm_apply_eq _).2 (G0.isometry_fix_flagAnisotropicVector_of_fix_frame g.1).symm, hz, G0.isometry_fix_flagAnisotropicVector_of_fix_frame g.1]
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
def rho (g : G0 F0) : WbQ D F0 → WbQ D F0 :=
  Submodule.mapQ _ _ (((g : (VS D).V ≃ₗ[D.host.E] (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V).restrict
    (fun x hx => G0.perp g hx)) (fun x hx => by
      show (g : (VS D).V ≃ₗ[D.host.E] (VS D).V) x.1 ∈ F0.X
      have hx' : x.1 ∈ F0.X := hx
      rw [G0.fix_X g hx']
      exact hx')
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
namespace Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
def retr (e f : Fin D.R.rS → (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V :=
  ∑ a, ((VS D).hT (f a)).smulRight (e a)
end Formalism.L2.SG.Pf.Cnt.StabilizerQuotient
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Saturated
open Classical
noncomputable section
namespace Formalism.L2.SG.Pf.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace StabilizerQuotient
variable {D : Formalism.BasicNotions.D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
end StabilizerQuotient
end Formalism.L2.SG.Pf.Cnt
namespace Formalism.L2.SG.Pf.Cnt
end Formalism.L2.SG.Pf.Cnt


