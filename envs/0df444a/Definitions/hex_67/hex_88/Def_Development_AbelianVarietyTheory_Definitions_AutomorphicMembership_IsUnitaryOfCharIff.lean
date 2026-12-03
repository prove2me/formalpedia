-- Prove2me | Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T06:50:54.073879+00:00
-- url     : https://prove2.me/theorems/6788a8a1-81bd-58a8-abe3-8d5e4136d05a
-- title:
--   Is Unitary Of Char Iff
-- statement:
--   Definitions and structural lemmas for Is Unitary Of Char Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/IsUnitaryOfCharIff.lean

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_UnitaryNorms_CharUniq
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLEntireAndNonzeroAtOne
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_fb.hex_46.Thm_GlobalTheory_CuspRep_CG_hasCentChar_ofChar
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e3.hex_85.Thm_GlobalTheory_CuspRep_CG_isUnitary_ofChar
import Theorems.hex_86.hex_b3.Thm_GlobalTheory_CuspRep_InfType_denseRange_units
import Theorems.hex_20.hex_c7.Thm_GlobalTheory_CuspRep_RankOne_ofChar_bijective
import Theorems.hex_1a.hex_3b.Thm_GlobalTheory_CuspRep_det_finGL
import Theorems.hex_f3.hex_ee.Thm_GlobalTheory_CuspRep_det_infGL
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_HeckeOne_exists_normChar_ne_one
import Theorems.hex_0e.hex_e3.Thm_GlobalTheory_HeckeOne_isUnitary_normChar
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
namespace GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem map_scalar {R S : Type} [CommRing R] [CommRing S] (p : R →+* S) (u : Rˣ) :
    GeneralLinearGroup.map p (GeneralLinearGroup.scalar (Fin a) u) =
      GeneralLinearGroup.scalar (Fin a) (Units.map p.toMonoidHom u) := by
  ext i j
  change p (Matrix.diagonal (fun _ => (u : R)) i j) = Matrix.diagonal (fun _ => p u) i j
  simp [Matrix.diagonal_apply, apply_ite p]
theorem cornerGL_scalar {R S : Type} [CommRing R] [CommRing S] (s : R →ₙ+* S) (u : Rˣ) :
    cornerGL a s (GeneralLinearGroup.scalar (Fin a) u) =
      GeneralLinearGroup.scalar (Fin a) (Units.map (corner s) u) := by
  ext i j
  change (1 : Matrix (Fin a) (Fin a) S) i j - s ((1 : Matrix (Fin a) (Fin a) R) i j) +
    s (Matrix.diagonal (fun _ => (u : R)) i j) = Matrix.diagonal (fun _ => 1 - s 1 + s u) i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]
theorem scalar_comm {R : Type} [CommRing R] (u : Rˣ) (g : GL (Fin a) R) :
    GeneralLinearGroup.scalar (Fin a) u * g = g * GeneralLinearGroup.scalar (Fin a) u :=
  Units.ext (Matrix.scalar_commute (u : R) (fun _ => Commute.all _ _) g.val).eq
theorem infId_mul_finId (z : Ideles E) :
    infId E (Units.map (pInf E).toMonoidHom z) * finId E (Units.map (pFin E).toMonoidHom z) = z := by
  have h := congrArg GeneralLinearGroup.det (infGL_mul_finGL (GeneralLinearGroup.scalar (Fin 1) z))
  rw [map_mul, det_infGL, det_finGL, map_scalar, map_scalar] at h
  exact (congrArg₂ (fun x y => infId E x * finId E y) (CG.det_oneByOne _) (CG.det_oneByOne _)).symm.trans
    (h.trans (CG.det_oneByOne z))
namespace CuspSub
variable {π π' : CuspSub E a} {ω ω' : HChar E}
variable (π) in

def HasCentral (ω : HChar E) : Prop :=
  ∀ z : Ideles E, ∀ φ ∈ π.V, rt E a (GeneralLinearGroup.scalar (Fin a) z) φ = ((ω.1 z : ℂˣ) : ℂ) • φ
theorem hasCentral_iff : π.HasCentral ω ↔ π.HasCentChar ω := by
  refine ⟨fun h u φ => Subtype.ext ?_, fun h => ?_⟩
  · exact (congrArg (fun g => rt E a g φ.1) (cornerGL_scalar (sFin E) u)).trans (h (finId E u) φ.1 φ.2)
  have hf : ∀ u, ∀ φ ∈ π.V, rt E a (GeneralLinearGroup.scalar (Fin a) (finId E u)) φ =
      ((ω.1 (finId E u) : ℂˣ) : ℂ) • φ := fun u φ hφ =>
    (congrArg (fun g => rt E a g φ) (cornerGL_scalar (sFin E) u)).symm.trans (congrArg Subtype.val (h u ⟨φ, hφ⟩))
  have hi : ∀ y, ∀ φ ∈ π.V, rt E a (GeneralLinearGroup.scalar (Fin a) (infId E y)) φ =
      ((ω.1 (infId E y) : ℂˣ) : ℂ) • φ := fun y φ hφ => Subtype.ext <| funext fun g => by
    refine congrFun (InfType.denseRange_units.equalizer
      (g := fun y => φ.1 (g * GeneralLinearGroup.scalar (Fin a) (infId E y)))
      (h := fun y => ((ω.1 (infId E y) : ℂˣ) : ℂ) * φ.1 g) ?_
      ((Units.continuous_val.comp (continuous_chiInf ω)).mul continuous_const) (funext fun k => ?_)) y
    · have e : (fun y => φ.1 (g * GeneralLinearGroup.scalar (Fin a) (infId E y))) =
          fun y : (Cinf E)ˣ => chart φ.1 g (toL (GeneralLinearGroup.scalar (Fin a) y).val) := by
        funext y
        rw [chart_val]
        exact congrArg (fun x => φ.1 (g * x)) (cornerGL_scalar (sInf E) y).symm
      rw [e]
      refine (φ.2 g).continuousOn.comp_continuous ?_ fun y => val_mem_invSet _
      exact (continuous_pi fun _ => Units.continuous_val).matrix_diagonal
    · have e : infId E (Units.map (InfType.diagInf E).toMonoidHom k) = diagUnits E k *
          finId E (Units.map (pFin E).toMonoidHom (diagUnits E k))⁻¹ := by
        rw [map_inv, eq_mul_inv_iff_mul_eq]
        exact infId_mul_finId (diagUnits E k)
      have e2 : GeneralLinearGroup.scalar (Fin a) (diagUnits E k) = ratGL E a (GeneralLinearGroup.scalar (Fin a) k) :=
        (map_scalar _ k).symm
      simp only [Function.comp_apply]
      rw [e, map_mul, map_mul, ω.2.2, one_mul, ← mul_assoc, ← scalar_comm (diagUnits E k), e2, mul_assoc, (π.cusp φ hφ).1.left]
      exact congrFun (congrArg Subtype.val (hf _ φ hφ)) g
  intro z φ hφ
  rw [← infId_mul_finId z, map_mul, map_mul, map_mul, Module.End.mul_apply, hf _ φ hφ, map_smul, hi _ φ hφ, smul_smul,
    Units.val_mul, mul_comm]
theorem HasCentral.unique (h : π.HasCentral ω) (h' : π.HasCentral ω') : ω = ω' := by
  obtain ⟨φ, hφ, h0⟩ := (Submodule.ne_bot_iff _).1 π.ne_bot
  exact Subtype.ext (MonoidHom.ext fun z => Units.ext (smul_left_injective ℂ h0 ((h z φ hφ).symm.trans (h' z φ hφ))))
theorem HasCentral.twist (h : π.HasCentral ω) (χ : HChar E) : (π.twist χ).HasCentral (ω * χ ^ a) :=
  hasCentral_iff.2 ((hasCentral_iff.1 h).twist χ)
variable (π) in

def IsUnitary : Prop := ∃ ω : HChar E, ω.IsUnitary ∧ π.HasCentral ω
theorem HasCentral.isUnitary_iff (h : π.HasCentral ω) : π.IsUnitary ↔ ω.IsUnitary :=
  ⟨fun ⟨_, h1, h2⟩ => h2.unique h ▸ h1, fun h1 => ⟨ω, h1, h⟩⟩
end CuspSub
omit [IsTotallyComplex E] in

theorem isUnitary_one : (1 : HChar E).IsUnitary := fun _ => norm_one
omit [IsTotallyComplex E] in

theorem isUnitary_pow {χ : HChar E} (h : χ.IsUnitary) (n : ℕ) : (χ ^ n).IsUnitary := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitary_one
  | succ n ih => rw [pow_succ]; exact ih.mul h
namespace CG
variable {π : CG E a} {ω ω' : HChar E}
@[simp] theorem isUnitary_mk (π : CuspSub E a) : (mk π).IsUnitary ↔ π.IsUnitary :=
  exists_congr fun _ => and_congr_right fun _ => CuspSub.hasCentral_iff.symm
theorem HasCentChar.unique (h : π.HasCentChar ω) (h' : π.HasCentChar ω') : ω = ω' := by
  induction π using Quotient.inductionOn with
  | _ π => exact (CuspSub.hasCentral_iff.2 h).unique (CuspSub.hasCentral_iff.2 h')
theorem HasCentChar.isUnitary_iff (h : π.HasCentChar ω) : π.IsUnitary ↔ ω.IsUnitary :=
  ⟨fun ⟨_, h1, h2⟩ => h2.unique h ▸ h1, fun h1 => ⟨ω, h1, h⟩⟩
@[simp] theorem isUnitary_ofChar_iff (χ : HChar E) : (ofChar χ).IsUnitary ↔ χ.IsUnitary :=
  (hasCentChar_ofChar χ).isUnitary_iff
theorem IsUnitary.twist (h : π.IsUnitary) {χ : HChar E} (hχ : χ.IsUnitary) : (π.twist χ).IsUnitary := by
  obtain ⟨ω, h1, h2⟩ := h
  exact ⟨_, h1.mul (isUnitary_pow hχ a), h2.twist χ⟩
@[simp] theorem ofChar_toChar (σ : CG E 1) : ofChar (toChar σ) = σ :=
  Function.rightInverse_invFun (RankOne.ofChar_bijective E).2 σ
theorem isUnitary_toChar_iff (σ : CG E 1) : (toChar σ).IsUnitary ↔ σ.IsUnitary := by
  rw [← isUnitary_ofChar_iff, ofChar_toChar]
theorem IsUnitary.tw (h : π.IsUnitary) {σ : CG E 1} (hσ : σ.IsUnitary) : (π.tw σ).IsUnitary :=
  h.twist ((isUnitary_toChar_iff σ).2 hσ)
end CG
variable (E a) in

abbrev CGu : Type := {π : CG E a // π.IsUnitary}
namespace CGu
variable (π : CGu E a)
def twist (χ : {χ : HChar E // χ.IsUnitary}) : CGu E a := ⟨π.1.twist χ.1, π.2.twist χ.2⟩
@[simp] theorem twist_val (χ : {χ : HChar E // χ.IsUnitary}) : (π.twist χ).1 = π.1.twist χ.1 := rfl
def tw (σ : CGu E 1) : CGu E a := ⟨π.1.tw σ.1, π.2.tw σ.2⟩
@[simp] theorem tw_val (σ : CGu E 1) : (π.tw σ).1 = π.1.tw σ.1 := rfl
abbrev infChar (τ : E →+* ℂ) : Multiset ℂ := π.1.infChar τ
abbrev loc (w : HeightOneSpectrum (𝓞 E)) : Irr (GL (Fin a) (w.adicCompletion E)) := π.1.loc w
abbrev IsRegAlg : Prop := π.1.IsRegAlg
abbrev IsCsd {L : Type} [Field L] [NumberField L] [IsCMField L] (π : CGu L a) : Prop := π.1.IsCsd
def centChar : {χ : HChar E // χ.IsUnitary} := ⟨π.2.choose, π.2.choose_spec.1⟩
theorem hasCentChar_centChar : π.1.HasCentChar π.centChar.1 := π.2.choose_spec.2
theorem centChar_twist (χ : {χ : HChar E // χ.IsUnitary}) : (π.twist χ).centChar.1 = π.centChar.1 * χ.1 ^ a :=
  (π.twist χ).hasCentChar_centChar.unique (π.hasCentChar_centChar.twist χ.1)
variable (E) in

def equivChar : CGu E 1 ≃ {χ : HChar E // χ.IsUnitary} where
  toFun σ := ⟨σ.1.toChar, (CG.isUnitary_toChar_iff _).2 σ.2⟩
  invFun χ := ⟨CG.ofChar χ.1, CG.isUnitary_ofChar χ.2⟩
  left_inv σ := Subtype.ext (CG.ofChar_toChar σ.1)
  right_inv χ := Subtype.ext (CG.toChar_ofChar χ.1)
instance : Inhabited (CGu E 1) := ⟨(equivChar E).symm ⟨1, isUnitary_one⟩⟩
instance : Nontrivial (CGu E 1) := by
  obtain ⟨t, ht⟩ := GlobalTheory.HeckeOne.exists_normChar_ne_one (K := E)
  exact ⟨(equivChar E).symm ⟨_, GlobalTheory.HeckeOne.isUnitary_normChar t⟩, default,
    fun h => ht (congrArg Subtype.val ((equivChar E).symm.injective h))⟩
instance : Inhabited (CGu E 0) :=
  ⟨CG.mk (CuspSub.triv E zero_le_one), (CG.isUnitary_mk _).2 ⟨1, isUnitary_one, fun z φ _ => by
    rw [Subsingleton.elim (GeneralLinearGroup.scalar (Fin 0) z) 1, map_one]
    exact (one_smul ℂ φ).symm⟩⟩
end CGu
abbrev HostCGu {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) (a : ℕ) : Type :=
  haveI := host_isCMField H; CGu H.E a
example (π : CGu E 2) (χ : {χ : HChar E // χ.IsUnitary}) : (π.twist χ).centChar.1 = π.centChar.1 * χ.1 * χ.1 := by
  rw [CGu.centChar_twist, sq, mul_assoc]
example (τ : E →+* ℂ) : (default : CGu E 1).IsRegAlg ∧ (default : CGu E 1).infChar τ = {0} :=
  ⟨(CG.isRegAlg_ofChar 1).2 fun τ => ⟨0, by simp [CG.expo_one]⟩, by rw [← CG.expo_one τ]; exact CG.infChar_ofChar 1 τ⟩
example {R : Formalism.BasicNotions.Ranks} (H : Formalism.BasicNotions.Host R) : Nonempty (HostCGu H 1 ≃ {χ : HChar H.E // χ.IsUnitary}) :=
  haveI := host_isCMField H; ⟨CGu.equivChar H.E⟩
end GlobalTheory.CuspRep


