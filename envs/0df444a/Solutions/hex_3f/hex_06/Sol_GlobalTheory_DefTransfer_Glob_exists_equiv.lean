-- Prove2me | solution 1 for GlobalTheory.DefTransfer.Glob.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:41.502635+00:00
-- url     : https://prove2.me/submissions/8ba263ef-0e95-41e9-b69b-5723d2cc7b9c

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_QuotientMeasureEqChosenProbability
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_ab.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDefiniteUnitaryAdelicUnitaryGroup
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_DefTransfer_Glob_conj_mem_iff
import Theorems.hex_1a.hex_2c.Thm_GlobalTheory_DefTransfer_Glob_map_mem_iff
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_2e.hex_76.Thm_Formalism_L2_Pj_DatLin_conj_mem_iff
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DefTransfer GlobalTheory.DefTransfer.Glob
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
variable [TopologicalSpace R] [TopologicalSpace S] [IsTopologicalRing S]
namespace GlobalTheory.DefTransfer.Glob
theorem _root_.solution (ψ : R ≃+* S) (h1 : Continuous ψ) (h2 : Continuous ψ.symm) (c : R →+* R) (s : S →+* S)
    (h : ∀ a, ψ (c a) = s (ψ a)) (J : Matrix (Fin n) (Fin n) S) (N : GL (Fin n) S)
    (hN : cT s N.val * J * N.val = 1) :
    ∃ j : UJ c (1 : Matrix (Fin n) (Fin n) R) ≃ₜ* UJ s J, ∀ x, (j x).1 = N * bc ψ.toRingHom x.1 * N⁻¹ := by
  have l1 : ∀ x : GL (Fin n) R, bc ψ.symm.toRingHom (bc ψ.toRingHom x) = x := fun x =>
    Units.ext (Matrix.ext fun i j => ψ.symm_apply_apply _)
  have l2 : ∀ x : GL (Fin n) S, bc ψ.toRingHom (bc ψ.symm.toRingHom x) = x := fun x =>
    Units.ext (Matrix.ext fun i j => ψ.apply_symm_apply _)
  have c1 : Continuous (bc (n := Fin n) ψ.toRingHom) := GlobalTheory.AutQuotCompare.continuous_map h1
  have c2 : Continuous (bc (n := Fin n) ψ.symm.toRingHom) := GlobalTheory.AutQuotCompare.continuous_map h2
  refine ⟨{ toFun := fun x => ⟨N * bc ψ.toRingHom x.1 * N⁻¹, (conj_mem_iff s J N hN _).2 ((map_mem_iff ψ c s h _).2 x.2)⟩
            invFun := fun y => ⟨bc ψ.symm.toRingHom (N⁻¹ * y.1 * N), (map_mem_iff ψ c s h _).1 (by
              rw [l2, ← conj_mem_iff s J N hN]
              convert y.2 using 1
              group)⟩
            left_inv := fun x => Subtype.ext (by
              change bc ψ.symm.toRingHom (N⁻¹ * (N * bc ψ.toRingHom x.1 * N⁻¹) * N) = x.1
              rw [← l1 x.1, l2]; congr 1; group)
            right_inv := fun y => Subtype.ext (by
              change N * bc ψ.toRingHom (bc ψ.symm.toRingHom (N⁻¹ * y.1 * N)) * N⁻¹ = y.1
              rw [l2]; group)
            map_mul' := fun x y => Subtype.ext (by
              change N * bc ψ.toRingHom (x.1 * y.1) * N⁻¹ = N * bc ψ.toRingHom x.1 * N⁻¹ * (N * bc ψ.toRingHom y.1 * N⁻¹)
              rw [map_mul]; group)
            continuous_toFun := Continuous.subtype_mk
              ((continuous_const.mul (c1.comp continuous_subtype_val)).mul continuous_const) _
            continuous_invFun := Continuous.subtype_mk
              (c2.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)) _ }, fun x => rfl⟩
end GlobalTheory.DefTransfer.Glob
