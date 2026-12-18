-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.GoodSideLattices.reading_level_zero_of_side_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T09:10:07.131518+00:00
-- url     : https://prove2.me/submissions/6cbba0a9-8303-4aa5-9272-18f5dc8ba422

import Mathlib
import Definitions.hex_7b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationFreeStageTrueGroupColumnChoiceStep
import Definitions.hex_06.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRowBasisFromReferenceTupleQuotient
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsJW
import Definitions.hex_dd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFramesNormAtEqNorm
import Definitions.hex_a1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentSemilinearOfBasis
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_2c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSideReadingLevelZeroMoved
import Theorems.hex_23.hex_be.Thm_GlobalTheory_Mem_R3_Rw_GoodSideLattices_majAt_cast
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_85.hex_4e.Thm_GlobalTheory_Mem_CoordW_exists_jW
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.GoodSideLattices
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.R3.Rw.GoodSideLattices
theorem _root_.solution {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
    {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3)
    (cG : G0 R.Pg D.R.r ≃* G0g D.nd) (hP : Pins R F cG) (hH : Holds R F) (X0 : BaseLevelRowSide D)
    (Y : Read (A3 := A3) R.toRealDat F.lv2 X0) (y : Hd R.toRealDat)
    {E1 : Hs} (jE1 : E1.T →ₗ[ℂ] (y.C F.lv2).Amb 0) (n1 : ℕ) (c1 : Module.Basis (Fin n1) ℂ E1.T)
    (Xo1 : InfinitePlace D.what₂.LL → Matrix (Fin n1) (Fin n1) ℂ) (h1 : RrT F y true jE1 n1 c1 Xo1)
    (ε1 : D.div.RR.V ≃ₗ[D.what₂.LL] (Fin n1 → D.what₂.LL))
    (j1 : ∀ x, HEq (Y.Ish.jE (D.jEE x)).1 (jE1 (∑ i, D.what₂.embLL (ε1 x i) • c1 i)))
    (m1 : ∀ v, v ≠ A3.A.v0 → ∀ x x', Formalism.HermitianLatticesTheory.majAt D.div.RR.b D.div.RR.X v x x' =
      Formalism.HermitianLatticesTheory.majAt (Pi.basisFun D.what₂.LL (Fin n1)) Xo1 v (ε1 x) (ε1 x'))
    {E0 : Hs} (heq_eigen_embedding_zero : E0.T →ₗ[ℂ] (y.C F.lv2).Amb 0) (n0 : ℕ) (c0 : Module.Basis (Fin n0) ℂ E0.T)
    (Xo0 : InfinitePlace D.what₂.LL → Matrix (Fin n0) (Fin n0) ℂ) (h0 : RrT F y false heq_eigen_embedding_zero n0 c0 Xo0)
    (ε0 : X0.s.RR.V ≃ₗ[D.what₂.LL] (Fin n0 → D.what₂.LL))
    (j0 : ∀ x, HEq (Y.Iz.jE (X0.s.jEE x)).1 (heq_eigen_embedding_zero (∑ i, D.what₂.embLL (ε0 x i) • c0 i)))
    (m0 : ∀ v, v ≠ A3.A.v0 → ∀ x x', Formalism.HermitianLatticesTheory.majAt X0.s.RR.b X0.s.RR.X v x x' =
      Formalism.HermitianLatticesTheory.majAt (Pi.basisFun D.what₂.LL (Fin n0)) Xo0 v (ε0 x) (ε0 x'))
    (rr : (RowSide.sharp D).RRDef) (rr0 : X0.s.RRDef) : Nonempty (RationalReadingWithoutCongruence R F X0 Y) := by
  obtain ⟨jW, hjW⟩ := GlobalTheory.Mem.CoordW.exists_jW D G Pl0 I0 T A3 Ks R F cG hP hH Y.mj
  obtain ⟨rfl, a1, b1⟩ := h1
  obtain ⟨rfl, a0, b0⟩ := h0
  refine ⟨⟨ε1.symm, ε0.symm, fun x => ?_, fun x => ?_, fun v hv x x' => ?_, fun v hv x x' => ?_, rr, rr0, jW, hjW⟩⟩
  · have h := j1 (ε1.symm x)
    rw [ε1.apply_symm_apply] at h
    exact (eq_of_heq h).trans (a1 x)
  · have h := j0 (ε0.symm x)
    rw [ε0.apply_symm_apply] at h
    exact (eq_of_heq h).trans (a0 x)
  · rw [m1 v hv, ε1.apply_symm_apply, ε1.apply_symm_apply]
    exact majAt_cast rfl _ Xo1 v (b1 v).1 x x'
  · rw [m0 v hv, ε0.apply_symm_apply, ε0.apply_symm_apply]
    exact majAt_cast rfl _ Xo0 v (b0 v).1 x x'
end GlobalTheory.Mem.R3.Rw.GoodSideLattices
