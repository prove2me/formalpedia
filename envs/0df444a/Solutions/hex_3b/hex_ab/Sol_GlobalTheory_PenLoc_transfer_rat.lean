-- Prove2me | solution 1 for GlobalTheory.PenLoc.transfer_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:11:41.640982+00:00
-- url     : https://prove2.me/submissions/bf799b7a-fc9a-47a5-aa93-1e0433c15880

import Mathlib
import Definitions.hex_45.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepBeforeLastEqSSucc
import Definitions.hex_4e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleFreeLevelLeCompact
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_68.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnKernelDataCompatibleStepCharts
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtKStdOfTwist
import Definitions.hex_4e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPrimeRationalCosetSameOrbitIffLevel
import Definitions.hex_07.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdeleProjectionIntegralReduction
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceProjectionEqOfPrimeComponentEq
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousSwapR
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalData
import Definitions.hex_bf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BcPrVMemLevelVLOfMoves
import Definitions.hex_38.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTupleFreeValue
import Theorems.hex_8d.hex_bd.Thm_GlobalTheory_PenLoc_transfer
import Theorems.hex_f5.hex_ec.Thm_GlobalTheory_PenLoc_locG_seamGL
import Theorems.hex_d1.hex_c8.Thm_Formalism_FourierDecayAlt_P_BranchingSystems_Sys_box
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ff.hex_dc.Thm_Formalism_HN_Rerealization_transfer
import Theorems.hex_32.hex_38.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_GTAlt_transfer
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_99.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_phi
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_96.hex_9c.Thm_Formalism_MainNotions_IntegralHeckeForms_Idx_transfer
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_87.hex_2d.Thm_Formalism_SLP_P_transfer
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_9b.hex_1b.Thm_GlobalTheory_Orb_IsFinFamily_transfer
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_d0.hex_b5.Thm_GlobalTheory_SecRingIso_PresMul_transfer
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_Segre_Embeds_box
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
import Theorems.hex_05.hex_61.Thm_GlobalTheory_TwBridge_LevOrb_phi_mulVec
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.PenVol GlobalTheory.TwBridge.Lev GlobalTheory.TwBridge.LevOrb
open scoped TensorProduct
open GlobalTheory GlobalTheory.PenLoc
open Formalism.L2.Ker Formalism.MainNotions
variable {D : D7} {X : Fields} (s : Seam D X) {n : ℕ}
namespace GlobalTheory.PenLoc
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {A : Type} [Fintype A] [DecidableEq A] {J : Subgroup (GL (A ⊕ Fin 0) k)} (h1 : KOne k _ ≤ J) (hJ : J ≤ KO k _)
    {P : HeightOneSpectrum (𝓞 D.host.E)} (π : D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F →+* k)
    (hπ : ∀ z, IntAtA (F := D.host.F) P z → π z ∈ 𝒪[k]) {ϖ : kˣ}
    (hϖ : π (iA D.host.F D.host.E ((qOf P : ℕ) : D.host.E)) = ϖ) (hϖ1 : valuation k (ϖ : k) < 1) (ι : X.E →+* k)
    (h : ∀ x, π (Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) (s.iE x)) = ι x) (e : A ≃ Fin n)
    {M d : ℕ} (hd : 1 ≤ d) (hM : 2 * M ≤ d) (fr : Sp X.E n ≃ₗ[X.E] Sp X.E n) (Y : Sp X.E n)
    (hy : (fun r => ι (fr.symm Y (e r))) ∈ box A (ϖ ^ M)⁻¹)
    {K f κ : GL (Fin n) (D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)}
    (hK : ∀ x y, π (K.val x y) = ι (fr (Pi.single y 1) x)) (hKJ : phi ι ((Equiv.sumEmpty _ (Fin 0)).trans e) fr ∈ J)
    (hf : GlobalTheory.TwU.CongAt P d (K⁻¹ * f)) (g : Sp X.E n ≃ₗ[X.E] Sp X.E n)
    (hr : GlobalTheory.TwU.CongAt P d ((f⁻¹ * κ * f)⁻¹ * GlobalTheory.TwU.ratA D.host.F (GlobalTheory.TwU.seamGL s g))) :
    phi ι ((Equiv.sumEmpty _ (Fin 0)).trans e) g ∈ cosStab J (box A (ϖ ^ M)) (Submodule.Quotient.mk fun r => ι (fr.symm Y (e r))) ↔
      locG π ((Equiv.sumEmpty _ (Fin 0)).trans e) κ ∈ cosStab J (box A (ϖ ^ M)) (Submodule.Quotient.mk fun r => ι (Y (e r))) := by
  have hkb : locG π ((Equiv.sumEmpty _ (Fin 0)).trans e) K = phi ι ((Equiv.sumEmpty _ (Fin 0)).trans e) fr :=
    Units.ext (Matrix.ext fun x y => hK _ _)
  have := transfer h1 hJ π hπ hϖ hϖ1 ((Equiv.sumEmpty _ (Fin 0)).trans e) hd hM hy (hkb ▸ hKJ) hf hr
  rwa [locG_seamGL s π ι h, hkb, phi_mulVec e _ (fun _ => rfl), LinearEquiv.apply_symm_apply] at this
end GlobalTheory.PenLoc
