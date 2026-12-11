-- Prove2me | solution 1 for GlobalTheory.PsCo.Plug.hyperX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-11T05:02:03.533936+00:00
-- url     : https://prove2.me/submissions/ecbd3b81-0964-4d57-9ef3-fbda865307b6

import Mathlib
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonFieldTypeVanishingX
import Definitions.hex_ef.hex_ec.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_HasDSComp
import Definitions.hex_c8.hex_b2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_ExistsIrreducibleSubrepresentationBis
import Definitions.hex_3c.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_CompSt
import Definitions.hex_54.hex_e1.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_CptSt
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_AdmissibleRepresentationFactorisation
import Mathlib.LinearAlgebra.Lagrange
import Definitions.hex_fd.hex_37.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_UnitarySiegelSets_SiegelSetUnitaryHolds
import Definitions.hex_2f.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_RegClassIntHolds
import Definitions.hex_10.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllTraceOfMiddleX
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_44.hex_80.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_arch
import Theorems.hex_38.hex_65.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_loc
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_c5.hex_7b.Thm_GlobalTheory_AdelicU_placeOf_bijective
import Theorems.hex_7b.hex_3d.Thm_GlobalTheory_ArchVanish_isMulCommutative_cent_projArch_ratEmb
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_6a.hex_00.Thm_GlobalTheory_Orb_IsTestArchGX_mem
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_43.hex_7d.Thm_GlobalTheory_Orb_IsTestFin_isFinFamily
import Theorems.hex_91.hex_e3.Thm_GlobalTheory_Orb_isMulRightInvariant_cent
import Theorems.hex_6c.hex_09.Thm_GlobalTheory_Orb_isRegSS_archMat_iff
import Theorems.hex_99.hex_d6.Thm_GlobalTheory_Orb_isRegSS_projArch_ratEmb
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_1c.hex_bd.Thm_GlobalTheory_RatAut_IsRat_mem
import Theorems.hex_10.hex_94.Thm_GlobalTheory_SplitFlip_Grid_exists_isGood
import Theorems.hex_fe.hex_d6.Thm_GlobalTheory_SplitTorusZero_zeroClause_of_conj
import Theorems.hex_65.hex_bf.Thm_GlobalTheory_T_centralizer_regular_levi_commutative_noncompact
import Theorems.hex_14.hex_9d.Thm_GlobalTheory_T_exists_conj_mem_standardLevi_of_reducible_charpoly
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_TrEll_HasCls_mem
import Theorems.hex_8c.hex_35.Thm_GlobalTheory_TruncKer_exists_isGood
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_UnfoldRat_unfold
import Theorems.hex_9c.hex_7c.Thm_GroundTheory_Automorphic_AdelicGLn_locallyCompactSpace
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestDataX NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
open GlobalTheory.IndefiniteRowSideFullHecke.NonFieldTypeVanishingAlt GlobalTheory.Chamber GlobalTheory.Cusp GlobalTheory.ArchVanish
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Plug
open MainStatements.WeightKernel
set_option maxHeartbeats 1000000
namespace GlobalTheory.PsCo.Plug
theorem _root_.solution : CuspAny → ArchZero → GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms.RegularSemisimple → HyperZeroX := by
  intro hCA hAZ hRS D V lam S M T U μa μf μ _ _ fa ff hTD γ hreg hirr hna
  obtain ⟨Φ, L, a, hgood⟩ := exists_isGood V
  obtain ⟨g, P, hpar, hne, hmem⟩ := GlobalTheory.T.exists_conj_mem_standardLevi_of_reducible_charpoly hTD.1.pos hRS Φ γ hreg hirr hna
  refine GlobalTheory.SplitTorusZero.zeroClause_of_conj μ _ γ g ?_
  set γ0 := g * γ * g⁻¹ with hγ0
  have hreg0 : IsRegSS γ0.1.1 := by
    show IsRegSS ((g.1 : Matrix (Fin V.rank) (Fin V.rank) D.host.E) * γ.1.1 * ((g.1)⁻¹ : GL (Fin V.rank) D.host.E).1)
    unfold IsRegSS
    rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj]
    exact hreg
  obtain ⟨hodd, -, -, hNF, hRP, hA, hF⟩ := hTD
  have hff := hF.isFinFamily
  haveI : ∀ w, (μa w).IsHaarMeasure := hRP.haar_arch
  haveI : ∀ v, (μf v).IsHaarMeasure := hRP.haar_loc
  obtain ⟨w⟩ : Nonempty (InfinitePlace D.host.F) := inferInstance
  have hnc := (GlobalTheory.T.centralizer_regular_levi_commutative_noncompact D V Φ P hpar γ0 hreg0 hmem).2.2 (Finset.nonempty_iff_ne_empty.1 hne) w
  have hcm := isCMExt_host D
  have horb : ∀ (ds : Measure (cent (projArch D.sp.cm.sig V.gram w (rat V γ0)))) [ds.IsHaarMeasure]
      [ds.IsMulRightInvariant], HasOrbInt (μa w) (projArch D.sp.cm.sig V.gram w (rat V γ0)) ds (fa w) 0 := by
    obtain ⟨ρ, rfl⟩ := (placeOf_bijective D).2 w
    intro ds _ _
    haveI := (M.ds ρ).1
    have hs : IsRegSS (matAt V ρ (projArch D.sp.cm.sig V.gram (placeOf D ρ) (rat V γ0))) :=
      (isRegSS_archMat_iff hcm (embOverOf D ρ)).2 (isRegSS_projArch_ratEmb hreg0 _)
    exact (hA ρ).orb_noncompact _ hs hnc ds
  obtain ⟨ds, hds1, hds2⟩ : ∃ ds : Measure (cent (projArch D.sp.cm.sig V.gram w (rat V γ0))),
      ds.IsHaarMeasure ∧ ds.IsMulRightInvariant := by
    haveI : LocallyCompactSpace (cent (projArch D.sp.cm.sig V.gram w (rat V γ0))) :=
      (isClosed_cent _).locallyCompactSpace
    exact ⟨Measure.haar, inferInstance, isMulRightInvariant_cent
      (isMulCommutative_cent_projArch_ratEmb (σ := D.sp.cm.sig) (J := V.gram) hreg0 w) _⟩
  exact hAZ D V μ fa ff hA.mem hff
    (fun fa' hfa' => hCA D V hodd T U hNF μf hRP.haar_loc ff hF fa' hfa') γ0 hreg0 w (μa w) ds (horb ds)
end GlobalTheory.PsCo.Plug
