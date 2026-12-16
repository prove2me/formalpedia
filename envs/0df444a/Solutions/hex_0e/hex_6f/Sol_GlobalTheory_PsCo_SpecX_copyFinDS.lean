-- Prove2me | solution 1 for GlobalTheory.PsCo.SpecX.copyFinDS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:48:40.523576+00:00
-- url     : https://prove2.me/submissions/92438a74-b4aa-4848-a003-5086867e4c2f

import Mathlib
import Definitions.hex_ef.hex_ec.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_HasDSComp
import Definitions.hex_c8.hex_b2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_ExistsIrreducibleSubrepresentationBis
import Definitions.hex_3c.hex_98.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_CompSt
import Definitions.hex_54.hex_e1.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_CptSt
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_AdmissibleRepresentationFactorisation
import Definitions.hex_43.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TestFnConstTermVanishX
import Definitions.hex_c4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonFieldTypeVanishingX
import Definitions.hex_b2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrrUnitaryTraceNeZeroCopyFinDSX
import Definitions.hex_d0.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDSComp
import Theorems.hex_6a.hex_7d.Thm_GlobalTheory_PsCo_SpecX_hasDSComp
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_6e.hex_55.Thm_GlobalTheory_AutomorphicL2Unitary_isSubrep_top
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_c1.hex_f9.Thm_GlobalTheory_FinPartIrrAdm_irreducible
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_6d.hex_0e.Thm_GlobalTheory_IwSplitFrame_ff
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_43.hex_7d.Thm_GlobalTheory_Orb_IsTestFin_isFinFamily
import Theorems.hex_ef.hex_ca.Thm_GlobalTheory_PsCo_Plug_copyTraceT
import Theorems.hex_70.hex_8f.Thm_GlobalTheory_Published_AdmissibleClosure_irreducible
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0d.hex_cf.Thm_GlobalTheory_T_admissibleRep_hasTrace_finiteAdelicPureTensorFunction
import Theorems.hex_e2.hex_21.Thm_GlobalTheory_T_irreducibleUnitaryRep_eq_finiteSmoothPart_tensor_discreteSeries
import Theorems.hex_ac.hex_92.Thm_MainStatements_Flath2_hasDSComp
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestDataX PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.SpecX
open GlobalTheory GlobalTheory.SpecTraceProof MainStatements.Flath2
namespace GlobalTheory.PsCo.SpecX
theorem _root_.solution (h1 : IrredSt) (h2 : CompSt) (h4 : AdmSt) : GlobalTheory.Published.DiscreteSeriesClassification →  True → True → ∀ (D : D7) (V : HSp D) (lam : D.what₂.Tau → Fin V.rank → ℤ) (S : D.what₂.Tau → SPar) (M : DSModel V S) (T : TypeDataG V) (U : AuxiliaryPlaceHermitianSpace V) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)) (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (fa : ∀ w, GArch D.sp.cm.sig V.gram w → ℂ) (ff : ∀ v, GLoc D.sp.cm.sig V.gram v → ℂ), IsTestDataX V lam M T U μa μf μ fa ff → ∀ ν, IsFinMeas V μf ν → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : GA D V →* (H →L[ℂ] H)), IsIrrUnitary π → (∀ f ∈ CcGA V, IsCompactOperator (repOp π μ f)) → ∀ c : ℂ, HasTrace (repOp π μ (tensor D.sp.cm.sig V.gram fa ff)) c → c ≠ 0 → ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (σ : Representation ℂ (GfC V) W), σ.IsIrreducible ∧ IsAdmissible σ ∧ IsCopyFinDS σ M π ⊤ ∧ GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.HasTrace ν σ (finFn V ff) c := by
  intro hDS hHC hPC D V lam S M T U μa μf μ _ _ fa ff hTD ν hν H _ _ _ π hπ hcp c hc hc0
  have hcomp : HasDSComp M π := hasDSComp h1 h2 hDS hHC hPC D V lam S M T U μa μf μ fa ff hTD H π hπ c hc hc0
  have hU : GlobalTheory.AutomorphicL2Unitary.IsSubrep π ⊤ := GlobalTheory.AutomorphicL2Unitary.isSubrep_top
  have hcopy := GlobalTheory.T.irreducibleUnitaryRep_eq_finiteSmoothPart_tensor_discreteSeries D V S M H π hπ hcomp hU
  have hadm := h4 D V S M μ H π hπ.unitary hcp hU
  have hirr := GlobalTheory.FinPartIrrAdm.irreducible hπ hcomp hU hadm
  haveI : ν.IsHaarMeasure := hν.1
  have hfam : IsFinFamily D.sp.cm.sig V.gram (frameLat V) ff := hTD.2.2.2.2.2.2.isFinFamily
  obtain ⟨⟨c', hc'⟩, -⟩ := GlobalTheory.T.admissibleRep_hasTrace_finiteAdelicPureTensorFunction D V ν ff hfam _ (finPartDSSm M hU) hadm
  have hπc' := GlobalTheory.PsCo.Plug.copyTraceT D V lam S M T U μa μf μ fa ff hTD ν hν H π hπ _ (finPartDSSm M hU) hirr hadm hcopy c' hc'
  have hcc : c' = c := hπc'.2.symm.trans hc.2
  subst hcc
  exact ⟨_, _, _, finPartDSSm M hU, hirr, hadm, hcopy, hc'⟩
end GlobalTheory.PsCo.SpecX
