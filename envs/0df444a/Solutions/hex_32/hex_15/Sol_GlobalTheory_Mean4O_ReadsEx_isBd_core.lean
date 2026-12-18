-- Prove2me | solution 1 for GlobalTheory.Mean4O.ReadsEx.isBd_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:57:29.184786+00:00
-- url     : https://prove2.me/submissions/353978f6-1d3a-4672-8572-ad42d1d86279

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_cd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCalcNumOn
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_99.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointBelowAlgebraic
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEq
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Definitions.hex_61.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalModelOverProjective
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinsumSubConst
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelPresentingDivisor
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FamilyMetricsSmoothStatement
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetryStatement
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetricStatement
import Definitions.hex_a3.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsConnectedStatement
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_5d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponentStatement
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoverFunctionFieldEmbeddingStatement
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndexStatement
import Definitions.hex_61.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLineBundleInducedStatement
import Definitions.hex_0c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationInducedMetricStatement
import Definitions.hex_a3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessianRelationLinearCombinationStatement
import Definitions.hex_fc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChIntPullbackEqMongeAmpereStatement
import Definitions.hex_b8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionLogNormStatement
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_44.hex_23.Thm_GlobalTheory_Cartier_CartierDiv_genericPoint_notMem_supp
import Theorems.hex_b0.hex_08.Thm_GlobalTheory_CxPts_t2Space_cxPts_of_isProjOver
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_5f.hex_4a.Thm_GlobalTheory_HodgeDomain_BdData_r_eq
import Theorems.hex_f4.hex_cf.Thm_GlobalTheory_IsPolynomialFunction_continuous
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_b3.hex_37.Thm_GlobalTheory_Mean4O_Setup_CoreWith_r_eq
import Theorems.hex_82.hex_db.Thm_GlobalTheory_Mean4O_isBd_fsPot
import Theorems.hex_12.hex_16.Thm_GlobalTheory_Mean4O_isBd_of_isBdSec
import Theorems.hex_f1.hex_c1.Thm_GlobalTheory_ShFam_IsBdOf_r_eq
import Theorems.hex_01.hex_19.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_liesIn_genBd_iff
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_44.hex_1f.Thm_GlobalTheory_T_complex_points_connected
import Theorems.hex_46.hex_60.Thm_GlobalTheory_T_divisor_norm_pullback_component
import Theorems.hex_0a.hex_ee.Thm_GlobalTheory_T_exists_bounded_section_log_norm
import Theorems.hex_25.hex_9b.Thm_GlobalTheory_T_flag_component_projection_smooth
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.ReadsEx
open InhabCalc CalcModel
variable {D : D7} {O : Setup D}
namespace GlobalTheory.Mean4O.ReadsEx
theorem _root_.solution (h : O.Core) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ) :
    IsBd (atlasOf (O.var c) σ) {z | (O.Φ.C c).π (under z) ∈ genBd O.s.T.Z} (O.met.r c σ) (fsPot _ σ) := by
  obtain ⟨x, P, h⟩ := h
  have := GlobalTheory.T.complex_points_connected _ (O.var c) σ
  have := CxPts.t2Space_cxPts_of_isProjOver σ (O.var c).isProjOver
  obtain ⟨L, t, h₁⟩ := GlobalTheory.T.exists_bounded_section_log_norm _ (O.var c) σ x.m (fun i => (x.cpt i).preimage (O.Φ.C c).π.continuous)
    (fun i z => x.nrm _ i ((O.Φ.C c).down z))
    (fun i => GlobalTheory.T.divisor_norm_pullback_component D _ _ _ _ _ O.s O.Φ c _ _ _ (GlobalTheory.T.flag_component_projection_smooth D _ _ _ _ _ O.s O.Φ c) (x.nrm_div _ i))
    (fun i hi => CartierDiv.genericPoint_notMem_supp (O.Φ.C c).bd (((O.Φ.C c).bd_supp _).2
      (x.cpt_list.2.1.le (Set.mem_iUnion.2 ⟨i, hi⟩))))
  rw [h.r_eq, show {z : Pts (O.var c) σ | (O.Φ.C c).π (under z) ∈ genBd O.s.T.Z} = _ from
    Set.ext fun z => x.liesIn_genBd_iff ((O.Φ.C c).down z)]
  exact isBd_of_isBdSec _ _ _ _ _ _ L t (isBd_fsPot σ).2.2.1 (isBd_fsPot σ).2.2.2.1 h₁
end GlobalTheory.Mean4O.ReadsEx
