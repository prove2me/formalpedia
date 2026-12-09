-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.hU_isHgt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T17:37:54.499496+00:00
-- url     : https://prove2.me/submissions/5bff209d-5a08-449b-b9fd-a04da02bde09

import Mathlib
import Definitions.hex_aa.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KvFintype
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveLocalUnitaryToGLStatement
import Definitions.hex_76.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemMaximalCompactIffIntegralImageStatement
import Definitions.hex_c9.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusUpperParabolicLocalStatement
import Definitions.hex_e3.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalizedValuationUniformizerStatement
import Definitions.hex_1b.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalImageOfUnipotentElementStatement
import Definitions.hex_73.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveReductionMaximalCompactStatement
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlobalHermitianLocalApproximationStatement
import Definitions.hex_b9.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterPairingLocalHermitianStatement
import Definitions.hex_00.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumCharacterOrthogonalityMatricesStatement
import Definitions.hex_ac.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankResidueLeRankGenericStatement
import Definitions.hex_fa.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfCharacterTrivialOnLatticeStatement
import Definitions.hex_41.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsResidueCharacterOfConductorStatement
import Definitions.hex_bc.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceRankCutOfAlternative
import Theorems.hex_2a.hex_8c.Thm_GlobalTheory_CompanionTheory_Jp_hU_thU
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_c4.hex_43.Thm_GlobalTheory_LocIntw_hgtUp_mul
import Theorems.hex_81.hex_ac.Thm_GlobalTheory_LocIntw_isIwasawaUp_fin
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b7.hex_7a.Thm_GlobalTheory_T_bijective_local_unitary_to_GL
import Theorems.hex_40.hex_bb.Thm_GlobalTheory_T_mem_maximal_compact_iff_integral_image
import Theorems.hex_67.hex_81.Thm_GlobalTheory_T_modulus_upper_parabolic_local
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS
open IsDedekindDomain NumberField
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
namespace GlobalTheory.CompanionTheory.Jp
theorem _root_.solution (D : D7) (n : ℕ) (v : Pl D) (τ : D.host.E →ₐ[D.host.F] Fv D.host.F v) :
    IsHgt (O := Ov D v) (nvL D v) (hU D n v τ) := by
  intro a d b κ
  obtain ⟨y, hy⟩ := (GlobalTheory.T.bijective_local_unitary_to_GL D n v τ).2 (pM a d b)
  obtain ⟨k, hk⟩ := (GlobalTheory.T.bijective_local_unitary_to_GL D n v τ).2 (inL κ)
  have hkK : k ∈ GlobalTheory.LocIntw.KUpFin D.sp.cm.sig (Jst D n) v := (GlobalTheory.T.mem_maximal_compact_iff_integral_image D n v τ k).2 ⟨κ, hk.symm⟩
  obtain ⟨hyP, hab⟩ := GlobalTheory.T.modulus_upper_parabolic_local D n v τ y a d b hy
  rw [← hy, ← hk, ← map_mul, hU_thU]
  exact (GlobalTheory.LocIntw.hgtUp_mul (GlobalTheory.LocIntw.isIwasawaUp_fin D n v) ⟨y, hyP⟩ hkK).trans hab
end GlobalTheory.CompanionTheory.Jp
