-- Prove2me | solution 1 for GlobalTheory.SecJet.Orders.jetVal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:48:34.205035+00:00
-- url     : https://prove2.me/submissions/8d6f50b0-7d5d-4ada-874e-761ad3b1aaab

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_94.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentLinearCombinationIsTangent
import Definitions.hex_32.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFiltrationSectionCombination
import Theorems.hex_01.hex_ab.Thm_GlobalTheory_SecJet_Orders_topCoeff_eq
import Theorems.hex_b0.hex_c8.Thm_GlobalTheory_SecJet_Orders_valR_eq
import Theorems.hex_08.hex_61.Thm_GlobalTheory_SecJet_Orders_linePt_single
import Theorems.hex_ed.hex_3a.Thm_GlobalTheory_SecJet_Orders_fst_vh_tangent
import Theorems.hex_66.hex_65.Thm_GlobalTheory_SecJet_Orders_lineMap_vh
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_63.hex_51.Thm_GlobalTheory_HolLieFrame_isTangent_one
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_da.hex_b6.Thm_GlobalTheory_KS_SquareField_isTangent_one
import Theorems.hex_aa.hex_bc.Thm_GlobalTheory_KS_VertFib_top_le_epsPt
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
noncomputable section
open GlobalTheory GlobalTheory.SecJet GlobalTheory.SecJet.Orders
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.SecJet.Orders
theorem _root_.solution {y : epsR R ⟶ G} (hy : IsTangent y) {U : G.left.Opens} (he : ⊤ ≤ orig G ⁻¹ᵁ U) (k : ℕ)
    (u z : Γ(G.left, U)) (hz : vh (orig G) U he z = 0) :
    jetVal y k U (u * z ^ k) = vh (orig G) U he u *
      (vh (A := DualNumber R) y.left U (top_le_tangent hy he) z).snd ^ k * k.factorial := by
  rw [jetVal]
  erw [valR_eq _ _ (top_le_epsPt hy he k)]
  rw [map_mul, map_pow]
  refine (topCoeff_eq _ _ (vh (A := DualNumber R) y.left U (top_le_tangent hy he) z).snd ?_ ?_).trans ?_
  · erw [lineMap_vh hy isTangent_one he 0 (linePt_zero hy), fst_vh_tangent isTangent_one he, hz]
  · intro a
    erw [lineMap_vh hy hy he _ (linePt_single hy a)]
  · erw [lineMap_vh hy isTangent_one he 0 (linePt_zero hy), fst_vh_tangent isTangent_one he]
end GlobalTheory.SecJet.Orders
