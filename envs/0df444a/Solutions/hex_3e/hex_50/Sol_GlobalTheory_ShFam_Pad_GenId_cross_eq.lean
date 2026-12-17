-- Prove2me | solution 1 for GlobalTheory.ShFam.Pad.GenId.cross_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:14:45.817843+00:00
-- url     : https://prove2.me/submissions/925b6523-7025-4250-afb4-3de84b090b9f

import Mathlib
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Definitions.hex_55.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsClosedImmersionBaseChange
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_7b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsLogGrNormSubLe
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitSectionOfLocalValues
import Definitions.hex_c1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsScfEmbeddingDvd
import Definitions.hex_7d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPointOfIntegralPoint
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPoints
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_0c.hex_d6.Thm_GlobalTheory_ShFam_Pad_Pull_chart_tri
import Theorems.hex_2b.hex_ac.Thm_GlobalTheory_ShFam_Pad_Pull_exists_fromSpec
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Pad.GenId
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) {Z : LocM.Mdl Y i₀}
include hp hW
variable {b b' : Bool} {st st' : ((E →+* ℂ) × ℕ) ⊕ ℕ} {x : Letter Dw}
omit hp hW
namespace GlobalTheory.ShFam.Pad.GenId
theorem _root_.solution (hty : ∀ τ k, k ≤ Dw.mult τ → k ∈ Z.ty τ) (M : LineModel Z b st x) (M' : LineModel Z b' st' x)
    {k : Type} [Field k] {w : Sp k ⟶ Z.X} {a a' : Fin Z.m} {i : Fin M.L.n} {j : Fin M'.L.n}
    (ha : ⊤ ≤ w ⁻¹ᵁ (Z.U a).1) (ha' : ⊤ ≤ w ⁻¹ᵁ (Z.U a').1) (hi : ⊤ ≤ w ⁻¹ᵁ M.L.U i) (hj : ⊤ ≤ w ⁻¹ᵁ M'.L.U j) :
    valF w _ (M'.r a j).val * valF w _ (M.r a' i).val = valF w _ (M'.r a' j).val * valF w _ (M.r a i).val := by
  obtain ⟨φ, h⟩ := exists_fromSpec (Z.U a).2 w ha
  obtain ⟨φ', h'⟩ := exists_fromSpec (Z.U a').2 w ha'
  replace h : spMap φ ≫ Z.chart a = w := h
  replace h' : spMap φ' ≫ Z.chart a' = w := h'
  obtain ⟨d, d1, d2⟩ := chart_tri Z hty h h' x.1 x.2
  have e := M.chart k a a' i φ φ' d (h.trans h'.symm) (h ▸ hi) d1 (by rwa [← Category.assoc, h])
  have e' := M'.chart k a a' j φ φ' d (h.trans h'.symm) (h ▸ hj) d1 (by rwa [← Category.assoc, h])
  rw [h] at e e'
  rw [e, e']
  ring
end GlobalTheory.ShFam.Pad.GenId
