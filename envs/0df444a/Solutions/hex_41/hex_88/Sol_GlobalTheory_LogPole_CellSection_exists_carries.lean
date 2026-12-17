-- Prove2me | solution 1 for GlobalTheory.LogPole.CellSection.exists_carries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:37:51.436791+00:00
-- url     : https://prove2.me/submissions/4e97c590-5a9f-45eb-bf9b-4a54752dbc14

import Mathlib
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorIsCombinationEigenbasisFlagSpacePoint
import Definitions.hex_64.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellFramedPointVectorsLowerTriangularEigenbas
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellEigenbasisCombinationCoeffUnique
import Definitions.hex_9d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigCellPointEqOfBaseAndCellCoordinatesEq
import Definitions.hex_22.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBigCellSectionOverBasicOpenInterior
import Theorems.hex_ed.hex_ff.Thm_GlobalTheory_LogPole_CellSection_exists_frPt_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogPole GlobalTheory.LogPole.CellSection
open GlobalTheory.Reg GlobalTheory.FlagMod MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable (TF : TorFlag Xo c) {U : TF.Y.X.affineOpens} {n : ℕ} {e : (Σ τ : E →+* ℂ, Fin (Dw.mult τ)) ≃ Fin n}
  {v : Fin n → (Sp (DualNumber Γ(TF.Y.X, U.1)) ⟶ TF.Y.t.G.left)}
namespace GlobalTheory.LogPole.CellSection
theorem _root_.solution (Z : Comp Xo c) (hv : IsEigBasis TF U e v) {S : Type} [CommRing S] (x : Sp S ⟶ TF.Y.X)
    (hU : ⊤ ≤ x ⁻¹ᵁ U.1) (hI : ⊤ ≤ x ⁻¹ᵁ LogKS.interior TF.Y) (hB : ⊤ ≤ x ⁻¹ᵁ barComp TF.Y Z) (M : MChart TF.Y)
    (hM : ⊤ ≤ x ⁻¹ᵁ M.U) (T : ∀ σ : E →+* ℂ, Matrix (Fin (Dw.mult σ)) (Fin (Dw.mult σ)) S)
    (hT : ∀ σ, IsUnit (T σ).det) :
    ∃ z : Sp S ⟶ Y₀ TF.X Z, z ≫ toBase TF Z = x ∧ Carries TF Z hv z x hU T := by
  obtain ⟨inst, P, hP, hvec⟩ := exists_frPt_mul TF hv x hU hI M hM T hT
  have hπ : TF.X.ptY P ≫ TF.X.π = x := (TF.X.lies_ptY P).1.trans hP
  have hY : ⊤ ≤ TF.X.ptY P ⁻¹ᵁ (TF.X.π ⁻¹ᵁ barComp TF.Y Z) := by
    rw [← Scheme.Hom.comp_preimage, hπ]; exact hB
  have hr : Set.range (TF.X.ptY P) ⊆ Set.range (inc₀ TF.X Z) := by
    rintro _ ⟨s, rfl⟩; exact ⟨⟨_, hY (Set.mem_univ s)⟩, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z ≫ inc₀ TF.X Z = TF.X.ptY P := ⟨_, IsOpenImmersion.lift_fac _ _ hr⟩
  exact ⟨z, by rw [← Category.assoc, hz, hπ], inst, P, hP, hz, hvec⟩
end GlobalTheory.LogPole.CellSection
