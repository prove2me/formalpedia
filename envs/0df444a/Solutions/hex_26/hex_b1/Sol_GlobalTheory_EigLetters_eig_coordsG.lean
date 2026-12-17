-- Prove2me | solution 1 for GlobalTheory.EigLetters.eig_coordsG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:41:22.808093+00:00
-- url     : https://prove2.me/submissions/f7c0d145-69e8-4605-8835-2e827ed13b06

import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_20.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeE
import Definitions.hex_cd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagPointTangentDualNumber
import Theorems.hex_bb.hex_2d.Thm_GlobalTheory_EigLetters_tvG_tv
import Theorems.hex_51.hex_45.Thm_GlobalTheory_EigLetters_combG_iff
import Theorems.hex_9e.hex_34.Thm_GlobalTheory_EigLetters_eig_iffG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_FrameGen_TraitBasis_basis
import Theorems.hex_15.hex_60.Thm_GlobalTheory_FrameTangent_isTanAtG_of
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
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
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EigLetters
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {Ω : Type} [Field Ω] [Algebra c.F Ω] (y : FlagPt Z Ω) (hA : algebraMap c.F Ω = y.fK)
include hA
namespace GlobalTheory.EigLetters
theorem _root_.solution (τ : E →+* ℂ) (n : TanM (y.y ≫ GlobalTheory.Toroidal.genι Z) Z.t.G)
    (hn : IsEigV (actR (x0 := y.y ≫ GlobalTheory.Toroidal.genι Z) (S := Ω) Z.t.act) (embK c τ) n) :
    ∃! a : Fin (Dw.mult τ) → Ω, n = ∑ i, a i • tvG (y.tan τ i) := by
  have hw := isTanAtG_of (t := Z.t) (x0 := y.y ≫ GlobalTheory.Toroidal.genι Z) (tv n) (tv_mem n)
  have heig := (eig_iffG y hA τ hw).2 ((tvG_tv n).symm ▸ hn)
  obtain ⟨a, ha, hu⟩ := y.basis τ _ hw heig
  refine ⟨a, ?_, fun b hb => hu b ?_⟩
  · rw [← tvG_tv n]
    exact (combG_iff (y.u τ) (y.tan τ) a hw).1 ha
  · refine (combG_iff (y.u τ) (y.tan τ) b hw).2 ?_
    rw [tvG_tv n]
    exact hb
end GlobalTheory.EigLetters
