-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E2.conv_eq_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:15:13.171265+00:00
-- url     : https://prove2.me/submissions/e7161f0b-e292-48cf-8425-7fc02c26d4b8

import Definitions.hex_d9.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_OrthogonalKeepingHolds
import Definitions.hex_ad.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_AlmostEverywhereEigen_ConvEqOfIsROp
import Theorems.hex_e3.hex_bb.Thm_GlobalTheory_CompanionTheory_KernelBasic_kerBasic
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_7c.hex_5f.Thm_PositivityTheory_Rg_BcB_E1_kerBasic
import Theorems.hex_23.hex_b1.Thm_PositivityTheory_Rg_BcB_E1_ratProper_holds
import Theorems.hex_14.hex_e4.Thm_PositivityTheory_Rg_BcB_E2_P_convcont
import Theorems.hex_73.hex_b4.Thm_PositivityTheory_Rg_BcB_E2_P_unfold
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E2
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} {ι : Type} [Fintype ι]
namespace PositivityTheory.Rg.BcB.E2
theorem _root_.solution (D : Dom E a b) {Φ : Matrix ι ι (H E a b → ℂ)} (h : IsTestM Φ) {f : ι → H E a b → ℂ}
    (hc : ∀ i, Continuous (f i)) (hl : LeftInv f) (i : ι) (x : H E a b) :
    conv D.μ Φ f i x = ∑ j, ∫ y, kerH (Φ i j) x y * f j y ∂D.ν :=
  Finset.sum_congr rfl fun j _ => ((P.unfold kerBasic P.convcont (ctx ratProper_holds D) (Φ i j) (f j) (h i j) (hc j)
    fun γ hγ z => hl j ⟨γ, hγ⟩ z).1 x).symm
end PositivityTheory.Rg.BcB.E2
