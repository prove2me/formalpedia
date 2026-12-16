-- Prove2me | solution 1 for GlobalTheory.FlatTw.TwSec.const_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:24:45.984384+00:00
-- url     : https://prove2.me/submissions/b4a6a5f9-a559-4b5a-be50-9fd10db7d09f

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_7a.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FlatSecInhabited
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_0f.hex_69.Thm_GlobalTheory_FlatLine_lineDeg_num
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.FlatTw
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine
  GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ)
variable {U x}
open GlobalTheory.FlatTw.TwSec
variable {Z : Comp Xo c} {G₀ G₁ : WTZ E}
namespace GlobalTheory.FlatTw.TwSec
theorem _root_.solution (h : HasPts U Z) (a : c.F) (ha : a ≠ 0) :
    (const x h a ha).sig = a • idem Z ∧ (∀ σ, (const x h a ha).cInf σ = ‖σ a‖) ∧
      (∀ w, (const x h a ha).lo w = vAdd w a) ∧ (∀ w, (const x h a ha).hi w = vAdd w a) ∧
      (const x h a ha).degLo = 0 := by
  have h1 : ∀ σ, (const x h a ha).cInf σ = ‖σ a‖ := fun σ => mul_one _
  have h2 : ∀ w, (const x h a ha).lo w = vAdd w a := fun w => (zero_add _).trans (add_zero _)
  refine ⟨rfl, h1, h2, h2, ?_⟩
  rw [degLo, funext h1, funext h2]
  exact lineDeg_num ha
end GlobalTheory.FlatTw.TwSec
