-- Prove2me | solution 1 for GlobalTheory.DetEqv.BlockForm.mul_leviEmb_natAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:18:53.844978+00:00
-- url     : https://prove2.me/submissions/0a1ae03e-7bb5-4658-800e-068766dae346

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitWeilEquivariantFunctionalBlock
import Theorems.hex_3a.hex_33.Thm_GlobalTheory_DetEqv_BlockForm_blockIndex_zero
import Theorems.hex_d8.hex_61.Thm_GlobalTheory_DetEqv_BlockForm_blockIndex_one
import Theorems.hex_8a.hex_d9.Thm_GlobalTheory_DetEqv_BlockForm_mul_apply_natAdd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.BlockForm
variable {k : Type} [Field k] [TopologicalSpace k]
omit [TopologicalSpace k]
namespace GlobalTheory.DetEqv.BlockForm
theorem _root_.solution (n x m : ℕ) (X : Matrix (Fin n) (Fin (x + m)) k) (g : GL (Fin (![x, m] 1)) k)
    (i : Fin n) (j : Fin m) :
    (X * ((leviEmb k (GlobalTheory.ThK.MidJac.e2 x m) (Pi.mulSingle (1 : Fin 2) g) :
      GL (Fin (x + m)) k) : Matrix (Fin (x + m)) (Fin (x + m)) k)) i (Fin.natAdd x j) =
      ∑ l : Fin m, X i (Fin.natAdd x l) * g.val l j := by
  refine mul_apply_natAdd X _ g.val i j (fun l => ?_) (fun l => ?_)
  · have h := leviEmb_apply_ne k (GlobalTheory.ThK.MidJac.e2 x m) (Pi.mulSingle (1 : Fin 2) g)
      (by decide : (0 : Fin 2) ≠ 1) l j
    exact (congrArg₂ _ (blockIndex_zero x m l).symm (blockIndex_one x m j).symm).trans h
  · have h := leviEmb_apply_same k (GlobalTheory.ThK.MidJac.e2 x m) (Pi.mulSingle (1 : Fin 2) g) 1 l j
    rw [Pi.mulSingle_eq_same] at h
    exact (congrArg₂ _ (blockIndex_one x m l).symm (blockIndex_one x m j).symm).trans h
end GlobalTheory.DetEqv.BlockForm
