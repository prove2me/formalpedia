-- Prove2me | solution 1 for GlobalTheory.WtInterlaceC.weights_top_grid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:38:09.699483+00:00
-- url     : https://prove2.me/submissions/a1b10302-c09f-407a-b3fb-3ae68d9047cb

import Mathlib
import Definitions.hex_0f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCO
import Definitions.hex_82.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BplusOfEquivariant
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_2e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnePowNotMemHeightOneAsIdeal
import Theorems.hex_cc.hex_b7.Thm_GlobalTheory_WtInterlaceC_strictInterlace_of_good
import Theorems.hex_02.hex_46.Thm_GlobalTheory_WtInterlaceC_good_top_grid
import Theorems.hex_10.hex_67.Thm_GlobalTheory_WtInterlaceC_interlace_wtOf
import Theorems.hex_15.hex_67.Thm_GlobalTheory_WtInterlaceC_sameShift_wtOf
import Theorems.hex_f8.hex_e6.Thm_GlobalTheory_WtInterlaceC_low_mem_weightX
import Theorems.hex_fc.hex_a1.Thm_GlobalTheory_WtInterlaceC_min_weightX
import Theorems.hex_d2.hex_3d.Thm_GlobalTheory_WtInterlaceC_half_mem_parD
import Theorems.hex_f6.hex_74.Thm_GlobalTheory_WtInterlaceC_min_parD
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_27.hex_fa.Thm_GlobalTheory_FunObj_isHC_grid
import Theorems.hex_99.hex_cf.Thm_GlobalTheory_FunObj_isHC_top
import Theorems.hex_fc.hex_dd.Thm_GlobalTheory_FunObj_rankV_pos
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MeasureTheory
open scoped TensorProduct nonZeroDivisors ComplexOrder
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
open GlobalTheory GlobalTheory.WtInterlaceC
open Finset GlobalTheory.SignedHC GlobalTheory.FunObj GlobalTheory.ChiGrid
namespace GlobalTheory.WtInterlaceC
theorem _root_.solution : ∀ {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (τ : D.what₂.Tau),
    Formalism.L2.Col.Br.Interlace G.sp.topDec.rank.symm (wt G (.top D.R.m) τ) (listedWt G (.grid D.R.m D.R.m) τ) ∧
      Formalism.L2.Col.Br.SameShift (wt G (.top D.R.m) τ) (listedWt G (.grid D.R.m D.R.m) τ) := by
  intro D T L sc G τ
  have r0 := rank_top G (j := D.R.m) le_rfl
  have r1 := rank_grid G (i := D.R.m) le_rfl
  have h0 := isHC_top D sc.cGap τ (j := D.R.m) le_rfl r0
  have h1 := isHC_grid D sc.cGap τ (i := D.R.m) le_rfl r1
  have hA := h0.1.card_entries.trans h0.2.1
  have hB := h1.1.card_entries.trans h1.2.1
  have eA : entries (Node.par D sc.cGap (.top D.R.m) τ) = (num D sc.cGap τ).weightX D.R.m := entries_plus _
  have eB : entries (Node.par D sc.cGap (.grid D.R.m D.R.m) τ) = entries ((num D sc.cGap τ).parD D.R.m D.R.m) := by
    have : entries (Node.par D sc.cGap (.grid D.R.m D.R.m) τ) =
        entries (shift (if Odd (D.R.m + D.R.m) then -(1 / 2) else 0) ((num D sc.cGap τ).parD D.R.m (num D sc.cGap τ).m)) := rfl
    rw [this, if_neg (by rw [Nat.odd_iff]; omega), shift_zero]
    rfl
  have hSI : StrictInterlace (entries (Node.par D sc.cGap (.top D.R.m) τ))
      (entries (Node.par D sc.cGap (.grid D.R.m D.R.m) τ)) := by
    rw [eA, eB]; exact strictInterlace_of_good (good_top_grid D sc.cGap τ)
  have hn : 0 < (G.V (.grid D.R.m D.R.m)).rank := by rw [r1]; exact rankV_pos D _ _
  refine ⟨interlace_wtOf G.sp.topDec.rank.symm hA hB h0.2.2 h1.2.2 hSI,
    sameShift_wtOf G.sp.topDec.rank.symm hn hA hB h0.2.2 h1.2.2
      (x := -((num D sc.cGap τ).e D.R.m : ℚ) - (D.R.t : ℚ) / 2) ?_ ?_ ?_ ?_⟩
  · rw [eA]; exact low_mem_weightX D sc.cGap τ
  · rw [eA]; exact fun y hy => min_weightX D sc.cGap τ hy
  · rw [eB]; exact half_mem_parD D sc.cGap τ
  · rw [eB]; exact fun y hy => min_parD D sc.cGap τ hy
end GlobalTheory.WtInterlaceC
