-- Prove2me | solution 1 for Formalism.L2.DIV.WordFacts.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:13:31.302723+00:00
-- url     : https://prove2.me/submissions/0d74d067-4daf-4f20-b92d-56b2f737b569

import Mathlib
import Definitions.hex_b4.hex_fa.Def_Formalism_LocalToGlobal_Divisibility_ConstantGeTwentyEight
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_61.hex_72.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_DivisionAdmissibleFamilyOfData
import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_e8.hex_4d.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ShiftIdealSgFl
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Definitions.hex_9c.hex_33.Def_Formalism_LocalToGlobal_Divisibility_LinkDIVL2R3Col
import Definitions.hex_15.hex_65.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieOp
import Definitions.hex_15.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_RBTieMu
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_95.hex_35.Thm_Formalism_MainNotions_DIV_one_le_a
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_01.Thm_Formalism_MainNotions_Nc_nonneg
import Theorems.hex_ae.hex_d8.Thm_Formalism_MainNotions_WeightDegreeSizes_Nc_nonneg
import Theorems.hex_35.hex_e8.Thm_Formalism_MainNotions_WeightDegreeSizes_loss_bound_nonneg
import Theorems.hex_e7.hex_ae.Thm_Formalism_MainNotions_loss_bound_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
attribute [instance] DivisionRows.grp DivisionRows.fin
attribute [instance] DivisionPackage.plF DivisionPackage.plD
namespace Formalism.L2.DIV
namespace WordFacts
theorem _root_.solution {D : D7} {L : SizeData₂ D} {C C' Cabs Cabs' : ℝ} {u : D.what₂.Word} (h : WordFacts L C Cabs u)
    (hC : C ≤ C') (hC0 : 0 ≤ C') (hA : Cabs ≤ Cabs') (hLa : 0 ≤ L.La) : WordFacts L C' Cabs' u := by
  refine ⟨h.1, h.2.1, h.2.2.trans ?_⟩
  have hx1 : 1 ≤ L.sc.x := L.sc.one_lt_alt.le
  have hx : 0 < L.sc.x := lt_of_lt_of_le zero_lt_one hx1
  have ha : 0 ≤ L.sc.a := le_trans zero_le_one (Formalism.MainNotions.DIV.one_le_a L)
  have hT : (0 : ℝ) ≤ (D.host.TT.card : ℝ) := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have hBN : 0 ≤ L.B0 + L.Nc := add_nonneg (Formalism.MainNotions.loss_bound_nonneg L) (Formalism.MainNotions.Nc_nonneg L)
  have hp : 0 ≤ L.sc.x ^ (Cabs * L.sc.eps) := Real.rpow_nonneg hx.le _
  have hle : L.sc.x ^ (Cabs * L.sc.eps) ≤ L.sc.x ^ (Cabs' * L.sc.eps) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (mul_le_mul_of_nonneg_right hA L.sc.eps_pos.le)
  have e1 : C * (D.host.TT.card : ℝ) * L.sc.a * L.La ≤ C' * (D.host.TT.card : ℝ) * L.sc.a * L.La := by
    have h0 : 0 ≤ (D.host.TT.card : ℝ) * L.sc.a * L.La := by positivity
    calc C * (D.host.TT.card : ℝ) * L.sc.a * L.La = C * ((D.host.TT.card : ℝ) * L.sc.a * L.La) := by ring
      _ ≤ C' * ((D.host.TT.card : ℝ) * L.sc.a * L.La) := mul_le_mul_of_nonneg_right hC h0
      _ = C' * (D.host.TT.card : ℝ) * L.sc.a * L.La := by ring
  have e2 : C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs * L.sc.eps) ≤
      C' * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs' * L.sc.eps) := by
    have h0 : 0 ≤ (D.R.m : ℝ) * (L.B0 + L.Nc) := by positivity
    calc C * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs * L.sc.eps)
        = C * ((D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs * L.sc.eps)) := by ring
      _ ≤ C' * ((D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs * L.sc.eps)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg h0 hp)
      _ ≤ C' * ((D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs' * L.sc.eps)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle h0) hC0
      _ = C' * (D.R.m : ℝ) * (L.B0 + L.Nc) * L.sc.x ^ (Cabs' * L.sc.eps) := by ring
  linarith
end WordFacts
end Formalism.L2.DIV
