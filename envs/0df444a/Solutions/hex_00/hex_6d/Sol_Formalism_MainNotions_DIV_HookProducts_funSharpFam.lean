-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.funSharpFam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:23:55.087558+00:00
-- url     : https://prove2.me/submissions/4b02200f-4524-4ad2-80d0-218df6bdea6b

import Mathlib
import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_55.hex_3a.Def_Formalism_SharpRestriction_Divisibility_HookProducts_NormAtEqSqrtMajAt
import Definitions.hex_76.hex_38.Def_Formalism_SharpRestriction_Divisibility_HookProducts_LambdaZeroLeFourB
import Definitions.hex_3a.hex_2c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_SharpFunctionalBoundFamily
import Theorems.hex_f8.hex_db.Thm_Formalism_MainNotions_DIV_HookProducts_funSharpRec
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_50.hex_96.Thm_Formalism_LFunctionChainParameters_LatticeToWeightTransfer_Model_sizes
import Theorems.hex_12.hex_3f.Thm_Formalism_MainNotions_DIV_HookProducts_FunSharp_lambda_zero_le_four_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.MainNotions
namespace Formalism.MainNotions.DIV.HookProducts
theorem _root_.solution : FunSharpFam := by
  rintro eps Fm CHf Pt ⟨x0, hpt⟩ ⟨C, -, x5, h5⟩
  refine ⟨max (max x0 x5) (max Pt.1 56), fun x hx hx1 i => ?_⟩
  have g0 : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have g5 : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have gP : Pt.1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have g56 : (56 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hZx, hZb, hCH, hRR, hkap⟩ := hpt x g0 hx1 gP i
  obtain ⟨hδ, hT⟩ := h5 x g5 hx1 i
  have hrec := funSharpRec (Fm.D x i) (Fm.ex x hx1 i).p0 (Fm.X x i) (Pt.2 x hx1 gP i).P (Pt.2 x hx1 gP i).eRR0 hRR hkap C hδ hT
  have hhh : ((Pt.2 x hx1 gP i).Z.num (Pt.2 x hx1 gP i).Cp (Pt.2 x hx1 gP i).CHp).hh =
      (Pt.2 x hx1 gP i).Z.x ^ (Pt.2 x hx1 gP i).CHp * (Pt.2 x hx1 gP i).Z.b := rfl
  rw [hhh, hZx, hZb] at hrec
  have hlam := Formalism.MainNotions.DIV.HookProducts.FunSharp.lambda_zero_le_four_b (Fm.L x i) (Fm.sizes x hx1 i)
  have hsc : (Fm.L x i).sc.x = x := Fm.L_x x i hx1
  rw [hsc] at hrec ⊢
  set B := (Fm.L x i).sc.b with hB
  have hB1 : 1 ≤ B := by
    rw [hB]; unfold Scale.b
    exact Real.one_le_exp (by unfold Scale.L; exact Real.rpow_nonneg (by linarith [(Fm.L x i).sc.one_lt_alt]) _)
  set E := max (CHf Fm.cOut) 1 with hE
  have hx1' : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have e1 : x ^ (Pt.2 x hx1 gP i).CHp ≤ x ^ E := Real.rpow_le_rpow_of_exponent_le hx1' (hCH.trans (le_max_left _ _))
  have e2 : x ≤ x ^ E := by
    have := Real.rpow_le_rpow_of_exponent_le hx1' (le_max_right (CHf Fm.cOut) 1)
    rwa [Real.rpow_one] at this
  have e3 : x ^ (sharpFunctionalExponent CHf Fm.cOut) = x * x ^ E := by
    unfold sharpFunctionalExponent; rw [← hE, Real.rpow_add hx0, Real.rpow_one, mul_comm]
  rw [e3]
  have hEpos : 0 ≤ x ^ E * B := by positivity
  have t1 : x ^ (Pt.2 x hx1 gP i).CHp * B ≤ x ^ E * B := mul_le_mul_of_nonneg_right e1 (by linarith)
  have t2 : 56 * B ≤ x ^ E * B := by
    have : 56 * B ≤ x * B := mul_le_mul_of_nonneg_right g56 (by linarith)
    have : x * B ≤ x ^ E * B := mul_le_mul_of_nonneg_right e2 (by linarith)
    linarith
  have t3 : 2 * (x ^ E * B) ≤ x * (x ^ E * B) := mul_le_mul_of_nonneg_right (by linarith) hEpos
  nlinarith
end Formalism.MainNotions.DIV.HookProducts
